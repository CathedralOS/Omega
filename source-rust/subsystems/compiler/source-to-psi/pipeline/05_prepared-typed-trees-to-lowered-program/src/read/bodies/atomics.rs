//! Atomic syntax names an event, not an arithmetic expression over a prior
//! load. Decode its retained carrier once, keeping the storage path separate
//! from the operands and binding the prior only to the event's actual result.
use crate::read::refuse_at;

use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableAtomicExpression};
use crate::source_state::statement::{StatementNode, TableLocalData};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use language_core::atomic::{
    AtomicCompareExchangeOnceResultCustody, AtomicCompareExchangeOutcomeIdentity,
    AtomicExpressionResultCustody, AtomicOrderingPlan,
};
use semantic_vocabulary::{AtomicCellType, IntegerSign, IntegerType, MachineId, ScalarType};
use symbols::BuiltinTypeAtom;
use terminal_check_tables::Checked;
use terminal_psi::{AtomicAccessEvent, AtomicReadModifyWrite};

use crate::body::{Expression, ExpressionKind, RecordType, Statement, StorageShape, ValueType};
use crate::read::authority::Access;
use crate::read::{Program, Slot};
use crate::{SourceOrigin, Unserved, reject};

impl Program<'_> {
    pub(in crate::read) fn atomic_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
    ) -> Checked<Option<ValueType>> {
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Ok(None);
        }
        let TypeReferenceNode::Named { symbol, .. } =
            self.typed.type_reference_table.type_reference(reference)
        else {
            return Ok(None);
        };
        let cell = match self.typed.symbols.builtin_type_atom(*symbol) {
            Some(BuiltinTypeAtom::AtomicBool) => AtomicCellType::Boolean,
            Some(BuiltinTypeAtom::AtomicI8) => {
                AtomicCellType::Integer(IntegerType::new(IntegerSign::Signed, 8).expect("i8 width"))
            }
            Some(BuiltinTypeAtom::AtomicI16) => AtomicCellType::Integer(
                IntegerType::new(IntegerSign::Signed, 16).expect("i16 width"),
            ),
            Some(BuiltinTypeAtom::AtomicI32) => AtomicCellType::Integer(
                IntegerType::new(IntegerSign::Signed, 32).expect("i32 width"),
            ),
            Some(BuiltinTypeAtom::AtomicI64) => AtomicCellType::Integer(
                IntegerType::new(IntegerSign::Signed, 64).expect("i64 width"),
            ),
            Some(BuiltinTypeAtom::AtomicU8) => AtomicCellType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 width"),
            ),
            Some(BuiltinTypeAtom::AtomicU16) => AtomicCellType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 16).expect("u16 width"),
            ),
            Some(BuiltinTypeAtom::AtomicU32) => AtomicCellType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).expect("u32 width"),
            ),
            Some(BuiltinTypeAtom::AtomicU64) => AtomicCellType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 width"),
            ),
            _ => return Ok(None),
        };
        if let Some((id, _)) = self
            .records
            .iter()
            .find(|(_, row)| row.shape == StorageShape::AtomicCell(cell))
        {
            return Ok(Some(ValueType::record(id)));
        }
        let identity = self
            .typed
            .type_identity_text(self.typed.normalized_type_identity(reference))
            .filter(|name| !name.is_empty())
            .ok_or_else(|| {
                refuse_at(
                    machine,
                    Unserved::Type("atomic storage without its builtin identity"),
                )
            })?;
        let record_type = RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            cleanup: None,
            identity,
            shape: StorageShape::AtomicCell(cell),
            requires: Vec::new(),
            authored_layout: false,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let id = self.push_record_row(record_type, crate::read::arrays::physical_source(reference));
        Ok(Some(ValueType::record(id)))
    }

    fn atomic_place(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        target: ExpressionHandle,
        read: bool,
        write: bool,
    ) -> Checked<(Expression, ScalarType)> {
        let mut place = self.place(
            machine,
            slots,
            target,
            None,
            if write { Access::Write } else { Access::Read },
        )?;
        if let Some(value_type) = place.result
            && let Some((referent, _)) = self.reference_referent(machine, value_type)?
        {
            let source = place.source;
            place = Expression {
                call_context: None,
                kind: ExpressionKind::Referent(Box::new(place)),
                result: Some(referent),
                source,
            };
        }
        let Some(ValueType::Record(record, _, _)) = place.result else {
            return Err(reject(
                machine,
                place.source,
                "an atomic event requires dedicated atomic storage",
            ));
        };
        let StorageShape::AtomicCell(cell) = self.data_type(machine, record)?.shape else {
            return Err(reject(
                machine,
                place.source,
                "an atomic event requires dedicated atomic storage",
            ));
        };
        self.reference_place_access(
            machine,
            slots,
            &place,
            language_core::ReferenceAccess::Shared,
        )?;
        let value_type = place.result.expect("atomic place has a type");
        if read {
            self.authorized(machine, value_type, Access::Read)?;
            let mut captures = crate::read::storage_path::Captures::new(machine, &self.captures);
            crate::read::storage_path::walk(
                &place,
                |capture| captures.resolve(capture),
                |_, base| {
                    if let Some(value_type) = base.result {
                        self.authorized(machine, value_type, Access::Read)?;
                    }
                    Ok(())
                },
            )?;
        }
        if write {
            self.authorized(machine, value_type, Access::Write)?;
            self.written_through(machine, &place)?;
        }
        Ok((place, cell.scalar_type()))
    }

    fn atomic_outcome(
        &self,
        machine: MachineId,
        expected: Option<ValueType>,
        resident: ScalarType,
        outcome: AtomicCompareExchangeOutcomeIdentity,
        source: SourceOrigin,
    ) -> Checked<ValueType> {
        let invalid = || {
            reject(
                machine,
                source,
                format!(
                    "atomic exchange requires its exact core outcome `{}` for the resident",
                    outcome.name()
                ),
            )
        };
        let Some(
            ty @ ValueType::Record(
                record,
                crate::body::Qualification::NONE,
                crate::body::Regions::NONE,
            ),
        ) = expected
        else {
            return Err(invalid());
        };
        // Application checking records each argument against its original
        // template binder, whether the closed definition is a materialized
        // symbol or a retained view of its source occurrence.
        let application = self
            .record_sources
            .get(record)
            .and_then(|source| source.application.as_ref())
            .ok_or_else(invalid)?;
        let [(parameter, _)] = application.substitutions.as_slice() else {
            return Err(invalid());
        };
        let declaration = self.typed.symbols.get(*parameter).parent;
        if self.typed.symbols.core_source(declaration)
            != Some(language_core::core_vocabulary::CoreSource::Layout)
            || self.typed.symbols.display_path(declaration, "::") != outcome.name()
        {
            return Err(invalid());
        }
        // The nominal application may be aliased. Its payload must still have
        // the cell's exact resident type, including domain qualifications.
        let StorageShape::Sum(cases) = &self.data_type(machine, record)?.shape else {
            return Err(invalid());
        };
        let schema = outcome.cases();
        if cases.len() != schema.len()
            || !cases.iter().zip(schema).all(|(case, expected)| {
                case.identity == expected.case.name()
                    && match (&case.fields[..], expected.payload) {
                        ([], None) => true,
                        ([field], Some(payload)) => {
                            field.identity == payload.field_name()
                                && field.value_type == ValueType::plain(resident)
                        }
                        _ => false,
                    }
            })
        {
            return Err(invalid());
        }
        Ok(ty)
    }

    pub(in crate::read) fn atomic_value(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        atomic: &TableAtomicExpression,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if let AtomicExpressionResultCustody::Exchange(identity) = atomic.result_custody {
            let invalid = || {
                reject(
                    machine,
                    source,
                    "atomic exchange has invalid operands or result custody",
                )
            };
            let [compare, replace] = self
                .typed
                .atomic_exchange_operands(atomic)
                .ok_or_else(invalid)?;
            if !atomic.result_custody.is_valid_for(atomic.ordering) {
                return Err(invalid());
            }
            let event = match atomic.ordering {
                AtomicOrderingPlan::CompareExchange { success, failure } => {
                    AtomicAccessEvent::CompareExchange {
                        expected: 0,
                        replacement: 1,
                        success,
                        failure,
                    }
                }
                AtomicOrderingPlan::CompareExchangeOnce { success, failure } => {
                    AtomicAccessEvent::CompareExchangeOnce {
                        expected: 0,
                        replacement: 1,
                        success,
                        failure,
                        custody: AtomicCompareExchangeOnceResultCustody::for_observation(
                            identity.observation(),
                        ),
                    }
                }
                _ => return Err(invalid()),
            };
            let (place, scalar) = self.atomic_place(machine, slots, atomic.value, true, true)?;
            let result = self.atomic_outcome(machine, expected, scalar, identity, source)?;
            let operands = vec![
                self.atomic_operand(machine, slots, compare, scalar)?,
                self.atomic_operand(machine, slots, replace, scalar)?,
            ];
            return Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                    crate::body::AtomicAccess {
                        result: atomic.result_custody,
                        place: Box::new(place),
                        event,
                        operands,
                    },
                )),
                result: Some(result),
                source,
            });
        }
        let AtomicOrderingPlan::Load(ordering) = atomic.ordering else {
            return Err(refuse_at(
                machine,
                Unserved::Expression("atomic writing event outside its retained assignment"),
            ));
        };
        if atomic.result.is_valid()
            || atomic.exchange_operands.is_some()
            || atomic.result_custody != AtomicExpressionResultCustody::Scalar
            || !ordering.valid_for_load()
        {
            return Err(reject(
                machine,
                source,
                "malformed atomic load or illegal ordering",
            ));
        }
        let (place, scalar) = self.atomic_place(machine, slots, atomic.value, true, false)?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                crate::body::AtomicAccess {
                    result: atomic.result_custody,
                    place: Box::new(place),
                    event: AtomicAccessEvent::Load { ordering },
                    operands: Vec::new(),
                },
            )),
            result: Some(ValueType::plain(scalar)),
            source,
        })
    }

    pub(in crate::read) fn atomic_fence(
        &self,
        id: MachineId,
        slots: &[Slot],
        target: symbols::SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use language_core::sealed_intrinsics::{CompilerPrimitive, SealedIntrinsic};
        use terminal_psi::FenceOrdering;

        let Some(machine) = self.typed.machine_by_symbol(target) else {
            return Ok(None);
        };
        if self
            .typed
            .symbols
            .sealed_declaration(target, machine.name.as_str())
            != Some(SealedIntrinsic::CompilerPrimitive(
                CompilerPrimitive::AtomicFence,
            ))
        {
            return Ok(None);
        }
        let reject_ordering = || {
            reject(
                id,
                source,
                "an atomic fence needs a known case of FenceOrdering",
            )
        };
        let (_, entry) = self.declaration(id, target)?;
        let Some([parameter]) = self.typed.state_parameters(entry).as_array() else {
            return Err(reject_ordering());
        };
        let [argument] = arguments else {
            return Err(reject_ordering());
        };
        let definition = self
            .typed
            .closed_data_definition(parameter.type_reference)
            .ok_or_else(reject_ordering)?;
        let mut argument = *argument;
        let mut visible = slots;
        let case_symbol = loop {
            match self.node(id, argument)? {
                ExpressionNode::Name(path)
                    if self.typed.symbols.symbols().nodes().is_valid(path.symbol)
                        && self.typed.symbols.get(path.symbol).kind
                            == symbols::SymbolKind::Local =>
                {
                    let binding = self
                        .slot_of(id, visible, path)
                        .map_err(|_| reject_ordering())?;
                    if visible[binding].erased
                        || visible[binding].borrowed.is_some()
                        || self
                            .typed
                            .stored_value_multiplicity(parameter.type_reference)
                            != language_core::Multiplicity::Unrestricted
                    {
                        return Err(reject_ordering());
                    }
                    argument = self
                        .typed
                        .immutable_local_initializer(path.symbol)
                        .ok_or_else(reject_ordering)?;
                    // An initializer can name only bindings that precede it.
                    visible = &visible[..binding];
                }
                ExpressionNode::Name(path) => break path.symbol,
                ExpressionNode::StructLiteral(literal)
                    if literal.type_symbol == definition.symbol
                        && self
                            .typed
                            .expression_table
                            .struct_fields(literal.fields)
                            .is_empty() =>
                {
                    break literal.case_symbol.ok_or_else(reject_ordering)?;
                }
                _ => return Err(reject_ordering()),
            }
        };
        let case = self
            .typed
            .data_members(definition)
            .iter()
            .filter_map(|member| member.as_variant())
            .find(|case| {
                case.symbol == case_symbol && self.typed.data_payload_fields(case).is_empty()
            })
            .ok_or_else(reject_ordering)?;
        let ordering = match case.name.as_str() {
            "Receive" => FenceOrdering::Receive,
            "Publish" => FenceOrdering::Publish,
            "ReceivePublish" => FenceOrdering::ReceivePublish,
            _ => return Err(reject_ordering()),
        };
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Fence(ordering)),
            result: None,
            source,
        }))
    }

    pub(in crate::read) fn atomic_store(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        target: ExpressionHandle,
        atomic: &TableAtomicExpression,
        source: SourceOrigin,
    ) -> Checked<Statement> {
        let AtomicOrderingPlan::Store(ordering) = atomic.ordering else {
            return Err(refuse_at(
                machine,
                Unserved::Statement("atomic update without its observed-result binding"),
            ));
        };
        if atomic.result.is_valid()
            || atomic.exchange_operands.is_some()
            || atomic.result_custody != AtomicExpressionResultCustody::Scalar
            || !ordering.valid_for_store()
        {
            return Err(reject(
                machine,
                source,
                "malformed atomic store or illegal ordering",
            ));
        }
        let (place, scalar) = self.atomic_place(machine, slots, target, false, true)?;
        let operand = self.atomic_operand(machine, slots, atomic.value, scalar)?;
        Ok(Statement::Evaluate {
            expression: Expression {
                call_context: None,
                kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                    crate::body::AtomicAccess {
                        result: atomic.result_custody,
                        place: Box::new(place),
                        event: AtomicAccessEvent::Store { value: 0, ordering },
                        operands: vec![operand],
                    },
                )),
                result: None,
                source,
            },
            discards_result: false,
        })
    }

    fn atomic_operand(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        scalar: ScalarType,
    ) -> Checked<Expression> {
        let value = self.expression(machine, slots, handle, Some(ValueType::plain(scalar)))?;
        if value.result != Some(ValueType::plain(scalar)) {
            if let Some(ValueType::Scalar(actual, _)) = value.result
                && actual != scalar
            {
                return Err(self.mistyped(
                    machine,
                    value.source,
                    crate::read::rejections::Destination::AtomicOperand,
                    Some(ValueType::plain(scalar)),
                    value.result,
                    "atomic operand carrier",
                ));
            }
            return Err(reject(
                machine,
                value.source,
                "atomic operand must have the cell's exact resident type",
            ));
        }
        Ok(value)
    }

    pub(in crate::read) fn atomic_binding(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        local: &TableLocalData,
        following: Option<&StatementNode>,
    ) -> Checked<(Slot, Statement)> {
        let source = SourceOrigin::of(self.typed.expression_table.source_span(local.initial_value));
        let invalid = || {
            reject(
                machine,
                source,
                "atomic observed binding has no matching event",
            )
        };
        if !local.symbol.is_valid()
            || local.relevance != language_core::BindingRelevance::Relevant
            || !matches!(self.node(machine, local.initial_value)?, ExpressionNode::Integer(value) if *value == numeric_literals::IntegerLiteral::zero())
            || !local.pattern_fields.is_empty()
            || local.pattern_subject.is_valid()
        {
            return Err(invalid());
        }
        let Some(StatementNode::Assignment(assignment)) = following else {
            return Err(invalid());
        };
        let ExpressionNode::Atomic(atomic) = self.node(machine, assignment.value)? else {
            return Err(invalid());
        };
        let atomic = *atomic;
        let same_result = |handle| matches!(self.node(machine, handle), Ok(ExpressionNode::Name(path)) if path.resolved_symbol() == Some(local.symbol));
        if !atomic.result.is_valid()
            || atomic.exchange_operands.is_some()
            || !same_result(atomic.result)
            || atomic.result_custody != AtomicExpressionResultCustody::Scalar
        {
            return Err(invalid());
        }
        let event = match atomic.ordering {
            AtomicOrderingPlan::ReadModifyWrite(ordering) => {
                use crate::declaration_selection::{
                    AuthoredDeclarationSelectionIntrinsic as Intrinsic,
                    AuthoredDeclarationSelectionTarget as Target,
                };
                use language_core::atomic::AtomicCellMember;
                let mut selected = None;
                for id in self
                    .typed
                    .expression_table
                    .authored_selection_occurrences(assignment.value)
                {
                    let row = self
                        .typed
                        .authored_declaration_selections()
                        .get(id)
                        .ok_or_else(invalid)?;
                    if let Target::Intrinsic(Intrinsic::AtomicCellOperation(member)) = row.target()
                        && selected.replace(member).is_some()
                    {
                        return Err(invalid());
                    }
                }
                let operation = match selected {
                    Some(AtomicCellMember::FetchAdd) => AtomicReadModifyWrite::FetchAdd,
                    Some(AtomicCellMember::FetchSub) => AtomicReadModifyWrite::FetchSub,
                    Some(AtomicCellMember::FetchAnd) => AtomicReadModifyWrite::FetchAnd,
                    Some(AtomicCellMember::FetchOr) => AtomicReadModifyWrite::FetchOr,
                    Some(AtomicCellMember::FetchXor) => AtomicReadModifyWrite::FetchXor,
                    _ => return Err(invalid()),
                };
                AtomicAccessEvent::ReadModifyWrite {
                    operation,
                    operand: 0,
                    ordering,
                }
            }
            AtomicOrderingPlan::Swap(ordering) => AtomicAccessEvent::Swap { value: 0, ordering },
            _ => {
                return Err(refuse_at(
                    machine,
                    Unserved::Statement("atomic exchange result custody"),
                ));
            }
        };
        let (place, scalar) = self.atomic_place(machine, slots, assignment.target, true, true)?;
        if matches!(event, AtomicAccessEvent::ReadModifyWrite { .. })
            && !matches!(scalar, ScalarType::Integer(_))
        {
            return Err(reject(
                machine,
                source,
                "atomic fetch requires an admitted integer resident",
            ));
        }
        let declared = self.local_type(machine, local.type_reference)?;
        if declared != ValueType::plain(scalar) {
            return Err(reject(
                machine,
                source,
                "atomic observed result must have the cell's exact resident type",
            ));
        }
        let operand = self.atomic_operand(machine, slots, atomic.value, scalar)?;
        let value = Expression {
            call_context: None,
            kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                crate::body::AtomicAccess {
                    result: atomic.result_custody,
                    place: Box::new(place),
                    event,
                    operands: vec![operand],
                },
            )),
            result: Some(declared),
            source,
        };
        Ok((
            Slot {
                symbol: local.symbol,
                value_type: declared,
                assignable: local.is_mutable,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
            Statement::Bind {
                slot: self.next_slot(slots),
                value,
            },
        ))
    }
}
