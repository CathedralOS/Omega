//! Atomic syntax names an event, not an arithmetic expression over a prior
//! load. Decode its retained carrier once, keeping the storage path separate
//! from the operands and binding the prior only to the event's actual result.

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
use crate::publication::identity as foreign;
use crate::read::authority::Access;
use crate::read::{Program, Slot};
use crate::{SourceOrigin, reject};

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
        let (cell, qualification) = match self.typed.type_reference_table.type_reference(reference)
        {
            TypeReferenceNode::Named { symbol, .. } => {
                let Some(atom) = self.typed.symbols.builtin_type_atom(*symbol) else {
                    return Ok(None);
                };
                if atom == BuiltinTypeAtom::Atomic {
                    return Err(reject(
                        machine,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        "`Atomic` names its resident value type, as in `Atomic<u32>`",
                    ));
                }
                let Some(resident) = atom.atomic_shorthand_resident() else {
                    return Ok(None);
                };
                let scalar = match resident {
                    BuiltinTypeAtom::Bool => ScalarType::Boolean,
                    BuiltinTypeAtom::Integer(carrier) => ScalarType::Integer(
                        IntegerType::new(
                            if carrier.is_signed() {
                                IntegerSign::Signed
                            } else {
                                IntegerSign::Unsigned
                            },
                            u16::try_from(carrier.width()).expect("hardware width"),
                        )
                        .expect("an atomic shorthand names a hardware width"),
                    ),
                    _ => return Ok(None),
                };
                (
                    AtomicCellType::from_scalar(scalar).expect("an atomic shorthand is admitted"),
                    crate::body::Qualification::NONE,
                )
            }
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                lifetime_arguments,
                ..
            } if self.typed.symbols.builtin_type_atom(*base_symbol)
                == Some(BuiltinTypeAtom::Atomic) =>
            {
                let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
                let [argument] = self
                    .typed
                    .type_reference_table
                    .type_reference_handles(*arguments)
                else {
                    return Err(reject(
                        machine,
                        source,
                        "`Atomic` takes exactly one resident value type",
                    ));
                };
                if !lifetime_arguments.is_empty() {
                    return Err(reject(
                        machine,
                        source,
                        "`Atomic` takes exactly one resident value type",
                    ));
                }
                let argument = *argument;
                let resident = self.value_type(machine, argument)?;
                let admitted = match resident {
                    ValueType::Scalar(scalar, qualification) if qualification.policy.is_none() => {
                        AtomicCellType::from_scalar(scalar)
                            .filter(|cell| {
                                !cell.is_compare_exchange_only() || qualification.domains.is_empty()
                            })
                            .map(|cell| (cell, qualification))
                    }
                    _ => None,
                };
                admitted.ok_or_else(|| {
                    reject(
                        machine,
                        source,
                        "`Atomic<T>` needs a hardware atomic carrier (`bool`, `i8`-`i64`, \
                         `u8`-`u64`, or unqualified `u128`)",
                    )
                })?
            }
            _ => return Ok(None),
        };
        if let Some((id, _)) = self
            .records
            .iter()
            .find(|(_, row)| row.shape == StorageShape::AtomicCell(cell, qualification))
        {
            return Ok(Some(ValueType::record(id)));
        }
        let identity = self
            .typed
            .type_identity_text(self.typed.normalized_type_identity(reference))
            .filter(|name| !name.is_empty())
            .ok_or_else(|| foreign(machine, "atomic storage without its builtin identity"))?;
        let record_type = RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            cleanup: None,
            identity,
            shape: StorageShape::AtomicCell(cell, qualification),
            requires: Vec::new(),
            authored_layout: None,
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
        event: AtomicAccessEvent<usize>,
    ) -> Checked<(Expression, ValueType)> {
        let read = event.observes_resident();
        let write = event.modifies_resident();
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
        let StorageShape::AtomicCell(cell, resident) = self.data_type(machine, record)?.shape
        else {
            return Err(reject(
                machine,
                place.source,
                "an atomic event requires dedicated atomic storage",
            ));
        };
        if !event.supports_cell(cell) {
            return Err(reject(
                machine,
                place.source,
                "AtomicU128 requires decisive compare-exchange",
            ));
        }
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
        Ok((place, ValueType::Scalar(cell.scalar_type(), resident)))
    }

    fn atomic_outcome(
        &self,
        machine: MachineId,
        expected: Option<ValueType>,
        resident: ValueType,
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
                            field.identity == payload.field_name() && field.value_type == resident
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
            let (place, resident) = self.atomic_place(machine, slots, atomic.value, event)?;
            let result = self.atomic_outcome(machine, expected, resident, identity, source)?;
            let operands = vec![
                self.atomic_operand(machine, slots, compare, resident)?,
                self.atomic_operand(machine, slots, replace, resident)?,
            ];
            return Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                    crate::body::AtomicAccess {
                        result: atomic.result_custody,
                        installs: None,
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
            return Err(foreign(
                machine,
                "atomic writing event outside its retained assignment",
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
        let (place, resident) = self.atomic_place(
            machine,
            slots,
            atomic.value,
            AtomicAccessEvent::Load { ordering },
        )?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                crate::body::AtomicAccess {
                    result: atomic.result_custody,
                    installs: None,
                    place: Box::new(place),
                    event: AtomicAccessEvent::Load { ordering },
                    operands: Vec::new(),
                },
            )),
            result: Some(resident),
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
            return Err(foreign(
                machine,
                "atomic update without its observed-result binding",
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
        let (place, resident) = self.atomic_place(
            machine,
            slots,
            target,
            AtomicAccessEvent::Store { value: 0, ordering },
        )?;
        let operand = self.atomic_operand(machine, slots, atomic.value, resident)?;
        Ok(Statement::Evaluate {
            expression: Expression {
                call_context: None,
                kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                    crate::body::AtomicAccess {
                        result: atomic.result_custody,
                        installs: None,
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

    /// Read an operand that must have `expected` exactly: the resident type
    /// of a written or compared value, or the bare carrier of a
    /// read-modify-write operand. Expected types never attach a domain
    /// (domains.md, "Literals and expected types").
    fn atomic_operand(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        expected: ValueType,
    ) -> Checked<Expression> {
        let value = self.expression(machine, slots, handle, Some(expected))?;
        if value.result != Some(expected) {
            if let (Some(ValueType::Scalar(actual, _)), ValueType::Scalar(scalar, _)) =
                (value.result, expected)
                && actual != scalar
            {
                return Err(self.mistyped(
                    machine,
                    value.source,
                    crate::read::rejections::Destination::AtomicOperand,
                    Some(expected),
                    value.result,
                    "atomic operand carrier",
                ));
            }
            return Err(reject(
                machine,
                value.source,
                "atomic operand must have the cell's exact resident type, including its domains",
            ));
        }
        Ok(value)
    }

    /// What installing a resident of `carrier` with `qualification`'s
    /// domains must establish, as a cast adding those domains reads it.
    fn resident_establishment(
        &mut self,
        machine: MachineId,
        carrier: ScalarType,
        qualification: crate::body::Qualification,
    ) -> Checked<crate::body::ResidentEstablishment> {
        let mut predicates = false;
        for domain in qualification.domains.members() {
            predicates |=
                crate::read::authority::has_predicates(self.domain_theory(machine, domain)?);
        }
        let added = crate::body::Qualification {
            policy: None,
            domains: qualification.domains,
        };
        if !predicates {
            return Ok(crate::body::ResidentEstablishment {
                clauses: Vec::new(),
                const_values: Vec::new(),
                stated: None,
            });
        }
        let (clauses, stated, const_values) = self.cast_predicates(machine, added, carrier)?;
        Ok(crate::body::ResidentEstablishment {
            clauses,
            const_values,
            stated: Some(
                terminal_check_tables::program::EstablishedCondition::AtomicResident(stated),
            ),
        })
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
                return Err(foreign(machine, "atomic exchange result custody"));
            }
        };
        let (place, resident) = self.atomic_place(machine, slots, assignment.target, event)?;
        let ValueType::Scalar(scalar, _) = resident else {
            unreachable!("an atomic resident is a scalar");
        };
        let read_modify_write = matches!(event, AtomicAccessEvent::ReadModifyWrite { .. });
        if read_modify_write && !matches!(scalar, ScalarType::Integer(_)) {
            return Err(reject(
                machine,
                source,
                "atomic fetch requires an admitted integer resident",
            ));
        }
        let declared = self.local_type(machine, local.type_reference)?;
        if declared != resident {
            return Err(reject(
                machine,
                source,
                "atomic observed result must have the cell's exact resident type, including its \
                 domains",
            ));
        }
        // A swap installs a resident; a read-modify-write combines the
        // resident with a bare carrier operand, and its checked result must
        // stay in the resident's domains (concurrency.md, "Atomic operations").
        let operand_type = if read_modify_write {
            ValueType::plain(scalar)
        } else {
            resident
        };
        let operand = self.atomic_operand(machine, slots, atomic.value, operand_type)?;
        let installs = match resident {
            ValueType::Scalar(carrier, qualification)
                if read_modify_write && !qualification.domains.is_empty() =>
            {
                Some(self.resident_establishment(machine, carrier, qualification)?)
            }
            _ => None,
        };
        let value = Expression {
            call_context: None,
            kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                crate::body::AtomicAccess {
                    result: atomic.result_custody,
                    installs,
                    place: Box::new(place),
                    event,
                    operands: vec![operand],
                },
            )),
            result: Some(declared),
            // The event, not its synthetic binding, is where the update is
            // written.
            source: SourceOrigin::of(self.typed.expression_table.source_span(assignment.value)),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::TableNamePath;
    use crate::source_state::name::Identifier;
    use crate::source_state::statement::TableAssignment;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use language_core::atomic::MemoryOrdering;
    use numerics::integer_carrier::FixedInteger;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    fn name_expression(
        typed: &mut TypedTrees,
        symbol: symbols::SymbolHandle,
        text: &str,
    ) -> ExpressionHandle {
        let mut names = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut names, Identifier::generated(text));
        let mut symbols = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member_symbol(&mut symbols, symbol);
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath::new(
                names, symbols, symbol, symbol,
            )))
    }

    #[test]
    fn atomic_reader_classifies_positive_violation_and_foreign_handoffs() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Local, SymbolNameRef::Static("cell")),
                (SymbolKind::Local, SymbolNameRef::Static("prior")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let cell_symbol = handles[handles.len() - 2];
        let prior_symbol = handles[handles.len() - 1];
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let atomic_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Atomic)
            .expect("Atomic builtin symbol");
        let atomic_u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::AtomicU32)
            .expect("AtomicU32 builtin symbol");
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .expect("u32 builtin symbol");
        let bare_atomic = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: atomic_symbol,
            name: Identifier::generated("Atomic"),
        });
        let atomic_u32 = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: atomic_u32_symbol,
            name: Identifier::generated("AtomicU32"),
        });
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let cell_name = name_expression(&mut typed, cell_symbol, "cell");
        let prior_name = name_expression(&mut typed, prior_symbol, "prior");
        let zero = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::zero(),
        ));
        let store_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Atomic(TableAtomicExpression {
                    value: zero,
                    exchange_operands: None,
                    result: prior_name,
                    ordering: AtomicOrderingPlan::Store(MemoryOrdering::Publish),
                    result_custody: AtomicExpressionResultCustody::Scalar,
                }));
        let id = MachineId::new(1).expect("nonzero machine id");
        let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut program = Program::new(&typed, false);

        // Positive: shorthand `AtomicU32` lowers to an atomic cell record and loads cleanly.
        let cell_type = program
            .atomic_type(id, atomic_u32)
            .expect("AtomicU32 must lower")
            .expect("AtomicU32 must be recognized");
        let slots = [Slot {
            symbol: cell_symbol,
            value_type: cell_type,
            assignable: true,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let load = program
            .atomic_value(
                id,
                &slots,
                &TableAtomicExpression {
                    value: cell_name,
                    exchange_operands: None,
                    result: ExpressionHandle::invalid(),
                    ordering: AtomicOrderingPlan::Load(MemoryOrdering::Receive),
                    result_custody: AtomicExpressionResultCustody::Scalar,
                },
                None,
                source,
            )
            .expect("atomic load must lower");
        assert!(matches!(
            load.kind,
            ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                crate::body::AtomicAccess {
                    event: AtomicAccessEvent::Load {
                        ordering: MemoryOrdering::Receive
                    },
                    ..
                }
            ))
        ));

        // Violation: bare `Atomic` without a resident type argument.
        let bare = program
            .atomic_type(id, bare_atomic)
            .expect_err("bare Atomic must be rejected");
        assert_eq!(bare.reason, RefusalReason::Violation);
        assert!(
            bare.detail
                .contains("`Atomic` names its resident value type")
        );

        // ForeignIdentity: writing event arriving in `atomic_value` outside its assignment.
        let outside = program
            .atomic_value(
                id,
                &slots,
                &TableAtomicExpression {
                    value: cell_name,
                    exchange_operands: None,
                    result: ExpressionHandle::invalid(),
                    ordering: AtomicOrderingPlan::Store(MemoryOrdering::Publish),
                    result_custody: AtomicExpressionResultCustody::Scalar,
                },
                None,
                source,
            )
            .expect_err("store ordering in atomic_value is a producer handoff defect");
        assert_eq!(outside.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            outside.detail,
            "atomic writing event outside its retained assignment"
        );

        // ForeignIdentity: non-store atomic update arriving in `atomic_store`.
        let update = program
            .atomic_store(
                id,
                &slots,
                cell_name,
                &TableAtomicExpression {
                    value: zero,
                    exchange_operands: None,
                    result: prior_name,
                    ordering: AtomicOrderingPlan::Swap(MemoryOrdering::ReceivePublish),
                    result_custody: AtomicExpressionResultCustody::Scalar,
                },
                source,
            )
            .expect_err("swap without observed-result binding is a producer handoff defect");
        assert_eq!(update.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            update.detail,
            "atomic update without its observed-result binding"
        );

        // ForeignIdentity: observed-result binding paired with a non-RMW/Swap ordering.
        let local = TableLocalData {
            role: language_core::LocalBindingRole::AtomicObservedResult,
            symbol: prior_symbol,
            name: Identifier::generated("prior"),
            type_reference: u32_ref,
            initial_value: zero,
            is_mutable: false,
            type_is_inferred: false,
            is_operand_capture: false,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        };
        let assignment = StatementNode::Assignment(TableAssignment {
            target: cell_name,
            value: store_expr,
        });
        let bad_custody = program
            .atomic_binding(id, &slots, &local, Some(&assignment))
            .map(drop)
            .expect_err("store ordering in atomic_binding is a producer handoff defect");
        assert_eq!(bad_custody.reason, RefusalReason::ForeignIdentity);
        assert_eq!(bad_custody.detail, "atomic exchange result custody");
    }
}
