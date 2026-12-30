// Resolves constant write selectors and enumerates sufficient scalar value
// alternatives after indexed or representation-view stores for goal checking.

use super::super::*;

impl<'a> Storage<'a> {
    pub(in crate::storage::places) fn resolve_write_indices(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<IdTable<ValueId, Option<u64>>> {
        use semantic_vocabulary::IntegerValue;
        use terminal_semantics::{ScalarConstantOrigin, ScalarConstants};

        let mut fixed = IdTable::default();
        let mut constants = None;
        let mut incoming = None;
        for selector in self
            .log
            .iter()
            .filter_map(|row| row.backing.single_place())
            .flat_map(|place| &place.segments)
            .filter_map(|step| match step {
                Segment::RuntimeIndex { selector } => Some(*selector),
                Segment::Field(_)
                | Segment::Case(_)
                | Segment::FixedIndex(_)
                | Segment::FixedRange { .. }
                | Segment::Extent
                | Segment::RepresentationView { .. }
                | Segment::Referent
                | Segment::AnyElement
                | Segment::UnknownContents => None,
            })
        {
            let constants = constants.get_or_insert_with(|| {
                ScalarConstants::for_values(tables.values.iter().map(|(id, _)| id))
            });
            let mut refusal = None;
            let known = constants.value(selector, |id| {
                let row = tables.values.get(id)?;
                if let ValueOrigin::BlockParameter { .. } = row.origin {
                    let arrivals = incoming
                        .get_or_insert_with(|| {
                            terminal_semantics::MachineScalarIndex::new(self.lowered)
                        })
                        .incoming_values(id)?;
                    if arrivals
                        .iter()
                        .any(|(_, value)| types.get(*value) != Some(&row.scalar_type))
                    {
                        return None;
                    }
                    return Some(ScalarConstantOrigin::Incoming(
                        arrivals.into_iter().map(|(_, value)| value).collect(),
                    ));
                }
                let ValueOrigin::Operation(operation) = row.origin else {
                    return None;
                };
                let lowered_op = self.lowered.operation(operation)?;
                if let Some(origin) =
                    terminal_semantics::scalar_operation_origin(lowered_op, id, types)
                {
                    return Some(origin);
                }
                // A storage read names the contents at the operation that captured
                // the selector, even if the field changes before the array is used.
                let mut read_eq = self
                    .read_equation(references, tables, lowered_op)
                    .map_err(|error| refusal = Some(error))
                    .ok()??;
                let Proposition::Equal(left, right) = &mut read_eq else {
                    return None;
                };
                (*left == ScalarTerm::value(id, row.scalar_type)).then(|| {
                    ScalarConstantOrigin::Computed(std::mem::replace(
                        right,
                        ScalarTerm::Boolean(false),
                    ))
                })
            });
            if let Some(error) = refusal {
                return Err(error);
            }
            if let Some((ScalarType::Integer(_), value)) = known {
                let position = match value {
                    IntegerValue::Signed(value) => u64::try_from(value).ok(),
                    IntegerValue::Unsigned(value) => u64::try_from(value).ok(),
                };
                if let Some(position) = position {
                    if fixed.is_empty() {
                        fixed = tables.values.map(|_, _| None);
                    }
                    *fixed.get_mut(selector).expect("registered selector") = Some(position);
                }
            }
        }
        Ok(fixed)
    }
}

impl Held<'_, '_> {
    pub(in crate::storage::places) fn observation_alternatives(
        &mut self,
        leaf: &Lineage,
        scalar_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
        let saved = (self.up_to, self.point);
        let mut observed = leaf.clone();
        let mut alternatives = Vec::new();
        let result = (|| {
            // Positions strictly decrease. Multiple stores add a linear roster
            // of operands, without recursive calls or cell-assignment products.
            loop {
                match self.observation(&observed, scalar_type) {
                    Ok(value) => {
                        alternatives.push(value);
                        alternatives.sort();
                        alternatives.dedup();
                        return Ok(GoalValues::choices(alternatives));
                    }
                    Err(crate::Unbound::Unproved(_)) => {}
                    Err(error) => return Err(error),
                }
                let storage = self.storage;
                let backed = storage
                    .backing(
                        self.references,
                        &observed,
                        self.block,
                        self.up_to,
                        self.concerns,
                    )
                    .map_err(crate::Unbound::Refused)?;
                let begin = storage.log.partition_point(|row| row.block < self.block);
                let end = storage.log.partition_point(|row| row.block <= self.block);
                // The write owner resolved this backing at the store. Its
                // original descriptor path remains separate for permissions.
                let row = storage.log[begin..end]
                    .iter()
                    .rev()
                    .find(|row| {
                        row.position <= self.up_to
                            && crate::places::overlap(
                                &self.storage.field_overlaps,
                                &row.backing,
                                &backed,
                            )
                    })
                    .ok_or(crate::Unbound::Unproved(
                        "the scalar observation has no local indexed store correspondence",
                    ))?;
                if let (Some(written), Some(selected)) =
                    (row.backing.single_place(), backed.single_place())
                    && written.root == selected.root
                    && let Some((
                        Segment::RepresentationView {
                            structural_type,
                            stored_scalar: Some(stored_scalar),
                        },
                        prefix,
                    )) = written.segments.split_last()
                    && prefix == selected.segments.as_slice()
                    && *stored_scalar == scalar_type
                    && let Ok(decl) = storage.declaration(*structural_type, self.concerns)
                    && decl.shape
                        == StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ))
                    && let Some(terminal_semantics::ScalarRepresentationViewPair::ByteBoolean {
                        integer,
                    }) = terminal_semantics::ScalarRepresentationViewPair::classify(
                        *stored_scalar,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )
                {
                    let zero = semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 0)
                        .map_err(|_| {
                            crate::Unbound::Refused(
                                storage.foreign(
                                    self.concerns,
                                    "boolean byte view has no zero carrier",
                                ),
                            )
                        })?;
                    let one = semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 1)
                        .map_err(|_| {
                            crate::Unbound::Refused(
                                storage.foreign(
                                    self.concerns,
                                    "boolean byte view has no unit carrier",
                                ),
                            )
                        })?;
                    let zero_term = ScalarTerm::Integer {
                        scalar_type: integer,
                        value: zero,
                    };
                    let one_term = ScalarTerm::Integer {
                        scalar_type: integer,
                        value: one,
                    };
                    match row.stored {
                        Stored::Value(value) => {
                            let stored_type = self
                                .tables
                                .values
                                .checked(value, storage.machine, self.concerns)
                                .map_err(crate::Unbound::Refused)?
                                .scalar_type;
                            if stored_type
                                == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                            {
                                let literal = self
                                    .tables
                                    .values
                                    .get(value)
                                    .and_then(|entry| match entry.origin {
                                        terminal_check_tables::values::ValueOrigin::Operation(
                                            id,
                                        ) => storage.operation(id, self.concerns).ok(),
                                        terminal_check_tables::values::ValueOrigin::MachineParameter { .. } | terminal_check_tables::values::ValueOrigin::MachineResult | terminal_check_tables::values::ValueOrigin::BlockParameter { .. } | terminal_check_tables::values::ValueOrigin::StorageContent { .. } | terminal_check_tables::values::ValueOrigin::StorageCase { .. } => None,
                                    })
                                    .and_then(|lowered_op| match lowered_op.kind {
                                        OperationKind::BooleanConstant { value } => Some(value),
                                        OperationKind::CpuSupports { .. } | OperationKind::ActivateTaskRegister { .. } | OperationKind::PackedIntegerUnary { .. } | OperationKind::PackedIntegerBinary { .. } | OperationKind::PackedIntegerTernary { .. } | OperationKind::PackedFloatUnary { .. } | OperationKind::PackedFloatBinary { .. } | OperationKind::PackedFloatTernary { .. } | OperationKind::ReadTaskRegister { .. } | OperationKind::ReloadSegmentDescriptors { .. } | OperationKind::ReadSegmentSelector { .. } | OperationKind::ReadScalarApplication { .. } | OperationKind::EstablishNativeCodeLayout { .. } | OperationKind::MachineAddress { .. } | OperationKind::BorrowAt { .. } | OperationKind::UpgradeMutability { .. } | OperationKind::StorageAddress { .. } | OperationKind::StorageAlignment { .. } | OperationKind::FixedArrayLength { .. } | OperationKind::GlobalDescriptorTable { .. } | OperationKind::FxState { .. } | OperationKind::EstablishAccessReference { .. } | OperationKind::EstablishReference { .. } | OperationKind::ReleaseReference { .. } | OperationKind::EstablishScalarArray { .. } | OperationKind::EstablishActivationClaim { .. } | OperationKind::ReleaseActivationClaim { .. } | OperationKind::SplitActivationClaim { .. } | OperationKind::MergeActivationClaim { .. } | OperationKind::EstablishStructuralArray { .. } | OperationKind::EstablishZeroedStructural { .. } | OperationKind::EstablishStructuralLocal { .. } | OperationKind::EstablishPrimitiveLocal { .. } | OperationKind::PrimitiveScalarRead { .. } | OperationKind::StructuralByteSequenceFieldLength { .. } | OperationKind::StructuralByteSequenceFieldByteStore { .. } | OperationKind::WriteOnlyPrimitiveStore { .. } | OperationKind::ByteSequenceStore { .. } | OperationKind::StructuralByteSequenceFieldStore { .. } | OperationKind::StructuralByteViewFieldStore { .. } | OperationKind::StructuralByteSequenceFieldRead { .. } | OperationKind::StructuralScalarFieldStore { .. } | OperationKind::MoveStructuralField { .. } | OperationKind::StoreStructuralField { .. } | OperationKind::EstablishScalarCase { .. } | OperationKind::EstablishStructuralCase { .. } | OperationKind::StructuralCaseMembership { .. } | OperationKind::MoveStructuralValue { .. } | OperationKind::DecomposeStructuralValue { .. } | OperationKind::TransformContent { .. } | OperationKind::StructuralLeafCopy { .. } | OperationKind::StructuralCaseLeafCopy { .. } | OperationKind::EstablishByteSequenceConcatenation { .. } | OperationKind::EstablishByteSequenceLiteral { .. } | OperationKind::ByteSequenceLength { .. } | OperationKind::ByteSequenceRead { .. } | OperationKind::ByteSequenceWrite { .. } | OperationKind::ByteSequenceSubslice { .. } | OperationKind::ByteSequencePredicate { .. } | OperationKind::ByteSequenceEqual { .. } | OperationKind::EstablishElementView { .. } | OperationKind::EstablishMutableElementView { .. } | OperationKind::ElementViewLength { .. } | OperationKind::ElementViewRead { .. } | OperationKind::ElementViewSubslice { .. } | OperationKind::ElementViewFixedArray { .. } | OperationKind::ElementViewWrite { .. } | OperationKind::EstablishTrivialAffineLocal { .. } | OperationKind::EstablishRecord { .. } | OperationKind::SelectMachine { .. } | OperationKind::CallMachine { .. } | OperationKind::Call { .. } | OperationKind::CallUnit { .. } | OperationKind::CallStructuralScalar { .. } | OperationKind::CallStructural { .. } | OperationKind::CallStructuralWithScalarArguments { .. } | OperationKind::BoundaryCall { .. } | OperationKind::PortWrite { .. } | OperationKind::RegisterAccess { .. } | OperationKind::IntegerConstant { .. } | OperationKind::IeeeFloatConstant { .. } | OperationKind::FloatResultPolicy { .. } | OperationKind::IeeeFloatCompare { .. } | OperationKind::ScalarRepresentationView { .. } | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. } | OperationKind::ScalarStructuralField { .. } | OperationKind::BooleanNot { .. } | OperationKind::BooleanEqual { .. } | OperationKind::IntegerEqual { .. } | OperationKind::IntegerLessThan { .. } | OperationKind::IntegerLessOrEqual { .. } | OperationKind::IntegerBitwiseNot { .. } | OperationKind::IntegerBitOp { .. } | OperationKind::IntegerWiden { .. } | OperationKind::IntegerExactCast { .. } | OperationKind::IntegerBitwiseAnd { .. } | OperationKind::IntegerBitwiseOr { .. } | OperationKind::IntegerBitwiseXor { .. } | OperationKind::WrappingIntegerShiftLeft { .. } | OperationKind::WrappingIntegerShiftRight { .. } | OperationKind::ExactIntegerShiftLeft { .. } | OperationKind::ExactIntegerShiftRight { .. } | OperationKind::ExactIntegerAdd { .. } | OperationKind::ExactIntegerSubtract { .. } | OperationKind::ExactIntegerMultiply { .. } | OperationKind::ExactIntegerDivide { .. } | OperationKind::ExactIntegerRemainder { .. } | OperationKind::WrappingIntegerDivide { .. } | OperationKind::WrappingIntegerRemainder { .. } | OperationKind::SaturatingIntegerDivide { .. } | OperationKind::SaturatingIntegerRemainder { .. } | OperationKind::WrappingIntegerAdd { .. } | OperationKind::SaturatingIntegerAdd { .. } | OperationKind::WrappingIntegerSubtract { .. } | OperationKind::SaturatingIntegerSubtract { .. } | OperationKind::WrappingIntegerMultiply { .. } | OperationKind::SaturatingIntegerMultiply { .. } | OperationKind::TrappingInteger { .. } | OperationKind::AtomicAccess { .. } | OperationKind::AtomicFence { .. } => None,
                                    });
                                match literal {
                                    Some(false) => alternatives.push(zero_term),
                                    Some(true) => alternatives.push(one_term),
                                    None => {
                                        alternatives.push(zero_term);
                                        alternatives.push(one_term);
                                    }
                                }
                                alternatives.sort();
                                alternatives.dedup();
                                return Ok(GoalValues::choices(alternatives));
                            }
                        }
                        Stored::MayChange(_)
                        | Stored::Established
                        | Stored::IdentityTransfer(_) => {
                            alternatives.push(zero_term);
                            alternatives.push(one_term);
                            alternatives.sort();
                            alternatives.dedup();
                            return Ok(GoalValues::choices(alternatives));
                        }
                        Stored::Vacated
                        | Stored::ErasedScalar(_)
                        | Stored::Moved(_)
                        | Stored::Case(_)
                        | Stored::Zeroed
                        | Stored::ViewPayload
                        | Stored::UnknownPayloadWrite { .. } => {}
                    }
                }
                let Stored::Value(value) = row.stored else {
                    return Err(crate::Unbound::Unproved(
                        "the last overlapping store supplies no scalar operand",
                    ));
                };
                let selected = backed.single_place().ok_or(crate::Unbound::Unproved(
                    "an indexed observation has more than one possible cell",
                ))?;
                let Some(written) = row.backing.single_place() else {
                    if row.backing.address_count() == 0
                        || !(0..row.backing.address_count()).all(|index| {
                            let address = row.backing.address(index);
                            address == selected
                                || !crate::places::overlap(
                                    &self.storage.field_overlaps,
                                    address,
                                    selected,
                                )
                        })
                    {
                        return Err(crate::Unbound::Unproved(
                            "an indexed store has more than one possible cell",
                        ));
                    }
                    let supplied = self
                        .tables
                        .values
                        .checked(value, storage.machine, self.concerns)
                        .map_err(crate::Unbound::Refused)?
                        .scalar_type;
                    if supplied != scalar_type {
                        return Err(crate::Unbound::Refused(storage.foreign(
                            self.concerns,
                            "an indexed store operand has another scalar carrier",
                        )));
                    }
                    let position = row.position.checked_sub(1).ok_or_else(|| {
                        crate::Unbound::Refused(
                            storage.foreign(self.concerns, "an indexed store has no prestate"),
                        )
                    })?;
                    let block = storage.block(self.block).map_err(crate::Unbound::Refused)?;
                    let before = position
                        .checked_sub(1)
                        .map_or(ProgramPoint::BlockEntry(self.block), |previous| {
                            ProgramPoint::AfterOperation(block.operations[previous].id)
                        });
                    alternatives.push(ScalarTerm::value(value, scalar_type));
                    self.up_to = position;
                    self.point = Some(before);
                    observed = backed.place;
                    continue;
                };
                if written.root != selected.root
                    || written.segments.len() != selected.segments.len()
                {
                    return Err(crate::Unbound::Unproved(
                        "the store and observed cell have different storage paths",
                    ));
                }
                let mut selector = None;
                for (written, observed) in written.segments.iter().zip(&selected.segments) {
                    if written == observed {
                        continue;
                    }
                    if selector.is_none()
                        && let Segment::RuntimeIndex { selector: id } = written
                        && matches!(
                            observed,
                            Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }
                        )
                    {
                        selector = Some((*id, *observed));
                    } else {
                        return Err(crate::Unbound::Unproved(
                            "the indexed store has no single-cell correspondence to the observation",
                        ));
                    }
                }
                let (selector, observed_index) = selector.ok_or(crate::Unbound::Unproved(
                    "the scalar store has no uncertain selector",
                ))?;
                let written_index = storage.fixed_write_indices.get(selector).copied().flatten();
                let supplied = self
                    .tables
                    .values
                    .checked(value, storage.machine, self.concerns)
                    .map_err(crate::Unbound::Refused)?
                    .scalar_type;
                if supplied != scalar_type {
                    return Err(crate::Unbound::Refused(storage.foreign(
                        self.concerns,
                        "an indexed store operand has another scalar carrier",
                    )));
                }
                let position = row.position.checked_sub(1).ok_or_else(|| {
                    crate::Unbound::Refused(
                        storage.foreign(self.concerns, "an indexed store has no prestate"),
                    )
                })?;
                let block = storage.block(self.block).map_err(crate::Unbound::Refused)?;
                let before = position
                    .checked_sub(1)
                    .map_or(ProgramPoint::BlockEntry(self.block), |previous| {
                        ProgramPoint::AfterOperation(block.operations[previous].id)
                    });
                // The last local store and this read use the same SSA
                // evaluation. With one different final selector, the cell
                // is either the stored value or its value before the store.
                if let Segment::RuntimeIndex { selector: read } = observed_index
                    && alternatives.is_empty()
                    && written.segments.last() == Some(&Segment::RuntimeIndex { selector })
                    && selected.segments.last() == Some(&observed_index)
                {
                    let index_type = |id| {
                        self.tables
                            .values
                            .checked(id, storage.machine, self.concerns)
                            .map(|row| row.scalar_type)
                            .map_err(crate::Unbound::Refused)
                    };
                    let written_type = index_type(selector)?;
                    let read_type = index_type(read)?;
                    if written_type != read_type || !matches!(read_type, ScalarType::Integer(_)) {
                        return Err(crate::Unbound::Unproved(
                            "the indexed store selectors have incompatible types",
                        ));
                    }
                    self.up_to = position;
                    self.point = Some(before);
                    let previous = self.observation(&backed.place, scalar_type)?;
                    return Ok(GoalValues::after_store(
                        ScalarTerm::value(selector, written_type),
                        ScalarTerm::value(read, read_type),
                        ScalarTerm::value(value, scalar_type),
                        previous,
                    ));
                }
                let Segment::FixedIndex(observed_index) = observed_index else {
                    return Err(crate::Unbound::Unproved(
                        "the indexed observation needs a single local scalar store",
                    ));
                };
                if !written_index.is_some_and(|index| index != observed_index) {
                    alternatives.push(ScalarTerm::value(value, scalar_type));
                    if written_index.is_some()
                        && selected.segments.iter().all(|segment| {
                            !matches!(segment, Segment::RuntimeIndex { .. } | Segment::Referent)
                        })
                    {
                        alternatives.sort();
                        alternatives.dedup();
                        return Ok(GoalValues::choices(alternatives));
                    }
                }
                self.up_to = position;
                self.point = Some(before);
                observed = backed.place;
            }
        })();
        (self.up_to, self.point) = saved;
        match result {
            Err(crate::Unbound::Unproved(_)) => match self.literal_view_byte(leaf, scalar_type)? {
                Some(byte) => Ok(GoalValues::single(byte)),
                None => result,
            },
            result => result,
        }
    }

    /// The byte at a literal index of a view that every arrival fills from
    /// the same byte-sequence literal: whole moves and casts of a literal
    /// keep no per-cell store, but the literal fixes each byte.
    fn literal_view_byte(
        &self,
        leaf: &Lineage,
        scalar_type: ScalarType,
    ) -> Result<Option<ScalarTerm>, crate::Unbound> {
        let ([Segment::FixedIndex(index)], ScalarType::Integer(integer)) =
            (leaf.segments.as_slice(), scalar_type)
        else {
            return Ok(None);
        };
        if integer.is_address()
            || integer.sign() != semantic_vocabulary::IntegerSign::Unsigned
            || integer.bits() != Some(8)
        {
            return Ok(None);
        }
        let Some(byte) = self
            .storage
            .literal_byte_at(leaf.root, *index, self.concerns)
            .map_err(crate::Unbound::Refused)?
        else {
            return Ok(None);
        };
        ScalarTerm::integer(
            integer,
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte)),
        )
        .map(Some)
        .map_err(|_| {
            crate::Unbound::Refused(
                self.storage
                    .foreign(self.concerns, "a literal byte has no u8 scalar"),
            )
        })
    }
}
