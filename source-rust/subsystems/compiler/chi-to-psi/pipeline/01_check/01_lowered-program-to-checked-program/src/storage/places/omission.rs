// Tracks unproved field-omission debt from fresh mutable aggregate literals
// through direct field-default and whole-assignment transfers into their
// destination places.

use super::*;

struct Transfer {
    operand: OperationId, // Constructor whose omission debt transfers; `OmissionTransfers` is sorted by this key.
    consumer: OperationId, // Immediate store or enclosing constructor receiving the fresh operand.
    destination: Lineage,
}

pub(crate) struct OmissionTransfers(Vec<Transfer>); // Sorted strictly ascending by `operand`.

pub(super) struct InitializationDebt {
    opened_by: OperationId,
    place: Backing,
    transferred_to: Option<OperationId>, // `Some` when debt moves into a consumer op, so that consumer and retirements do not trip the hole early.
}

impl OmissionTransfers {
    fn from(&self, operand: OperationId) -> Option<&Transfer> {
        self.0
            .binary_search_by_key(&operand, |row| row.operand)
            .ok()
            .map(|transfer_index| &self.0[transfer_index])
    }

    pub(crate) fn starts(&self, tables: &MachineTables, operation: OperationId) -> bool {
        tables
            .mutable_omission_constructions
            .binary_search(&operation)
            .is_ok()
            || self.from(operation).is_some()
    }
}

impl<'a> Storage<'a> {
    /// Verify the direct assignment links before treating any transfer of
    /// an unfinished aggregate as initialization of its destination.
    pub(crate) fn omission_transfers(&self, tables: &MachineTables) -> Checked<OmissionTransfers> {
        let sites = &tables.mutable_omission_constructions;
        let stores = &tables.mutable_omission_stores;
        if sites.is_empty() && stores.is_empty() && tables.omitted_field_initializations.is_empty()
        {
            return Ok(OmissionTransfers(Vec::new()));
        }
        if sites.windows(2).any(|pair| pair[0] >= pair[1])
            || stores
                .windows(2)
                .any(|pair| pair[0].0 >= pair[1].0 || pair[0].1 >= pair[1].1)
        {
            return Err(self.foreign(
                Construct::Machine,
                "mutable omission sites are out of order",
            ));
        }
        for &site in sites {
            let concerns = Construct::Operation(site);
            if !matches!(
                self.operation(site, concerns)?.kind,
                OperationKind::EstablishRecord { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::EstablishScalarCase { .. }
            ) {
                return Err(self.foreign(concerns, "mutable omission names no aggregate literal"));
            }
        }
        let mut transfers =
            Vec::with_capacity(stores.len() + tables.omitted_field_initializations.len());
        for &(constructor, store) in stores {
            let concerns = Construct::Operation(store);
            let produced = self.operation(constructor, concerns)?.result.structural();
            let construction_point = self
                .graph
                .locate(ProgramPoint::AfterOperation(constructor))?;
            let store_point = self.graph.locate(ProgramPoint::AfterOperation(store))?;
            if sites.binary_search(&constructor).is_err()
                || construction_point.0 != store_point.0
                || construction_point.1 + 1 != store_point.1
                || !matches!(&self.operation(store, concerns)?.kind,
                    OperationKind::StoreStructuralField { destination, value, .. }
                    if *destination != value.place && value.access == StructuralAccess::Owned && value.path.is_empty()
                        && produced.is_some_and(|result| result.place == value.place))
            {
                return Err(self.foreign(
                    concerns,
                    "mutable omission assignment must store its fresh whole operand",
                ));
            }
            let destination = self
                .field_destination(self.operation(store, concerns)?)?
                .ok_or_else(|| {
                    self.foreign(concerns, "mutable omission assignment lost its destination")
                })?;
            transfers.push(Transfer {
                operand: constructor,
                consumer: store,
                destination,
            });
        }
        for &(child, parent, field) in &tables.omitted_field_initializations {
            let concerns = Construct::Operation(parent);
            let child_op = self.operation(child, concerns)?;
            let parent_op = self.operation(parent, concerns)?;
            let (case, fields) = match &parent_op.kind {
                OperationKind::EstablishRecord { fields } => (None, fields),
                OperationKind::EstablishStructuralCase {
                    result_case,
                    fields,
                } => (Some(*result_case), fields),
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicFence { .. } => {
                    return Err(self.foreign(
                        concerns,
                        "omitted field initializer has no aggregate destination",
                    ));
                }
            };
            let child_root = child_op.result.as_structural().map(|row| row.place);
            let mut uses = fields.iter().filter_map(|entry| {
                let source = entry.value.as_structural()?;
                (Some(source.place) == child_root).then_some((entry.field, source))
            });
            let assigned_once = matches!((uses.next(), uses.next()),
                (Some((assigned, source)), None)
                    if assigned == field && source.path.is_empty() && source.access == StructuralAccess::Owned);
            if child >= parent
                || !matches!(
                    child_op.kind,
                    OperationKind::EstablishZeroedStructural {}
                        | OperationKind::EstablishRecord { .. }
                        | OperationKind::EstablishStructuralCase { .. }
                        | OperationKind::EstablishScalarCase { .. }
                        | OperationKind::EstablishScalarArray { .. }
                        | OperationKind::EstablishStructuralArray { .. }
                )
                || !assigned_once
            {
                return Err(self.foreign(
                    concerns,
                    "omitted field initializer does not supply its stated field",
                ));
            }
            let root = parent_op
                .result
                .as_structural()
                .ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "mutable parent constructor lost its structural result",
                    )
                })?
                .place;
            let mut destination = Lineage {
                root,
                segments: Vec::new(),
            };
            destination.segments.extend(case.map(Segment::Case));
            destination.segments.push(Segment::Field(field));
            transfers.push(Transfer {
                operand: child,
                consumer: parent,
                destination,
            });
        }
        if transfers.len() > 1
            && !transfers
                .windows(2)
                .all(|pair| pair[0].operand < pair[1].operand)
        {
            transfers.sort_unstable_by_key(|row| row.operand);
            if transfers
                .windows(2)
                .any(|pair| pair[0].operand == pair[1].operand)
            {
                return Err(self.foreign(
                    Construct::Machine,
                    "an unfinished constructor has two initialization destinations",
                ));
            }
        }
        let transfers = OmissionTransfers(transfers);
        for &(_, parent, _) in &tables.omitted_field_initializations {
            if !transfers.starts(tables, parent) {
                return Err(self.foreign(
                    Construct::Operation(parent),
                    "a generated default must initialize a mutable literal",
                ));
            }
        }
        Ok(transfers)
    }

    /// Vacancies minted by a mutable literal must be filled before the
    /// initialized place can be supplied to a consumer or leave scope.
    pub(super) fn initialization_holes(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        transfers: &OmissionTransfers,
    ) -> Checked<Vec<InitializationDebt>> {
        let mut holes = Vec::new();
        if tables.mutable_omission_constructions.is_empty() {
            return Ok(holes);
        }
        for row in self.log.iter().filter(|row| {
            matches!(row.stored, Stored::Vacated)
                && tables
                    .mutable_omission_constructions
                    .binary_search(&row.operation)
                    .is_ok()
        }) {
            self.visit_initialization_places(
                references,
                transfers,
                row.operation,
                row.destination.clone(),
                |hole| holes.push(hole),
            )?;
        }
        Ok(holes)
    }

    pub(super) fn consumes_hole(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        holes: &[InitializationDebt],
        touch: &Touch<'_>,
    ) -> Checked<bool> {
        if holes.is_empty() {
            return Ok(false);
        }
        let mut used: Option<Vec<Backing>> = None;
        for hole in holes {
            if hole.transferred_to.map(Construct::Operation) == Some(touch.at)
                || hole.transferred_to.is_some() && matches!(touch.how, Touching::Retirement)
            {
                continue;
            }
            let expires = hole.transferred_to.is_none()
                && touch.cleanup.is_none()
                && touch.releases
                && matches!(touch.at, Construct::Edge(_));
            let overlaps = if expires {
                true
            } else if touch.used.is_empty() {
                false
            } else {
                let resolved = match &used {
                    Some(existing) => existing.as_slice(),
                    None => {
                        let built = touch
                            .used
                            .iter()
                            .map(|place| self.backing_for_touch(references, place, touch))
                            .collect::<Checked<Vec<_>>>()?;
                        used.insert(built).as_slice()
                    }
                };
                resolved
                    .iter()
                    .any(|place| crate::places::overlap(&self.field_overlaps, place, &hole.place))
            };
            if overlaps
                && self.open_at(references, tables, &hole.place, hole.opened_by, &[], touch)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(crate) fn open_domain_window(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        transfers: &OmissionTransfers,
        windows: &mut Vec<Window>,
        obligation: ObligationId,
        opened_by: OperationId,
        owner: Owner,
        origin: WindowOrigin,
    ) -> Checked<()> {
        self.visit_initialization_places(references, transfers, opened_by, owner.place, |site| {
            windows.push(Window {
                obligation,
                opened_by: site.opened_by,
                owner: Owner {
                    place: site.place.place.clone(),
                    requirement: owner.requirement.clone(),
                },
                backing: site.place,
                origin: site
                    .transferred_to
                    .map_or(origin, WindowOrigin::InitializationOperand),
                restored: &[],
            });
        })
    }

    fn visit_initialization_places(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        transfers: &OmissionTransfers,
        mut opened_by: OperationId,
        mut place: Lineage,
        mut visit: impl FnMut(InitializationDebt),
    ) -> Checked<()> {
        loop {
            let transfer = transfers.from(opened_by);
            let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(opened_by))?;
            let backing = self.backing(
                references,
                &place,
                block,
                after,
                Construct::Operation(opened_by),
            )?;
            visit(InitializationDebt {
                opened_by,
                place: backing,
                transferred_to: transfer.map(|row| row.consumer),
            });
            let Some(transfer) = transfer else {
                return Ok(());
            };
            place = transfer.destination.beneath(&place.segments);
            opened_by = transfer.consumer;
        }
    }
}
