// Evaluates what one reaching store row, dispatch/membership edge, call
// extent-preservation check, or block-formal window handoff supplies to a
// reaching equation.

use super::super::*;

impl<'a> Storage<'a> {
    pub(in crate::storage::places) fn block(&self, id: BlockId) -> Checked<&'a Block> {
        self.lowered
            .blocks
            .get(index(id.get()))
            .filter(|block| block.id == id)
            .ok_or_else(|| self.foreign(Construct::Block(id), "a block is not at its position"))
    }

    /// True when two static paths under the same root traverse a
    /// representation view and land on the exact same byte offset with the
    /// same logical and stored scalar carrier.
    fn same_representation_view_scalar_cell(
        &self,
        written: &Lineage,
        selected: &Lineage,
        concerns: Construct,
    ) -> Checked<bool> {
        if written.root != selected.root {
            return Ok(false);
        }
        let has_view = |segments: &[Segment]| {
            segments
                .iter()
                .any(|segment| matches!(segment, Segment::RepresentationView { .. }))
        };
        if !has_view(&written.segments) && !has_view(&selected.segments) {
            return Ok(false);
        }
        let mut root_type = self.root_type(written.root, concerns)?;
        let mut written_segments = written.segments.as_slice();
        let mut selected_segments = selected.segments.as_slice();
        while let (Some(Segment::Referent), Some(Segment::Referent)) =
            (written_segments.first(), selected_segments.first())
        {
            let StructuralTypeShape::Reference { referent, .. } =
                self.declaration(root_type, concerns)?.shape
            else {
                return Ok(false);
            };
            root_type = referent;
            written_segments = &written_segments[1..];
            selected_segments = &selected_segments[1..];
        }
        let to_structural =
            |segments: &[Segment]| -> Option<Vec<terminal_psi::StructuralPathSegment>> {
                let mut path = Vec::with_capacity(segments.len());
                for segment in segments {
                    let step = match segment {
                        Segment::Field(field) => {
                            let declaration = terminal_semantics::projected_field_declaration(
                                self.type_index,
                                root_type,
                                &path,
                                *field,
                            )?;
                            terminal_psi::StructuralPathSegment::Field(declaration.identity)
                        }
                        Segment::FixedIndex(index) => {
                            terminal_psi::StructuralPathSegment::FixedIndex(*index)
                        }
                        Segment::FixedRange { start, end } => {
                            terminal_psi::StructuralPathSegment::FixedRange {
                                start: *start,
                                end: *end,
                            }
                        }
                        Segment::RepresentationView {
                            structural_type,
                            stored_scalar,
                        } => terminal_psi::StructuralPathSegment::RepresentationView {
                            structural_type: *structural_type,
                            stored_scalar: *stored_scalar,
                        },
                        Segment::Case(_)
                        | Segment::RuntimeIndex { .. }
                        | Segment::Extent
                        | Segment::Referent
                        | Segment::AnyElement
                        | Segment::UnknownContents => return None,
                    };
                    path.push(step);
                }
                Some(path)
            };
        let (Some(written_path), Some(selected_path)) = (
            to_structural(written_segments),
            to_structural(selected_segments),
        ) else {
            return Ok(false);
        };
        let (Some(written_proj), Some(selected_proj)) = (
            terminal_semantics::reference_storage_projection(
                self.type_index,
                root_type,
                &written_path,
            ),
            terminal_semantics::reference_storage_projection(
                self.type_index,
                root_type,
                &selected_path,
            ),
        ) else {
            return Ok(false);
        };
        Ok(written_proj.byte_offset == selected_proj.byte_offset
            && written_proj.logical_scalar == selected_proj.logical_scalar
            && written_proj.stored_scalar == selected_proj.stored_scalar)
    }

    /// What one reaching store supplies to the place asked about.
    pub(in crate::storage::places) fn supplied(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        mut row_index: usize,
        asked: Asked<'_>,
        watched: &Backing,
        budget: &mut Reaching,
        mut solved_init: Option<&mut SolvedInitialization>,
        concerns: Construct,
    ) -> Checked<Supply> {
        let mut weakened = false;
        loop {
            let row = &self.log[row_index];
            if let Stored::MayChange(source) = &row.stored {
                let prior = self.reaching_backing_supply_with_solved(
                    references,
                    tables,
                    asked,
                    watched,
                    (row.block, row.position - 1),
                    0,
                    budget,
                    solved_init,
                    concerns,
                )?;
                if matches!(source, MutationSource::RetainedMutableLoan)
                    && matches!(asked, Asked::Contents(_))
                    && let Some(beneath) = row
                        .backing
                        .relative_suffix(watched, &budget.crossed_entries)
                {
                    return Ok(prior.established_without_identity(beneath.len()));
                }
                return Ok(prior.without_identity());
            }
            if budget.initialization == Initialization::WholeArray {
                // A partial transfer can introduce an unavailable element;
                // a vacancy, unknown alias effect or non-array producer has
                // no whole-array proof. Let the caller judge individual cells.
                if !row.backing.covers_whole_storage(watched)
                    || !matches!(
                        row.stored,
                        Stored::Moved(_)
                            | Stored::Zeroed
                            | Stored::Established
                            | Stored::IdentityTransfer(_)
                            | Stored::Case(_)
                    )
                {
                    return Ok(Supply::Direct(Reached::Unestablished));
                }
                if matches!(
                    row.stored,
                    Stored::Zeroed
                        | Stored::Established
                        | Stored::IdentityTransfer(_)
                        | Stored::Case(_)
                ) {
                    return Ok(Supply::Direct(Reached::Established(
                        watched.place.segments.len(),
                    )));
                }
                if let Stored::Moved(source) = &row.stored
                    && !row.backing.definitely_contains(watched)
                {
                    return self.reaching_supply_with_solved(
                        references,
                        tables,
                        Asked::Contents(source),
                        row.block,
                        row.position - 1,
                        budget,
                        solved_init,
                        concerns,
                    );
                }
            }
            if matches!(row.stored, Stored::UnknownPayloadWrite { .. })
                || (matches!(row.stored, Stored::ViewPayload)
                    && (!matches!(asked, Asked::Contents(_))
                        || budget.observations == Observations::None
                        || row.backing.single_place() != Some(&row.destination)
                        || self
                            .boundaries
                            .call_values(index(row.operation.get()))
                            .is_empty()))
            {
                return Ok(Supply::Direct(Reached::Unknown));
            }
            // A window asks only which store a path met last: the one that
            // opened it, or one that closed it.
            if let Asked::Window { by, .. } = asked {
                return Ok(Supply::Direct(if row.operation == by {
                    Reached::Open
                } else {
                    Reached::Closed
                }));
            }
            // Only a store into the place or above it replaces it whole; one
            // beneath it or beside it leaves contents this route cannot name.
            // A whole replacement by another case either misses this fixed
            // array cell or cannot supply its selected payload. Retain earlier
            // suppliers without granting a value or type boundary here.
            if !weakened
                && matches!(asked, Asked::Contents(_))
                && budget.observations == Observations::Boundary
                && matches!(row.stored, Stored::Case(_) | Stored::Moved(_))
                && let Some(selected) = budget.selected_payload_case
                && let Some(sum) =
                    self.selected_payload_cell_family(&row.backing, watched, selected, concerns)?
                && matches!(self.shape(&row.destination, concerns)?,
                    Shape::Typed(destination) if destination == sum)
            {
                let before = row.position - 1;
                let stored = match &row.stored {
                    Stored::Case(case) => Some(*case),
                    Stored::Moved(source)
                        if source.segments.is_empty()
                            && matches!(self.shape(source, concerns)?,
                            Shape::Typed(source_type) if source_type == sum) =>
                    {
                        match self.root_kind(source.root, concerns)? {
                            StructuralPlaceKind::OperationResult { producer, .. } => {
                                let produced =
                                    self.graph.locate(ProgramPoint::AfterOperation(producer))?;
                                let declared_case = match &self.operation(producer, concerns)?.kind
                                {
                                    OperationKind::EstablishScalarCase { result_case, .. }
                                    | OperationKind::EstablishStructuralCase {
                                        result_case, ..
                                    } if produced.0 == row.block && produced.1 <= before => {
                                        Some(*result_case)
                                    }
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
                                    | OperationKind::StructuralByteSequenceFieldByteStore {
                                        ..
                                    }
                                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                                    | OperationKind::ByteSequenceStore { .. }
                                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                                    | OperationKind::StructuralByteViewFieldStore { .. }
                                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                                    | OperationKind::StructuralScalarFieldStore { .. }
                                    | OperationKind::MoveStructuralField { .. }
                                    | OperationKind::StoreStructuralField { .. }
                                    | OperationKind::EstablishScalarCase { .. }
                                    | OperationKind::EstablishStructuralCase { .. }
                                    | OperationKind::StructuralCaseMembership { .. }
                                    | OperationKind::MoveStructuralValue { .. }
                                    | OperationKind::DecomposeStructuralValue { .. }
                                    | OperationKind::TransformContent { .. }
                                    | OperationKind::StructuralLeafCopy { .. }
                                    | OperationKind::StructuralCaseLeafCopy { .. }
                                    | OperationKind::EstablishByteSequenceConcatenation {
                                        ..
                                    }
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
                                    | OperationKind::EstablishRecord { .. }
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
                                    | OperationKind::AtomicFence { .. } => None,
                                };
                                if produced == (row.block, before) {
                                    declared_case
                                } else if declared_case.is_some() {
                                    // A fresh constructor may have been overwritten
                                    // before transfer; ask the existing prestate walk.
                                    let mut cases = self.budget();
                                    cases.remaining = budget.remaining;
                                    match self.reaching(
                                        references,
                                        tables,
                                        Asked::Case(source, None),
                                        (row.block, before),
                                        &mut cases,
                                        concerns,
                                    )? {
                                        Reached::Case(case) => Some(case),
                                        Reached::Input(_)
                                        | Reached::InputProjection(_)
                                        | Reached::Cycle
                                        | Reached::Value(_)
                                        | Reached::ErasedTerm(_)
                                        | Reached::Zero(_)
                                        | Reached::Extent(_)
                                        | Reached::PackedLane { .. }
                                        | Reached::BytePredicate(_)
                                        | Reached::ExcludedCase
                                        | Reached::Established(_)
                                        | Reached::NamedCase { .. }
                                        | Reached::Unknown
                                        | Reached::Unestablished
                                        | Reached::Open
                                        | Reached::PossiblyOpen
                                        | Reached::Closed => None,
                                    }
                                } else {
                                    None
                                }
                            }
                            StructuralPlaceKind::Parameter { .. }
                            | StructuralPlaceKind::BlockParameter { .. }
                            | StructuralPlaceKind::Result
                            | StructuralPlaceKind::ByteSequenceLiteral { .. }
                            | StructuralPlaceKind::ProviderAttachment { .. }
                            | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
                        }
                    }
                    Stored::Vacated
                    | Stored::MayChange(_)
                    | Stored::Value(_)
                    | Stored::ErasedScalar(_)
                    | Stored::Moved(_)
                    | Stored::Zeroed
                    | Stored::Established
                    | Stored::IdentityTransfer(_)
                    | Stored::ViewPayload
                    | Stored::UnknownPayloadWrite { .. } => None,
                };
                if let Some(stored) = stored
                    && stored != selected
                    && terminal_psi::find_structural_case(
                        self.declaration(sum, concerns)?.shape.cases(),
                        stored,
                    )
                    .is_some()
                {
                    return self.reaching_backing_supply_with_solved(
                        references,
                        tables,
                        asked,
                        watched,
                        (row.block, before),
                        0,
                        budget,
                        solved_init,
                        concerns,
                    );
                }
            }
            let beneath = if let Some(suffix) = row
                .backing
                .relative_suffix(watched, &budget.crossed_entries)
            {
                Some(suffix)
            } else if matches!(asked, Asked::Contents(_)) {
                let pair = row.backing.single_place().zip(watched.single_place());
                if let Some((written, selected)) = pair
                    && written.root == selected.root
                    && let Some((
                        Segment::RepresentationView {
                            structural_type,
                            stored_scalar: Some(stored),
                        },
                        prefix,
                    )) = written.segments.split_last()
                    && prefix == selected.segments.as_slice()
                {
                    // A scalar view replaces the backing bytes. Only the
                    // same carrier preserves the numeric identity of the
                    // write (for example, -1i8 stores 255u8), except during
                    // goal-bound observation walks that emit the canonical
                    // exact-cast range guard for the written value.
                    if !budget.preserve_cross_carrier_scalar_view
                        && let Stored::Value(value) = &row.stored
                    {
                        let presented = tables
                            .values
                            .checked(*value, self.machine, concerns)?
                            .scalar_type;
                        if presented != *stored
                            && self.declaration(*structural_type, concerns)?.shape
                                == StructuralTypeShape::PrimitiveScalar(presented)
                        {
                            weakened = true;
                        }
                    }
                    Some(&[][..])
                } else if let Some((written, selected)) = pair
                    && matches!(row.stored, Stored::Value(_))
                    && self.same_representation_view_scalar_cell(written, selected, concerns)?
                {
                    Some(&[][..])
                } else if let Some(suffix) =
                    self.stored_scalar_suffix(tables, row, watched, budget, concerns)?
                {
                    Some(suffix)
                } else if !matches!(
                    row.stored,
                    Stored::Vacated
                        | Stored::MayChange(_)
                        | Stored::ViewPayload
                        | Stored::UnknownPayloadWrite { .. }
                ) {
                    self.proved_index_suffix(row, watched, budget)
                } else {
                    None
                }
            } else {
                None
            };
            let Some(beneath) = beneath else {
                if self.row_disjoint_from_watched(row, watched, budget) {
                    // One operation can store several disjoint cells, as an
                    // array literal stores each element. A row that misses
                    // the watched cell leaves the operation's earlier rows
                    // to answer before the walk crosses the operation.
                    let earlier = self.log[..row_index]
                        .iter()
                        .enumerate()
                        .rev()
                        .take_while(|(_, previous)| {
                            previous.block == row.block && previous.position == row.position
                        })
                        .find(|(_, previous)| {
                            asked.observed_storage(budget.initialization).ended_by(
                                self,
                                watched,
                                previous,
                                &budget.crossed_entries,
                            )
                        });
                    if let Some((index, _)) = earlier {
                        row_index = index;
                        continue;
                    }
                    return self.reaching_backing_supply_with_solved(
                        references,
                        tables,
                        asked,
                        watched,
                        (row.block, row.position - 1),
                        0,
                        budget,
                        solved_init,
                        concerns,
                    );
                }
                if matches!(row.stored, Stored::Vacated) {
                    if self.vacancy_closed_before_use(references, tables, row, budget, concerns)? {
                        return Ok(self
                            .reaching_backing_supply_with_solved(
                                references,
                                tables,
                                asked,
                                watched,
                                (row.block, row.position - 1),
                                0,
                                budget,
                                solved_init,
                                concerns,
                            )?
                            .without_identity());
                    }
                    return Ok(Supply::Direct(Reached::Unestablished));
                }
                // A constructor first establishes its whole case, then its
                // fields at the same operation. Follow earlier stores of that
                // operation before crossing its observation point.
                let earlier = self.log[..row_index]
                    .iter()
                    .enumerate()
                    .rev()
                    .take_while(|(_, previous)| {
                        previous.block == row.block && previous.position == row.position
                    })
                    .find(|(_, previous)| {
                        asked.observed_storage(budget.initialization).ended_by(
                            self,
                            watched,
                            previous,
                            &budget.crossed_entries,
                        )
                    });
                if let Some((index, _)) = earlier {
                    row_index = index;
                    weakened = true;
                    continue;
                }
                if watched.has_alternatives() {
                    // This row can supply one address without supplying the
                    // others. Let each address find its own last store.
                    let joined = budget.add_equation();
                    for captured in watched.captured_regions() {
                        let supply = self.reaching_backing_supply_with_solved(
                            references,
                            tables,
                            asked,
                            &captured,
                            (row.block, row.position),
                            0,
                            budget,
                            solved_init.as_deref_mut(),
                            concerns,
                        )?;
                        budget.add_supply(joined, supply.without_identity());
                    }
                    return Ok(Supply::transfer(joined));
                }
                return Ok(self
                    .reaching_backing_supply_with_solved(
                        references,
                        tables,
                        asked,
                        watched,
                        (row.block, row.position - 1),
                        0,
                        budget,
                        solved_init,
                        concerns,
                    )?
                    .without_identity());
            };
            let reached = match (&row.stored, asked) {
                (Stored::MayChange(_) | Stored::UnknownPayloadWrite { .. }, _) => Reached::Unknown,
                (Stored::ViewPayload, Asked::Case(..) | Asked::Window { .. }) => Reached::Unknown,
                (Stored::Vacated, Asked::Contents(_)) => Reached::Unestablished,
                (Stored::Vacated, Asked::Case(..)) => Reached::Unknown,
                (Stored::Vacated, Asked::Window { .. }) => {
                    unreachable!("windows are handled above")
                }
                (Stored::Value(value), Asked::Contents(_)) if beneath.is_empty() => {
                    Reached::Value(*value)
                }
                (Stored::Value(_), _) => Reached::Unknown,
                (Stored::ErasedScalar(index), Asked::Contents(_)) if beneath.is_empty() => {
                    Reached::ErasedTerm(*index)
                }
                (Stored::ErasedScalar(_), _) => Reached::Unknown,
                (Stored::Case(case), Asked::Case(_, excluded)) if beneath.is_empty() => {
                    case_selection(*case, excluded)
                }
                // The payload leaves of a construction have stores of their
                // own, which come after this one; what is left is the sum's
                // discriminator, or a payload of another case.
                (Stored::Case(_), _) => Reached::Unknown,
                // A zero establishment holds the first declared case of every
                // sum of the zero value. The zero operation's fresh destination
                // supplies its type; the checked backing suffix supplies the
                // queried path, independently of a borrowed logical subject.
                (Stored::Zeroed, Asked::Case(_, excluded)) => self
                    .zero_case(row.destination.root, beneath, concerns)?
                    .map_or(Reached::Unknown, |case| case_selection(case, excluded)),
                (Stored::Zeroed, Asked::Contents(_))
                    if let Observations::BytePredicate(predicate) = budget.observations
                        && let Some(Shape::Typed(carrier)) =
                            self.zero_shape(row.destination.root, beneath, concerns)?
                        && terminal_semantics::byte_predicate_carrier(
                            self.module.types.structural_types.iter(),
                            carrier,
                        )
                        && let StructuralTypeShape::FixedArray {
                            length: terminal_psi::ArrayExtent::Literal(length),
                            ..
                        } = self.declaration(carrier, concerns)?.shape =>
                {
                    // All octets are zero. No allocation depends on the array extent.
                    Reached::BytePredicate(match predicate {
                        semantic_vocabulary::ByteSequencePredicate::AsciiOnly
                        | semantic_vocabulary::ByteSequencePredicate::ValidUtf8 => true,
                        semantic_vocabulary::ByteSequencePredicate::NoNul => length == 0,
                        semantic_vocabulary::ByteSequencePredicate::NonEmpty => length != 0,
                    })
                }
                (Stored::Zeroed, Asked::Contents(_)) => self
                    .zero_scalar(row.destination.root, beneath, concerns)?
                    .map_or(Reached::Unknown, Reached::Zero),
                (Stored::Established, Asked::Contents(_))
                    if let Observations::BytePredicate(predicate) = budget.observations
                        && beneath.is_empty()
                        && let OperationKind::EstablishByteSequenceLiteral {
                            destination,
                            bytes,
                            ..
                        } = &self.operation(row.operation, concerns)?.kind
                        && *destination == row.destination.root
                        && row.destination.segments.is_empty() =>
                {
                    Reached::BytePredicate(predicate.holds_for(bytes))
                }
                (Stored::Established, Asked::Contents(_))
                    if beneath == [Segment::Extent]
                        && matches!(
                            self.operation(row.operation, concerns)?.kind,
                            OperationKind::ByteSequenceSubslice { .. }
                                | OperationKind::ElementViewSubslice { .. }
                                | OperationKind::EstablishByteSequenceLiteral { .. }
                                | OperationKind::EstablishElementView { .. }
                                | OperationKind::EstablishMutableElementView { .. }
                                | OperationKind::EstablishStructuralArray { .. }
                                | OperationKind::ReclassifyStorage { .. }
                        ) =>
                {
                    Reached::Extent(row.operation)
                }
                (Stored::Established, Asked::Contents(_))
                    if budget.observations != Observations::WholeInput
                        && budget.observations != Observations::None
                        && let [Segment::FixedIndex(lane)] = beneath
                        && matches!(
                            self.operation(row.operation, concerns)?.kind,
                            OperationKind::PackedIntegerUnary { .. }
                                | OperationKind::PackedIntegerBinary { .. }
                        ) =>
                {
                    Reached::PackedLane {
                        producer: row.operation,
                        lane: *lane,
                    }
                }
                (Stored::Established, Asked::Contents(leaf))
                    if budget.observations == Observations::WholeInput
                        && row.destination.segments.is_empty() =>
                {
                    if beneath.is_empty() {
                        Reached::Input(row.destination.root)
                    } else if let Some(exact) = self.interned(tables, leaf, concerns)? {
                        Reached::InputProjection(exact)
                    } else {
                        Reached::Established(beneath.len())
                    }
                }
                (Stored::Established | Stored::ViewPayload, Asked::Contents(leaf)) => {
                    let lookup = |candidate: &Lineage| -> Checked<Option<ValueId>> {
                        let values = self.boundaries.call_values(index(row.operation.get()));
                        if let Some(place) = self.interned(tables, candidate, concerns)?
                            && let Ok(found) =
                                values.binary_search_by_key(&place, |(place, _)| *place)
                        {
                            return Ok(Some(values[found].1));
                        }
                        // A callee can refer to a loop parameter where the
                        // caller observes the original, forwarded selector.
                        if candidate
                            .segments
                            .iter()
                            .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
                        {
                            for &(place, value) in values {
                                let path = lineage(self.machine, &tables.places, place)?;
                                if self.same_indexed_snapshot(row.block, &path, candidate, budget) {
                                    return Ok(Some(value));
                                }
                            }
                        }
                        Ok(None)
                    };
                    let mut named = if budget.observations != Observations::None {
                        lookup(leaf)?
                    } else {
                        None
                    };
                    // A callee's `ensures` names the storage through the call's
                    // displayed argument place (such as a domain-weakened view).
                    // When that argument uniquely resolves to this exact backing,
                    // the postcondition value supplies the backing's leaf too.
                    // Never remap `Stored::ViewPayload` through a different
                    // displayed view (e.g., a non-zero subslice).
                    if named.is_none()
                        && matches!(row.stored, Stored::Established)
                        && budget.observations != Observations::None
                        && row.backing.single_place().is_some()
                        && row.destination != row.backing.place
                    {
                        let displayed = row.destination.beneath(beneath);
                        named = lookup(&displayed)?;
                    }
                    if let Some(named) = named {
                        let supply = Supply::Boundary {
                            value: named,
                            depth: beneath.len(),
                        };
                        return Ok(if weakened {
                            supply.without_identity()
                        } else {
                            supply
                        });
                    } else if matches!(row.stored, Stored::Established)
                        && row.backing.place.segments.is_empty()
                        && matches!(self.root_kind(leaf.root, concerns)?,
                            StructuralPlaceKind::OperationResult { producer, .. }
                                if producer == row.operation)
                        && self
                            .operation(row.operation, concerns)?
                            .kind
                            .declared_invocation()
                            .is_some()
                    {
                        Reached::Established(beneath.len())
                    } else {
                        Reached::Unknown
                    }
                }
                // Established storage holds the case its names at this
                // call's return stand for. What the callee's `ensures`
                // says of them is a proposition the caller assumes there.
                (Stored::Established, Asked::Case(sum, _)) => {
                    let names = self.boundaries.call_case_values(index(row.operation.get()));
                    if !names.is_empty() {
                        self.named_case(tables, sum, Some(row.operation), names, concerns)?
                    } else {
                        Reached::Unknown
                    }
                }
                // A window is answered by the row alone, above.
                (
                    Stored::Zeroed | Stored::Established | Stored::IdentityTransfer(_),
                    Asked::Window { .. },
                ) => {
                    return Err(
                        self.foreign(concerns, "a window is followed into a store's contents")
                    );
                }
                (Stored::IdentityTransfer(source), Asked::Contents(_) | Asked::Case(..)) => {
                    if self.is_pure_value_projection(&row.destination, beneath, concerns)? {
                        let leaf = source.beneath(beneath);
                        let asked = match asked {
                            Asked::Contents(_) => Asked::Contents(&leaf),
                            Asked::Case(_, excluded) => Asked::Case(&leaf, excluded),
                            Asked::Window { .. } => unreachable!("handled above"),
                        };
                        let before = row.position - 1;
                        let supply = self
                            .reaching_supply_with_solved(
                                references,
                                tables,
                                asked,
                                row.block,
                                before,
                                budget,
                                solved_init,
                                concerns,
                            )?
                            .within(beneath.len());
                        return Ok(if weakened {
                            supply.without_identity()
                        } else {
                            supply
                        });
                    }
                    if let Some(established) = self.log[..row_index].iter().rposition(|prev| {
                        prev.operation == row.operation
                            && matches!(prev.stored, Stored::Established)
                    }) {
                        row_index = established;
                        continue;
                    }
                    Reached::Unknown
                }
                (Stored::Moved(source), _) => {
                    let carry_depth = !weakened
                        && budget.observations == Observations::Boundary
                        && matches!(asked, Asked::Contents(_))
                        && !matches!(budget.used, Some(ProgramPoint::BeforeCleanup { .. }))
                        && budget.crossed_entries.is_uncrossed(index(row.block.get()))
                        && !beneath.is_empty()
                        && beneath.iter().all(|step| {
                            matches!(
                                step,
                                Segment::Field(_) | Segment::Case(_) | Segment::FixedIndex(_)
                            )
                        });
                    let leaf = source.beneath(beneath);
                    let asked = match asked {
                        Asked::Contents(_) => Asked::Contents(&leaf),
                        Asked::Case(_, excluded) => Asked::Case(&leaf, excluded),
                        Asked::Window { .. } => {
                            return Err(self.foreign(concerns, "a window is followed into a copy"));
                        }
                    };
                    // Follow the source at the transfer's prestate. Only
                    // the operand's own selectors can justify its typing;
                    // the suffix from the destination must be static.
                    let before = row.position - 1;
                    let supply = if carry_depth {
                        let backing =
                            self.backing(references, &leaf, row.block, before, concerns)?;
                        let at = (row.block, before);
                        let depth = self.borrowed_transfer_depth(
                            tables,
                            &leaf,
                            &backing,
                            source,
                            &row.destination,
                            at,
                            concerns,
                        )?;
                        self.reaching_backing_supply_with_solved(
                            references,
                            tables,
                            asked,
                            &backing,
                            at,
                            depth,
                            budget,
                            solved_init,
                            concerns,
                        )?
                    } else {
                        self.reaching_supply_with_solved(
                            references,
                            tables,
                            asked,
                            row.block,
                            before,
                            budget,
                            solved_init,
                            concerns,
                        )?
                    }
                    .within(beneath.len());
                    return Ok(if weakened {
                        supply.without_identity()
                    } else {
                        supply
                    });
                }
            };
            return Ok(Supply::Direct(if weakened {
                reached.without_identity()
            } else {
                reached
            }));
        }
    }

    /// Follow a branch's Boolean value back to a membership observation in
    /// the same block. Matching a Boolean literal compares against that
    /// literal, so the matching edge can either affirm or refute the test.
    pub(in crate::storage::places) fn membership_test(
        &self,
        tables: &MachineTables,
        (mut value, mut holds): (ValueId, bool),
        block: BlockId,
        concerns: Construct,
    ) -> Checked<Option<(&'a Operation, usize, bool)>> {
        let producer = |value| {
            let origin = tables.values.checked(value, self.machine, concerns)?.origin;
            match origin {
                ValueOrigin::Operation(id) => self.operation(id, concerns).map(Some),
                ValueOrigin::MachineParameter { .. }
                | ValueOrigin::MachineResult
                | ValueOrigin::BlockParameter { .. }
                | ValueOrigin::StorageContent { .. }
                | ValueOrigin::StorageCase { .. } => Ok(None),
            }
        };
        let literal = |value| -> Checked<Option<bool>> {
            Ok(match producer(value)?.map(|operation| &operation.kind) {
                Some(OperationKind::BooleanConstant { value }) => Some(*value),
                _ => None,
            })
        };
        let mut before = usize::MAX;
        while let Some(operation) = producer(value)? {
            let (owner, after) = self
                .graph
                .locate(ProgramPoint::AfterOperation(operation.id))?;
            if owner != block || after >= before {
                return Ok(None);
            }
            before = after;
            match operation.kind {
                OperationKind::StructuralCaseMembership { .. } => {
                    return Ok(Some((operation, after, holds)));
                }
                OperationKind::BooleanNot { operand } => {
                    value = operand;
                    holds = !holds;
                }
                OperationKind::BooleanEqual { left, right } => {
                    let Some((operand, expected)) = (match (literal(left)?, literal(right)?) {
                        (Some(expected), None) => Some((right, expected)),
                        (None, Some(expected)) => Some((left, expected)),
                        (Some(_), Some(_)) | (None, None) => None,
                    }) else {
                        return Ok(None);
                    };
                    value = operand;
                    holds = holds == expected;
                }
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
                | OperationKind::EstablishStructuralCase { .. }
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
                | OperationKind::EstablishRecord { .. }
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
                | OperationKind::AtomicFence { .. } => return Ok(None),
            }
        }
        Ok(None)
    }

    /// The spelling of a returned borrow can differ from the caller's place.
    /// Only one exact, statically identified sum may carry a case fact
    /// between those paths.
    fn same_fixed_sum(
        &self,
        observed: &Lineage,
        tested: &Backing,
        watched: &Backing,
        concerns: Construct,
    ) -> bool {
        let Some(ty) = self.projection_type(observed, concerns) else {
            return false;
        };
        self.projection_type(&watched.place, concerns) == Some(ty)
            && tested.same_single_region(watched)
            && tested.single_place().is_some_and(|place| {
                observed
                    .segments
                    .iter()
                    .chain(&watched.place.segments)
                    .chain(&place.segments)
                    .all(|part| !matches!(part, Segment::RuntimeIndex { .. }))
            })
    }

    /// What taking an edge from `from` into `into` establishes about the
    /// case of `sum`, when it establishes anything.
    /// structural_access.md: "A dominating membership test or dispatch
    /// supplies that fact."
    ///
    /// - An edge of a `StructuralCase` on exactly this place establishes
    ///   its case. When several of its edges enter the block, as into a
    ///   wildcard arm, no one case is established.
    /// - A conditional edge that affirms a membership test of this place
    ///   establishes the case. A refuting edge excludes it. The test must
    ///   stand in the branching block with no intervening write to the sum
    ///   or a place above it.
    ///
    /// A membership whose path crosses a runtime element reads "some
    /// element": it "names no canonical sum and keys no case fact"
    /// (structural_access.md, case observation), so its true edge
    /// establishes nothing either.
    pub(in crate::storage::places) fn case_on_edge(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        watched: &Backing,
        excluded: Option<StructuralCaseId>,
        (from, into): (BlockId, BlockId),
        use_block: BlockId,
        crossed: &CrossedEntries,
        concerns: Construct,
    ) -> Checked<Option<Reached>> {
        let sum = &watched.place;
        match &self.block(from)?.terminator {
            Terminator::StructuralCase {
                source,
                path,
                cases,
            } => {
                let selected = self.stored_at(*source, path, concerns)?;
                if selected != *sum && selected.segments.contains(&Segment::Referent) {
                    // Dispatch reads its subject after the last operation.
                    // Resolve the borrow there, before the arm can rebind it.
                    let tested = self.backing(
                        references,
                        &selected,
                        from,
                        self.block(from)?.operations.len(),
                        concerns,
                    )?;
                    if !self.same_fixed_sum(&selected, &tested, watched, concerns) {
                        return Ok(None);
                    }
                } else if selected != *sum {
                    // Canonicalize an exact forwarded incoming-view `BlockParameter`
                    // element so `StructuralCase` matches the canonicalized watched
                    // cell while still requiring the exact same runtime selector
                    // evaluation at `from` and `use_block`.
                    let forwarded_matches = self
                        .forwarded_incoming_view_element(
                            references,
                            &selected,
                            (from, self.block(from)?.operations.len()),
                            concerns,
                        )?
                        .is_some_and(|canonical| canonical == *sum);
                    if !forwarded_matches {
                        // The reaching walk follows a borrowed block input to its
                        // caller's storage. The dispatch still names the input.
                        // Its exact inline path identifies that storage only until
                        // the next entry or a fresh evaluation of a selector.
                        let Some(owner) = watched.inline_borrowed_input(&selected) else {
                            return Ok(None);
                        };
                        if !crossed.is_uncrossed(index(owner.get())) {
                            return Ok(None);
                        }
                    }
                    for segment in &selected.segments {
                        if let Segment::RuntimeIndex { selector } = segment
                            && !self.with_index_relations(|relations| {
                                crossed.with_bool_slice(|entries| {
                                    relations.same_evaluation(*selector, from, use_block, entries)
                                })
                            })
                        {
                            return Ok(None);
                        }
                    }
                }
                let mut tag_mask = SumTagMask::empty();
                for edge in cases {
                    if edge.target == into {
                        tag_mask.insert_variant(index(edge.case.get()));
                    }
                }
                if tag_mask.is_empty() {
                    return Ok(None);
                }
                Ok(Some(match excluded {
                    None => match tag_mask.exact_variant() {
                        Some(only_slot) => {
                            let case_id = StructuralCaseId::new((only_slot + 1) as u64)
                                .expect("dense case identity");
                            Reached::Case(case_id)
                        }
                        None => Reached::Unknown,
                    },
                    Some(excluded_case) => {
                        if !tag_mask.contains(index(excluded_case.get())) {
                            Reached::ExcludedCase
                        } else {
                            Reached::Unknown
                        }
                    }
                }))
            }
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let Some(taken) = (match (when_true.target == into, when_false.target == into) {
                    (true, false) => Some(true),
                    (false, true) => Some(false),
                    (true, true) | (false, false) => None,
                }) else {
                    return Ok(None);
                };
                let Some((
                    Operation {
                        kind: OperationKind::StructuralCaseMembership { source, path, case },
                        ..
                    },
                    after,
                    selected,
                )) = self.membership_test(tables, (*condition, taken), from, concerns)?
                else {
                    return Ok(None);
                };
                let fact = if selected {
                    case_selection(*case, excluded)
                } else if excluded == Some(*case) {
                    Reached::ExcludedCase
                } else {
                    return Ok(None);
                };
                let observed = self.stored_at(*source, path, concerns)?;
                if observed
                    .segments
                    .iter()
                    .chain(&sum.segments)
                    .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
                {
                    return Ok(None);
                }
                let tested = self.backing_access(
                    references,
                    &observed,
                    from,
                    after
                        .checked_sub(1)
                        .ok_or_else(|| self.foreign(concerns, "a case test has no prestate"))?,
                    concerns,
                )?;
                let same_path = observed == *sum;
                if !same_path {
                    if !self.same_fixed_sum(&observed, &tested.storage, watched, concerns) {
                        return Ok(None);
                    }
                } else if !tested.storage.same_single_region(watched)
                    && !(tested.storage.current_subject_contains(watched, crossed)
                        && watched.current_subject_contains(&tested.storage, crossed))
                {
                    return Ok(None);
                }
                // Releasing the temporary borrow cannot change a case observed on
                // the original sum. Re-reading through the same pointer still
                // depends on its binding surviving until the branch.
                let retired = self.log.iter().any(|row| {
                    row.block == from
                        && row.position > after
                        && (Asked::Case(sum, excluded).ended_by(
                            self,
                            &tested.storage,
                            row,
                            crossed,
                        ) || same_path
                            && tested.pointers.iter().any(|pointer| {
                                crate::places::overlap(&self.field_overlaps, &row.backing, pointer)
                            }))
                });
                Ok((!retired).then_some(fact))
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => Ok(None),
        }
    }

    /// What the place asked about holds on every path to the point `up_to`
    /// of `block`: the one reaching walk. It answers what a scalar leaf
    /// holds and which case a sum is established as; the two differ only in
    /// which rows end a path and in what an edge can establish.
    /// A helper can change a slice's bytes while keeping its original window.
    /// Preserve a length fact only after proving the same descriptor survives
    /// every normal return through each overlapping loan.
    pub(in crate::storage::places) fn call_preserves_extent(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        asked: Asked<'_>,
        row: &Logged,
        concerns: Construct,
    ) -> Checked<bool> {
        let (Stored::Established, Asked::Contents(leaf)) = (&row.stored, asked) else {
            return Ok(false);
        };
        let Some((Segment::Extent, parent)) = leaf.segments.split_last() else {
            return Ok(false);
        };
        let descriptor = Lineage {
            root: leaf.root,
            segments: parent.to_vec(),
        };
        let operation = self.operation(row.operation, concerns)?;
        if crate::call_contracts::operation_inputs(operation).is_none() {
            return Ok(false);
        }
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let position = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "call observation has no operation position"))?;
        let at = (
            block,
            u32::try_from(position)
                .map_err(|_| self.foreign(concerns, "call observation position exceeds u32"))?,
        );
        let watched = self.backing(references, &descriptor, block, position, concerns)?;
        let mut covered = false;
        let mut boundary_preserves = None;
        for (parameter, argument) in operation.kind.structural_arguments().iter().enumerate() {
            if !matches!(
                argument.access,
                terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) {
                continue;
            }
            let actual = self.argument(argument, concerns)?;
            let actual = self.backing(references, &actual, block, position, concerns)?;
            if !crate::places::overlap(&self.field_overlaps, &watched, &actual) {
                continue;
            }
            // Replacing one element leaves its enclosing sequence's length
            // intact. A deeper projection can traverse an embedded descriptor.
            let empty_crossed = CrossedEntries::new(0);
            if matches!(
                watched.relative_suffix(&actual, &empty_crossed),
                Some([Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }])
            ) {
                covered = true;
                continue;
            }
            let Some(suffix) = actual.relative_suffix(&watched, &empty_crossed) else {
                return Ok(false);
            };
            let relative = Lineage {
                root: watched.place.root,
                segments: suffix.to_vec(),
            };
            let Some(relative) = relative.descriptor_location() else {
                return Ok(false);
            };
            let preserves = if matches!(operation.kind, OperationKind::BoundaryCall { .. }) {
                // The boundary contract preserves a whole descriptor's shape;
                // its payload contents still receive the call's write row.
                relative.path.is_empty()
                    && *boundary_preserves.get_or_insert_with(|| {
                        terminal_semantics::descriptor_results::boundary_call_preserves_descriptor_storage(
                            self.module,
                            self.lowered,
                            operation,
                        )
                    })
            } else {
                references
                    .call_preserves_descriptor_storage(self.machine, at, parameter, &relative.path)
                    .map_err(|detail| self.foreign(concerns, detail))?
                    || (relative.path.is_empty()
                        && self
                            .bodyless_direct_view_preserves_extent(operation, parameter, argument))
            };
            if !preserves {
                return Ok(false);
            }
            covered = true;
        }
        Ok(covered)
    }

    /// A bodyless direct call or callable whose formal is a direct canonical
    /// view (`@mutable [u8]`, `@mutable [T]`, or a bounded view with
    /// `access: None`) lends the view's elements, not the caller's descriptor
    /// storage. Its length survives the call while element facts are still
    /// invalidated by the call's write row.
    fn bodyless_direct_view_preserves_extent(
        &self,
        operation: &terminal_psi::Operation,
        parameter: usize,
        argument: &terminal_psi::StructuralArgument,
    ) -> bool {
        let formal = if let Some(call) = terminal_psi::direct_call_parts(&operation.kind) {
            let Some(callee) = self.module.machine(call.callee) else {
                return false;
            };
            if !callee.blocks.is_empty() {
                return false;
            }
            callee.structural_parameters.get(parameter)
        } else if let Some(call) = operation.kind.callable_invocation() {
            let Some(contract) = self.module.execution.callables.contract(call.contract) else {
                return false;
            };
            contract.structural_parameters.get(parameter)
        } else {
            return false;
        };
        let Some(formal) = formal else {
            return false;
        };
        formal.access == argument.access
            && self
                .module
                .structural_type(formal.structural_type)
                .is_some_and(|decl| decl.shape.is_canonical_view_descriptor())
    }

    /// Whether `block` is the machine entry or belongs to a control-flow
    /// cycle: at such a block incoming facts do not dominate across backedges,
    /// so head contracts and input inference name the block's entry snapshots.
    pub(in crate::storage::places) fn cuts_incoming_facts(&self, block: BlockId) -> Checked<bool> {
        Ok(block == self.graph.entry() || self.graph.in_cycle(block)?)
    }

    /// Whether a window on a block formal is closed at a point outside the
    /// formal's scope. A block formal names storage only in its own block and
    /// the blocks that block dominates; an edge that passes it on renames it
    /// to the receiving block's formal. Walk forward from the formal's block:
    /// an edge that passes the formal on whole is a whole use that consumes
    /// the window, so the clause is proved there (dependent_values.md,
    /// "Invariant windows"), and the receiving formal's binding establishes a
    /// whole value, so that path ends; an edge into a dominated block keeps
    /// the formal in scope and the walk continues. When the opening write
    /// lies in the walked scope, the asked point does not, and no edge leaves
    /// the scope without passing the formal, every path from the opening
    /// write to the point is closed: a path that never enters the scope never
    /// passed the opening write. Any other shape, including a dispatch arm
    /// that binds the formal, keeps the ordinary walk, which refuses a
    /// backing it cannot name.
    pub(in crate::storage::places) fn window_handed_off(
        &self,
        place: &Lineage,
        opened_by: OperationId,
        (block, up_to): (BlockId, usize),
        used: Option<ProgramPoint>,
        concerns: Construct,
    ) -> Checked<bool> {
        let StructuralPlaceKind::BlockParameter { block: owner, .. } =
            self.root_kind(place.root, concerns)?
        else {
            return Ok(false);
        };
        let used = match used {
            Some(used) => used,
            None => {
                let operations = &self.block(block)?.operations;
                match up_to.min(operations.len()).checked_sub(1) {
                    Some(last) => ProgramPoint::AfterOperation(operations[last].id),
                    None => ProgramPoint::BlockEntry(block),
                }
            }
        };
        let scope = ProgramPoint::BlockEntry(owner);
        if self.graph.dominates(scope, used)? {
            return Ok(false);
        }
        let (opened_in, _) = self.graph.locate(ProgramPoint::AfterOperation(opened_by))?;
        let block_count = self.graph.block_count();
        let mut walked = InlineBitset::new();
        let mut pending = vec![owner];
        while let Some(current) = pending.pop() {
            let slot = index(current.get());
            if slot >= block_count {
                return Err(self.foreign(concerns, "a block is outside its machine"));
            }
            if !walked.insert(slot) {
                continue;
            }
            let terminator = &self.block(current)?.terminator;
            let successors = terminator.successor_edges();
            let bindings = terminator.successor_block_arguments();
            if successors.len() != bindings.len() {
                return Err(self.foreign(concerns, "an edge has no complete binding roster"));
            }
            // Only a jump's arguments are a whole use that consumes the
            // window (`touches`); a dispatch arm's binding is not.
            let consumes = matches!(terminator, Terminator::Jump { .. });
            for ((edge, into), arguments) in successors.into_iter().zip(bindings) {
                let mut passed = false;
                for argument in arguments.iter().filter(|_| consumes) {
                    let argument = self.argument(argument, Construct::Edge(edge))?;
                    passed |= argument.root == place.root
                        && place.segments.starts_with(&argument.segments);
                }
                if passed {
                    continue;
                }
                if into == owner
                    || !self
                        .graph
                        .dominates(scope, ProgramPoint::BlockEntry(into))?
                {
                    return Ok(false);
                }
                pending.push(into);
            }
        }
        Ok(walked.contains(index(opened_in.get())))
    }
}
