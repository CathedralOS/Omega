// Validates and caches incoming structural block-parameter bindings and traces view element types across block arrivals.

use super::super::*;
use std::cell::OnceCell;

#[derive(Default)]
pub(in crate::storage::places) struct Arrival {
    borrowed: OnceCell<bool>, // True only for non-owned, non-descriptor block formals.
    sources: OnceCell<Vec<(BlockId, Lineage)>>, // Populated only after every incoming edge's arity, access, and carrier match.
}

impl Storage<'_> {
    pub(in crate::storage::places) fn is_borrowed_arrival(
        &self,
        root: PlaceId,
        concerns: Construct,
    ) -> Checked<bool> {
        let StructuralPlaceKind::BlockParameter { block, position } =
            self.root_kind(root, concerns)?
        else {
            return Ok(false);
        };
        let Some(target) = self.lowered.blocks.get(index(block.get())) else {
            return Ok(false);
        };
        let position = position as usize;
        if !target
            .structural_parameters
            .get(position)
            .is_some_and(|parameter| parameter.place == root)
        {
            return Ok(false);
        }
        let slot = self.arrival_slot(block, position);
        Ok(*slot.borrowed.get_or_init(|| {
            terminal_semantics::arrival_parameter(self.lowered, root).is_some_and(|parameter| {
                parameter.access != StructuralAccess::Owned
                    && !self.type_index.is_descriptor(parameter.structural_type)
            })
        }))
    }

    /// Follow a view to the element of its actual backing. Copies and
    /// subslices preserve the descriptor kind. Only a checked shared
    /// representation conversion can change it. Folded calls can rename
    /// element IDs at block boundaries. A cycle alone proves nothing.
    pub(in crate::storage::places) fn view_arrives_with_element(
        &self,
        view: &StructuralArgument,
        element: StructuralTypeId,
        concerns: Construct,
    ) -> Checked<bool> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum ViewKind {
            Bytes,
            Elements(StructuralTypeId),
        }
        let view_of = |place: &Lineage| {
            let ty = self.projection_type(place, concerns)?;
            match self.declaration(ty, concerns).ok()?.shape {
                StructuralTypeShape::ElementView { element, .. } => {
                    Some(ViewKind::Elements(element))
                }
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                ) => Some(ViewKind::Bytes),
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => None,
            }
        };
        let mut pending = vec![self.argument(view, concerns)?];
        let mut seen = SeenLineageSet::default();
        let mut entered = false;
        while let Some(place) = pending.pop() {
            let Some(entry_index) = seen.insert(place) else {
                continue;
            };
            let place = seen.get(entry_index);
            let Some(selected) = view_of(place) else {
                return Ok(false);
            };
            if selected == ViewKind::Elements(element) {
                entered = true;
                continue;
            }
            if !place.segments.is_empty() {
                return Ok(false);
            }
            match self.root_kind(place.root, concerns)? {
                StructuralPlaceKind::BlockParameter { block, position } => {
                    let mut compatible = true;
                    self.visit_incoming_storage(
                        self.block(block)?,
                        position as usize,
                        concerns,
                        |_, actual| {
                            let incoming = view_of(actual);
                            compatible &= incoming == Some(selected)
                                || (!self.nominal_calls.is_empty()
                                    && matches!(
                                        (selected, incoming),
                                        (ViewKind::Elements(_), Some(ViewKind::Elements(_)))
                                    ));
                            pending.push(actual.clone());
                            Ok(())
                        },
                    )?;
                    if !compatible {
                        return Ok(false);
                    }
                }
                StructuralPlaceKind::OperationResult { producer, .. } => {
                    let operation = self.operation(producer, concerns)?;
                    let source = match &operation.kind {
                        // Formation independently checks the captured length,
                        // layout tiling and access. Follow its exact operand.
                        OperationKind::EstablishElementView {
                            source,
                            region: terminal_psi::ElementViewRegion::WholeRepresentation { .. },
                            ..
                        } if view.access == StructuralAccess::SharedBorrow
                            && source.access == StructuralAccess::SharedBorrow =>
                        {
                            let backing = self.argument(source, concerns)?;
                            if !matches!(view_of(&backing), Some(ViewKind::Elements(_))) {
                                return Ok(false);
                            }
                            pending.push(backing);
                            continue;
                        }
                        OperationKind::EstablishElementView {
                            source,
                            region: terminal_psi::ElementViewRegion::WholeCollection,
                            ..
                        }
                        | OperationKind::ElementViewSubslice { source, .. }
                        | OperationKind::ByteSequenceSubslice { source, .. } => {
                            self.argument(source, concerns)?
                        }
                        OperationKind::StructuralLeafCopy { source, path } => {
                            self.stored_at(*source, path, concerns)?
                        }
                        OperationKind::StructuralCaseLeafCopy { source, path } => {
                            self.canonical_stored_at(*source, path, concerns)?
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
                        | OperationKind::StructuralCaseMembership { .. }
                        | OperationKind::MoveStructuralValue { .. }
                        | OperationKind::DecomposeStructuralValue { .. }
                        | OperationKind::TransformContent { .. }
                        | OperationKind::EstablishByteSequenceConcatenation { .. }
                        | OperationKind::EstablishByteSequenceLiteral { .. }
                        | OperationKind::ByteSequenceLength { .. }
                        | OperationKind::ByteSequenceRead { .. }
                        | OperationKind::ByteSequenceWrite { .. }
                        | OperationKind::ByteSequencePredicate { .. }
                        | OperationKind::ByteSequenceEqual { .. }
                        | OperationKind::EstablishElementView { .. }
                        | OperationKind::EstablishMutableElementView { .. }
                        | OperationKind::ElementViewLength { .. }
                        | OperationKind::ElementViewRead { .. }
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
                        | OperationKind::AtomicFence { .. } => return Ok(false),
                    };
                    if view_of(&source) != Some(selected) {
                        return Ok(false);
                    }
                    pending.push(source);
                }
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::Result
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => return Ok(false),
            }
        }
        // `entered` stays false if we only traverse cycles without reaching a
        // matching element view, so cyclic arrivals fail closed.
        Ok(entered)
    }

    /// Visit every incoming binding of one block input in checker order.
    /// Retain its argument lineages only after each edge and its requested
    /// observation have been checked.
    pub(in crate::storage::places) fn visit_incoming_storage(
        &self,
        target: &Block,
        position: usize,
        concerns: Construct,
        mut visit: impl FnMut(BlockId, &Lineage) -> Checked<()>,
    ) -> Checked<()> {
        let slot = &self.arrival_slot(target.id, position).sources;
        if let Some(sources) = slot.get() {
            for (predecessor, source) in sources {
                visit(*predecessor, source)?;
            }
            return Ok(());
        }
        let parameter = &target.structural_parameters[position];
        let mut predecessors = self.graph.predecessors(target.id)?.to_vec();
        if predecessors.len() > 1 {
            if !predecessors.is_sorted() {
                predecessors.sort_unstable();
            }
            predecessors.dedup();
        }
        let mut sources = Vec::new();
        for predecessor in predecessors {
            let terminator = &self.block(predecessor)?.terminator;
            let successors = terminator.successor_edges();
            let bindings = terminator.successor_block_arguments();
            if successors.len() != bindings.len() {
                return Err(self.foreign(concerns, "an edge has no complete binding roster"));
            }
            for ((edge, into), arguments) in successors.into_iter().zip(bindings) {
                if into != target.id {
                    continue;
                }
                if arguments.len() != target.structural_parameters.len() {
                    return Err(self.foreign(
                        Construct::Edge(edge),
                        "structural edge arguments differ from the target telescope",
                    ));
                }
                let argument = &arguments[position];
                if !terminal_psi::structural_access_covers(argument.access, parameter.access) {
                    return Err(self.foreign(
                        Construct::Edge(edge),
                        "a structural edge argument has insufficient access",
                    ));
                }
                let source = self.argument(argument, Construct::Edge(edge))?;
                if !terminal_semantics::successor_argument_carrier_matches(
                    self.types,
                    Some((
                        terminal_semantics::calls::NominalTailCalls {
                            module: self.module,
                            caller: self.lowered,
                            rows: self.nominal_calls,
                        },
                        terminator,
                    )),
                    self.root_type(argument.place, Construct::Edge(edge))?,
                    argument,
                    parameter,
                ) {
                    return Err(self.foreign(
                        Construct::Edge(edge),
                        "a structural edge argument has another type",
                    ));
                }
                visit(predecessor, &source)?;
                sources.push((predecessor, source));
            }
        }
        if sources.is_empty() {
            return Err(self.foreign(concerns, "a block formal has no incoming binding"));
        }
        slot.get_or_init(|| sources);
        Ok(())
    }
}

const INLINE_SEEN_LINEAGE_LIMIT: usize = 16;

#[inline]
fn mix_lineage_u64(hash: u64, value: u64) -> u64 {
    let low = value & 0xFFFF_FFFF;
    let high = value >> 32;
    let mixed = ((hash & 0x01FF_FFFF_FFFF_FFFF) << 7)
        ^ (hash >> 11)
        ^ (low << 13)
        ^ (high << 23)
        ^ low
        ^ high;
    mixed ^ (mixed >> 31)
}

fn lineage_hash(lineage: &Lineage) -> u64 {
    let mut hash = mix_lineage_u64(lineage.root.get(), lineage.segments.len() as u64);
    for &segment in &lineage.segments {
        let (tag, payload) = match segment {
            Segment::Field(id) => (1u64, id.get()),
            Segment::Case(id) => (2u64, id.get()),
            Segment::FixedIndex(segment_index) => (3u64, segment_index),
            Segment::RuntimeIndex { selector } => (4u64, selector.get()),
            Segment::Referent => (5u64, 0u64),
            Segment::Extent => (6u64, 0u64),
            Segment::FixedRange { start, end } => (7u64, start ^ end.rotate_left(17)),
            Segment::RepresentationView { .. } => (8u64, 0u64),
            Segment::AnyElement => (9u64, 0u64),
            Segment::UnknownContents => (10u64, 0u64),
        };
        hash = mix_lineage_u64(hash, (tag << 56) ^ payload);
    }
    hash ^ (hash >> 33) ^ (hash >> 16)
}

const EMPTY_LINEAGE_SLOT: u32 = u32::MAX;

/// Zero-clone-on-visit lineage deduplication set: scans inline up to 16 entries
/// without allocating a slot table, then spills into an open-addressed power-of-two
/// index table for O(1) amortized membership checks.
#[derive(Default)]
struct SeenLineageSet {
    entries: Vec<(u64, Lineage)>, // `(key_hash, lineage)` pairs; `slots` indexes into this vec so lookups never clone.
    slots: Vec<u32>, // Empty for inline linear scans (`<= 16` entries); power-of-two open-addressed table once spilled, with `EMPTY_LINEAGE_SLOT` as sentinel.
}

impl SeenLineageSet {
    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_LINEAGE_SLOT)
            .expect("SeenLineageSet entry index fits in u32 slot")
    }

    fn get(&self, entry_index: usize) -> &Lineage {
        &self.entries[entry_index].1
    }

    fn insert(&mut self, lineage: Lineage) -> Option<usize> {
        let key_hash = lineage_hash(&lineage);
        if self.slots.is_empty() {
            for (existing_hash, existing_lineage) in &self.entries {
                if *existing_hash == key_hash && *existing_lineage == lineage {
                    return None;
                }
            }
            let entry_index = self.entries.len();
            self.entries.push((key_hash, lineage));
            if self.entries.len() > INLINE_SEEN_LINEAGE_LIMIT {
                self.rehash(64);
            }
            return Some(entry_index);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        loop {
            let slot_value = self.slots[slot_index];
            if slot_value == EMPTY_LINEAGE_SLOT {
                break;
            }
            let (existing_hash, existing_lineage) = &self.entries[slot_value as usize];
            if *existing_hash == key_hash && *existing_lineage == lineage {
                return None;
            }
            slot_index = (slot_index + 1) & mask;
        }
        let entry_index = self.entries.len();
        self.entries.push((key_hash, lineage));
        // Keep load factor <= 70% using integer multiplication to avoid division on the hot path.
        if self.entries.len() * 10 >= self.slots.len() * 7 {
            self.rehash(self.slots.len() * 2);
        } else {
            self.slots[slot_index] = Self::encode_slot(entry_index);
        }
        Some(entry_index)
    }

    fn rehash(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_LINEAGE_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, (key_hash, _)) in self.entries.iter().enumerate() {
            let mut slot_index = (*key_hash as usize) & mask;
            while slots[slot_index] != EMPTY_LINEAGE_SLOT {
                slot_index = (slot_index + 1) & mask;
            }
            slots[slot_index] = Self::encode_slot(entry_index);
        }
        self.slots = slots;
    }
}

#[cfg(test)]
mod tests {
    use super::{Lineage, PlaceId, SeenLineageSet, Segment};

    #[test]
    fn seen_lineage_set_handles_inline_spill_growth_and_segments() {
        let mut seen = SeenLineageSet::default();
        for raw in (1u64..=80).rev() {
            let root_only = Lineage {
                root: PlaceId::new(raw).unwrap(),
                segments: Vec::new(),
            };
            let entry_index = seen.insert(root_only.clone()).expect("first insert");
            assert_eq!(seen.get(entry_index), &root_only);
            assert_eq!(seen.insert(root_only), None);
        }
        // Same root with a segment path is distinct from the bare root.
        for raw in 1u64..=40 {
            let indexed = Lineage {
                root: PlaceId::new(raw).unwrap(),
                segments: vec![Segment::FixedIndex(raw)],
            };
            let entry_index = seen.insert(indexed.clone()).expect("segmented insert");
            assert_eq!(seen.get(entry_index), &indexed);
            assert_eq!(seen.insert(indexed), None);
        }
    }
}
