//! After if-conversion the two subtracts, compare and select share a straight
//! line. Prove their operands and the loop recurrence together. A map writes
//! one exclusive output, while a sum may only read memory. In either case
//! the existing counted-loop emitter owns the entire scalar fallback.

// Submodule layout: `expression` symbolically tracks inputs, integer extensions,
// subtractions, and selects to distinguish ordered vs. wrapped absolute
// differences; `accumulate` plans the horizontal reduction and `BYTE_BATCH`
// cutoff that keeps 16-bit NEON `UADALP` lanes from overflowing.

use super::*;
use selected_instructions::{
    PackedDifferenceOp, SelectedInstructionKind as Kind, SelectedValueTransport,
    compaction::successor_registers,
};

mod expression;
use expression::{Difference, Extension, Value};
mod accumulate;
pub(in crate::auto_vectorize) use accumulate::{BYTE_BATCH, byte_cutoff};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::auto_vectorize) enum Operation {
    Ordered(PackedDifferenceOp),
    SignedHalfwords,
    WrappedHalfwords,
    WrappedWords,
}

impl Operation {
    fn new(form: Difference, bytes: u8) -> Option<Self> {
        use PackedDifferenceOp::*;
        Some(match (form, bytes) {
            (Difference::Ordered { signed: false }, 1) => Self::Ordered(AbsDiffU8x16),
            (Difference::Ordered { signed: false }, 2) => Self::Ordered(AbsDiffU16x8),
            (Difference::Ordered { signed: true }, 2) => Self::SignedHalfwords,
            (Difference::Ordered { signed: false }, 4) => Self::Ordered(AbsDiffU32x4),
            (Difference::Ordered { signed: true }, 4) => Self::Ordered(AbsDiffI32x4),
            (Difference::Wrapped, 2) => Self::WrappedHalfwords,
            (Difference::Wrapped, 4) => Self::WrappedWords,
            _ => return None,
        })
    }

    pub(in crate::auto_vectorize) fn binary(
        self,
        constraints: &SelectedConstraintKeys,
    ) -> Option<(Kind, RegisterConstraintKey)> {
        let keys = constraints;
        Some(match self {
            Self::Ordered(difference_op) => (
                Kind::PackedDifferenceReg { op: difference_op },
                keys.packed_difference_reg?,
            ),
            Self::SignedHalfwords => (Kind::PackedAbsDiffI16x8Reg, keys.packed_abs_diff_i16x8_reg?),
            Self::WrappedHalfwords => (Kind::PackedSubI16x8Reg, keys.packed_sub_i16x8_reg?),
            Self::WrappedWords => (Kind::PackedSubI32x4Reg, keys.packed_sub_i32x4_reg?),
        })
    }

    pub(in crate::auto_vectorize) fn absolute(
        self,
        constraints: &SelectedConstraintKeys,
    ) -> Option<(Kind, RegisterConstraintKey)> {
        match self {
            Self::WrappedHalfwords => {
                Some((Kind::PackedAbsI16x8Reg, constraints.packed_abs_i16x8_reg?))
            }
            Self::WrappedWords => {
                Some((Kind::PackedAbsI32x4Reg, constraints.packed_abs_i32x4_reg?))
            }
            Self::Ordered(_) | Self::SignedHalfwords => None,
        }
    }
}

fn load_width(kind: Kind) -> Option<Extension> {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for indexed load widths.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (bytes, signed) = match kind {
        Kind::Load8Indexed => (1, false),
        Kind::Load16Indexed => (2, false),
        Kind::Load32Indexed => (4, false),
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size,
            scale,
            signed,
        } if byte_size == scale && matches!(byte_size, 1 | 2 | 4) => (byte_size, signed),
        _ => return None,
    };
    Some(Extension {
        bits: bytes * 8,
        signed,
    })
}

// If-conversion can expose both proved arms of an ordered subtraction.
// Inlining moves their obligation IDs to the callee's namespace. Require
// the fact carried by this exact instruction and no unrelated obligation.
// The original loop still owns the work and proof sites.
fn admitted_subtraction(instruction: &SelectedInstruction) -> bool {
    let provenance = &instruction.provenance;
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for subtraction forms.
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        Kind::WrappingSubtractI64 => !provenance.has_any_obligations(),
        Kind::ExactSubtractI64 { obligation, .. } => {
            match (
                provenance.obligations_slice(),
                provenance.inlined_obligations(),
            ) {
                ([local], []) => *local == obligation,
                ([], [(machine, source)]) => {
                    *source == obligation && provenance.inlined_machine() == Some(*machine)
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn plain_edge(edge: &SelectedSuccessor) -> bool {
    work_claims_own_edge(edge)
        && edge.structural_bindings.is_empty()
        && edge.structural_case.is_none()
}

struct Body<'a> {
    function: &'a SelectedFunction,
    places: &'a MemoryPlaceIndex,
    preheader: Option<&'a SelectedBlock>, // Unique non-loop predecessor, used to resolve hoisted zero constants.
    zero: Option<VirtualRegisterId>, // Single hoisted zero register, if any; must remain invariant across the loop.
    index: VirtualRegisterId,        // Loop induction variable from the header branch.
    values: VregTable<Value>, // Symbolic expression for each register defined inside the loop body.
    reads: Vec<VecDagNode>,   // At most two unit-stride input loads (`side` 0 and 1).
    lane: Extension,          // Common element width/signedness established by the first load.
    comparison: Option<(Value, Value)>, // Flags from the immediately preceding compare; consumed on every instruction.
    store: Option<(LoopOutput, Difference)>, // Single destination store, if this is a map rather than a reduction.
}

impl Body<'_> {
    fn value(&self, register: VirtualRegisterId) -> Value {
        self.values.get(&register).copied().unwrap_or_else(|| {
            if register == self.index {
                Value::Index
            } else {
                Value::Invariant(register)
            }
        })
    }

    // Code motion may hoist the zero in "0 - difference". Only use an
    // entry constant for the sign test or negation. In particular, a
    // reduction initialized to zero still carries a varying scalar seed.
    fn sign_operand(&mut self, register: VirtualRegisterId) -> Value {
        let value = self.value(register);
        if let Value::Invariant(source) = value
            && let Some(preheader) = self.preheader
            && self.zero.is_none_or(|zero| zero == source)
            && saturating::constant(preheader, source) == Some(0)
        {
            self.zero = Some(source);
            return Value::Zero;
        }
        value
    }

    fn address(&self, instruction: &SelectedInstruction) -> Option<(BasePointerSource, PlaceId)> {
        let [base, index, _] = instruction.operands.as_slice() else {
            return None;
        };
        let Value::Invariant(ptr_vreg) = self.value(base.virtual_register) else {
            return None;
        };
        if self.value(index.virtual_register) != Value::Index {
            return None;
        }
        let base = BasePointerSource::Direct { ptr_vreg };
        let place = resolve_memory_place(self.function, self.places, instruction.id, base)?;
        Some((base, place))
    }

    fn record(&mut self, instruction: &SelectedInstruction) -> Option<()> {
        if !instruction.provenance.work_settles_only_claimed_sites() {
            return None;
        }
        let kind = instruction.kind;
        let operands = instruction.operands.as_slice();
        // Only the flags of the immediately preceding comparison may feed a select.
        let comparison = self.comparison.take();
        let result = match (kind, operands) {
            (Kind::CompareI64, [left, right]) => {
                self.comparison = Some((
                    self.sign_operand(left.virtual_register),
                    self.sign_operand(right.virtual_register),
                ));
                return Some(());
            }
            (
                Kind::CompareI64Zero
                | Kind::CompareI64Immediate {
                    immediate:
                        selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                        | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                },
                [input],
            ) => {
                self.comparison = Some((self.value(input.virtual_register), Value::Zero));
                return Some(());
            }
            (
                Kind::StoreIndexed {
                    byte_offset: 0,
                    byte_size,
                    scale,
                },
                [_, _, input],
            ) if byte_size == scale && byte_size * 8 == self.lane.bits => {
                let Value::Magnitude(form, _) = self.value(input.virtual_register) else {
                    return None;
                };
                let (base, place) = self.address(instruction)?;
                if self
                    .store
                    .replace((
                        LoopOutput::Store {
                            base,
                            place,
                            instruction: instruction.id,
                        },
                        form,
                    ))
                    .is_some()
                {
                    return None;
                }
                return Some(());
            }
            (kind, _) if load_width(kind) == Some(self.lane) => {
                if self.reads.len() >= 2 {
                    return None;
                }
                let (base, place) = self.address(instruction)?;
                let side = self.reads.len();
                self.reads.push(VecDagNode::Load {
                    lane_bytes: self.lane.bits / 8,
                    base,
                    place,
                    instruction: instruction.id,
                    tap_elements: 0,
                    offset_exact: true,
                });
                Value::Input(side, self.lane)
            }
            (Kind::CopyI64, [input, _]) => self.value(input.virtual_register),
            (
                Kind::MaterializeI64 {
                    value:
                        selected_instructions::SelectedInt64Immediate::SIGNED_ZERO
                        | selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO,
                },
                [_],
            ) => Value::Zero,
            (
                Kind::MaterializeI64 {
                    value:
                        selected_instructions::SelectedInt64Immediate::SIGNED_ONE
                        | selected_instructions::SelectedInt64Immediate::UNSIGNED_ONE,
                },
                [_],
            ) => Value::One,
            (
                Kind::WrappingAddI64Immediate { offset: 1 }
                | Kind::ExactAddI64Immediate {
                    immediate:
                        selected_instructions::SelectedInt64Immediate::SIGNED_ONE
                        | selected_instructions::SelectedInt64Immediate::UNSIGNED_ONE,
                    ..
                },
                [input, _],
            ) if self.value(input.virtual_register) == Value::Index => Value::Next,
            (Kind::WrappingAddI64 | Kind::ExactAddI64 { .. }, [left, right, _]) => {
                let value = self
                    .value(left.virtual_register)
                    .add(self.value(right.virtual_register))?;
                if matches!(value, Value::Sum(..))
                    && (kind != Kind::WrappingAddI64
                        || instruction.provenance.has_any_obligations())
                {
                    return None;
                }
                value
            }
            (Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. }, [left, right, _])
                if admitted_subtraction(instruction) =>
            {
                self.sign_operand(left.virtual_register)
                    .subtract(self.value(right.virtual_register))?
            }
            (Kind::SelectI64 { condition }, [left, right, _]) => expression::select(
                condition,
                comparison?,
                self.value(left.virtual_register),
                self.value(right.virtual_register),
                self.lane,
            )?,
            (kind, [input, _]) => self
                .value(input.virtual_register)
                .extend(Extension::from_instruction(kind)?, self.lane.bits)?,
            _ => return None,
        };
        let destination = operands.last()?.virtual_register;
        if self.values.contains_key(&destination) || !instruction.vreg_defs().eq([destination]) {
            return None;
        }
        self.values.insert(destination, result);
        Some(())
    }
}

pub(in crate::auto_vectorize) fn recognize(
    function: &SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    header: &SelectedBlock,
    blocks: &[SelectedBlockId],
    places: &MemoryPlaceIndex,
    constraints: &SelectedConstraintKeys,
    x86: bool,
) -> Option<VectorizableLoop> {
    let (index, limit, entry) = match_header_branch(header, 0)?;
    if !plain_edge(entry) || !entry.bindings.is_empty() {
        return None;
    }
    let instructions = blocks
        .iter()
        .filter_map(|&id| function.block(id))
        .flat_map(|block| &block.instructions);
    let mut lane = None;
    let mut has_select = false;
    for instruction in instructions.clone() {
        if lane.is_none() {
            lane = load_width(instruction.kind);
        }
        if matches!(instruction.kind, Kind::SelectI64 { .. }) {
            has_select = true;
        }
        if lane.is_some() && has_select {
            break;
        }
    }
    let lane = lane?;
    if !has_select {
        return None;
    }
    let bytes = lane.bits / 8;
    let extent = u64::from(bytes);
    if matches!(limit, LoopLimit::Constant(end) if !(16 / extent..=u64::MAX / extent).contains(&end))
    {
        return None;
    }
    let mut preheader = None;
    let mut preheader_edge = None;
    for block in &function.blocks {
        if blocks.contains(&block.id) {
            continue;
        }
        for edge in terminator_successors(&block.terminator) {
            if edge.block == header.id {
                if block.id == header.id
                    || preheader.replace(block).is_some()
                    || !edge.structural_bindings.is_empty()
                    || edge.structural_case.is_some()
                    || terminator_instruction(&block.terminator)
                        .vreg_defs()
                        .next()
                        .is_some()
                {
                    return None;
                }
                preheader_edge = Some(edge);
            }
        }
    }
    if function.entry_block == header.id {
        preheader = None;
    }
    let mut body = Body {
        preheader,
        zero: None,
        function,
        places,
        index,
        values: VregTable::new(vreg_table_len(function)),
        reads: Vec::new(),
        lane,
        comparison: None,
        store: None,
    };
    for &id in blocks {
        let block = function.block(id)?;
        for instruction in &block.instructions {
            body.record(instruction)?;
        }
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &block.terminator
        else {
            return None;
        };
        if !plain_edge(successor) || !instruction.provenance.work_settles_only_claimed_sites() {
            return None;
        }
        // Edge arguments are read in parallel. Do not resolve a later
        // argument through a parameter already replaced by this edge.
        let mut transfers = [None; 2];
        let mut slots = transfers.iter_mut();
        for binding in &successor.bindings {
            let SelectedValueTransport::Registers {
                argument,
                parameter,
            } = binding.transport
            else {
                continue;
            };
            if argument == parameter {
                continue;
            }
            if successor.block != header.id || body.values.contains_key(&parameter) {
                return None;
            }
            let value = body.value(argument);
            match value {
                Value::Next if parameter == index => {}
                Value::Sum(seed, ..) if parameter == seed && seed != index => {}
                Value::Invariant(_)
                | Value::Index
                | Value::Next
                | Value::Zero
                | Value::One
                | Value::Input(..)
                | Value::Delta(..)
                | Value::Negated(..)
                | Value::Magnitude(..)
                | Value::Sum(..) => return None,
            }
            *slots.next()? = Some((parameter, value));
        }
        for (parameter, value) in transfers.into_iter().flatten() {
            if body.values.contains_key(&parameter) {
                return None;
            }
            body.values.insert(parameter, value);
        }
    }
    if body.value(index) != Value::Next || body.reads.len() != 2 {
        return None;
    }
    let mut result = body.store;
    let mut carried = None;
    let mut signed_term = false;
    let mut updated = VregSet::new(vreg_table_len(function));
    // A use before a definition is loop-carried. Only the induction and
    // one normalized reduction may feed themselves across iterations.
    for instruction in instructions.clone() {
        for used in instruction.vreg_uses() {
            if used != index && body.values.contains_key(&used) && !updated.contains(&used) {
                let Value::Sum(seed, form, term, Some(normalize)) = body.value(used) else {
                    return None;
                };
                if seed != used || result.is_some() || limit == LoopLimit::Register(used) {
                    return None;
                }
                signed_term = term.signed && term.bits == lane.bits;
                let sum = accumulate::plan(used, bytes, signed_term, normalize, constraints, x86)?;
                result = Some((LoopOutput::Reduce(sum), form));
                carried = Some(used);
            }
        }
        for defined in instruction.vreg_defs() {
            updated.insert(defined);
        }
    }
    let (output, form) = result?;
    if let Some(edge) = preheader_edge
        && edge.bindings.iter().any(|binding| match binding.transport {
            SelectedValueTransport::Unused => false,
            SelectedValueTransport::Registers { parameter, .. } => {
                parameter != index && Some(parameter) != carried
            }
        })
    {
        return None;
    }
    let escapes = |id| id != index && Some(id) != carried && body.values.contains_key(&id);
    if let LoopLimit::Register(bound) = limit
        && body.values.contains_key(&bound)
    {
        return None;
    }
    for block in &function.blocks {
        if blocks.contains(&block.id) {
            continue;
        }
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            if instruction.vreg_uses().any(escapes) {
                return None;
            }
        }
        for edge in terminator_successors(&block.terminator) {
            let mut escaped = false;
            successor_registers(edge, |_, id| escaped |= escapes(id));
            if escaped {
                return None;
            }
        }
    }
    let skipped = |register| {
        header
            .instructions
            .iter()
            .any(|instruction| instruction.vreg_defs().any(|id| id == register))
    };
    if carried.is_some_and(skipped)
        || body
            .zero
            .is_some_and(|zero| skipped(zero) || body.values.contains_key(&zero))
    {
        return None;
    }
    let mut source_places = [None; 2];
    for (slot, read) in source_places.iter_mut().zip(&body.reads) {
        let VecDagNode::Load { base, place, .. } = *read else {
            return None;
        };
        let address = base.root_vreg();
        if body.values.contains_key(&address) || skipped(address) {
            return None;
        }
        if let LoopOutput::Store {
            base: destination, ..
        } = output
            && destination == base
        {
            return None;
        }
        *slot = Some(place);
    }
    let sources = [source_places[0]?, source_places[1]?];
    if let LoopOutput::Store { base, place, .. } = output
        && (skipped(base.root_vreg())
            || body.values.contains_key(&base.root_vreg())
            || !proves_stage03_disjointness(structural, place, &sources))
    {
        return None;
    }
    let operation = Operation::new(form, bytes)?;
    if !x86 {
        operation.binary(constraints)?;
        if form == Difference::Wrapped {
            operation.absolute(constraints)?;
        }
    }
    let owner_op = header
        .instructions
        .iter()
        .chain(instructions)
        .find_map(|instruction| instruction.provenance.operations_slice().first().copied())?;
    body.reads.push(VecDagNode::Binary {
        op: VectorBinaryOp::Difference {
            operation,
            signed_term,
        },
        lhs: 0,
        rhs: 1,
    });
    Some(VectorizableLoop {
        header_block: header.id,
        reloads: 0,
        latch: *blocks.last()?,
        header_src_block: header.source_block(),
        owner_op,
        iv: index,
        limit,
        domain: ElementDomain::Int { elem_size: bytes },
        output,
        dag: body.reads,
        root: 2,
        narrow: None,
        widening: false,
    })
}

#[cfg(test)]
mod operation_tests {
    use super::*;

    #[test]
    fn operation_new_maps_all_supported_ordered_and_wrapped_forms() {
        assert_eq!(
            Operation::new(Difference::Ordered { signed: false }, 1),
            Some(Operation::Ordered(PackedDifferenceOp::AbsDiffU8x16))
        );
        assert_eq!(
            Operation::new(Difference::Ordered { signed: false }, 2),
            Some(Operation::Ordered(PackedDifferenceOp::AbsDiffU16x8))
        );
        assert_eq!(
            Operation::new(Difference::Ordered { signed: true }, 2),
            Some(Operation::SignedHalfwords)
        );
        assert_eq!(
            Operation::new(Difference::Ordered { signed: false }, 4),
            Some(Operation::Ordered(PackedDifferenceOp::AbsDiffU32x4))
        );
        assert_eq!(
            Operation::new(Difference::Ordered { signed: true }, 4),
            Some(Operation::Ordered(PackedDifferenceOp::AbsDiffI32x4))
        );
        assert_eq!(
            Operation::new(Difference::Wrapped, 2),
            Some(Operation::WrappedHalfwords)
        );
        assert_eq!(
            Operation::new(Difference::Wrapped, 4),
            Some(Operation::WrappedWords)
        );
        assert_eq!(
            Operation::new(Difference::Ordered { signed: true }, 1),
            None
        );
        assert_eq!(Operation::new(Difference::Wrapped, 1), None);
    }

    #[test]
    fn plain_edge_admits_own_edge_work_and_refuses_unclaimed_work() {
        let edge_id = semantic_vocabulary::EdgeId::new(7).unwrap();
        let other_edge = semantic_vocabulary::EdgeId::new(8).unwrap();
        let make_edge = |psi_edge, work| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge,
            block: SelectedBlockId(1),
            source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work,
        };
        assert!(plain_edge(&make_edge(Some(edge_id), Vec::new())));
        assert!(plain_edge(&make_edge(
            Some(edge_id),
            vec![operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Edge(edge_id),
                units: 1,
            }]
        )));
        assert!(!plain_edge(&make_edge(
            Some(edge_id),
            vec![operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Edge(other_edge),
                units: 1,
            }]
        )));
        assert!(!plain_edge(&make_edge(
            None,
            vec![operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Edge(edge_id),
                units: 1,
            }]
        )));
    }
}
