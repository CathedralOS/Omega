// Safe speculation of one scalar read from published immutable literal bytes.
//
// `if_convert` refuses every memory read in a diamond arm because executing the
// read on both paths can fault or observe state the branch protected. A read
// from a published byte literal is different: the literal is immutable, its
// length is recorded by publication, and the address arithmetic is fully
// visible. If the effective byte interval is proved inside the literal before
// the branch, the read cannot fault and has no effect, so hoisting it into the
// header and selecting the result is equivalent to the branch.
//
// This module is the single narrow legality decision for that case. The global
// `if_convert_pure` classification stays unchanged; `if_convert` consults
// `LiteralSpeculationSite::admits` at both of its rejection points (the
// recorded-memory-access check and the pure-kind check).
//
// A load is admitted only when all of the following hold:
//   1. It is an ordinary scalar read whose base resolves, through copies and
//      constant offsets, to a published `ByteLiteral` or `InlinedByteLiteral`
//      (the callee owner is part of the lookup, see `published_byte_literal`).
//   2. The base and index definitions are unique and dominate the header, so
//      the hoisted read sees the same values the arm would have seen. A
//      definition inside either arm, or an ambiguous definition, refuses.
//   3. The index range is proved at the header, from a masking/extension
//      definition or from the ranges proved for this exact function revision.
//   4. With checked arithmetic:
//        minimum_offset = displacement + minimum_index * scale          >= 0
//        maximum_end    = displacement + maximum_index * scale + width  <= literal_length
//   5. The literal's retained alignment, the constant offset and the scale all
//      keep the access naturally aligned.
//   6. The read carries no obligations, work settlement or edge provenance,
//      and its recorded memory accesses (if any) are plain `ReadPlace` reads.
//   7. At most one speculative load per converted diamond (a profitability cap,
//      not a soundness rule).
//
// Everything else (borrowed struct fields, mutable storage, arbitrary pointers,
// unknown ranges, missing publication) keeps the existing refusal.

use super::*;
use selected_instructions::SelectedMemoryAccessRole;
use std::cell::Cell;

/// Profitability cap: newly speculative scalar loads per converted diamond.
const MAX_SPECULATIVE_LOADS_PER_DIAMOND: u8 = 1;
/// Longest copy/offset chain followed when resolving a base or an index.
const MAX_DEFINITION_CHAIN: usize = 8;

pub(super) struct LiteralSpeculation<'a> {
    facts: &'a target_vocabulary::NativePublicationFacts,
    speculated: Cell<u8>,
}

impl<'a> LiteralSpeculation<'a> {
    pub(super) fn new(facts: &'a target_vocabulary::NativePublicationFacts) -> Self {
        Self {
            facts,
            speculated: Cell::new(0),
        }
    }

    /// Starts a fresh budget before one diamond's arms are checked.
    pub(super) fn begin_diamond(&self) {
        self.speculated.set(0);
    }
}

/// One diamond under consideration: the current function and its header block.
pub(super) struct LiteralSpeculationSite<'a, 'b> {
    pub(super) policy: &'a LiteralSpeculation<'b>,
    pub(super) function: &'a SelectedFunction,
    pub(super) header: usize,
    /// Instruction index in `header` before which arm instructions are spliced.
    pub(super) insertion_limit: usize,
    pub(super) header_range:
        &'a dyn Fn(VirtualRegisterId) -> Option<operation_evidence::value_ranges::ValueRange>,
}

struct LoadShape {
    base: VirtualRegisterId,
    index: Option<VirtualRegisterId>,
    displacement: i128,
    scale: i128,
    width: i128,
}

enum Definition<'f> {
    Instruction(usize, &'f SelectedInstruction),
    /// Defined at the start of this block (entry or block parameter).
    BlockStart(usize),
}

impl LiteralSpeculationSite<'_, '_> {
    /// Admits `inst` as a newly speculative literal load and spends budget.
    pub(super) fn admits(&self, instruction: &SelectedInstruction) -> bool {
        if self.policy.speculated.get() >= MAX_SPECULATIVE_LOADS_PER_DIAMOND {
            return false;
        }
        if !self.proves_safe_literal_read(instruction) {
            return false;
        }
        self.policy.speculated.set(self.policy.speculated.get() + 1);
        true
    }

    fn proves_safe_literal_read(&self, instruction: &SelectedInstruction) -> bool {
        let Some(shape) = load_shape(instruction) else {
            return false;
        };
        if instruction.provenance.has_any_obligations()
            || !instruction.provenance.work_slice().is_empty()
            || !instruction.provenance.edges_slice().is_empty()
            || !instruction.clobbers.is_empty()
            || !instruction.implicit_uses.is_empty()
            || !instruction.implicit_defs.is_empty()
        {
            return false;
        }
        let records_are_plain = self
            .function
            .memory_accesses
            .iter()
            .filter(|access| access.instruction == instruction.id)
            .all(|access| matches!(access.role, SelectedMemoryAccessRole::ReadPlace));
        if !records_are_plain {
            return false;
        }
        let Some((literal, base_offset)) = self.resolve_base(shape.base, 0) else {
            return false;
        };
        let (minimum_index, maximum_index) = match shape.index {
            Some(index) => match self.index_range(index, 0) {
                Some(range) => range,
                None => return false,
            },
            None => (0, 0),
        };
        let Some(literal_length) = i128::try_from(literal.bytes.len()).ok() else {
            return false;
        };
        let Some(interval) = effective_interval(
            base_offset,
            &shape,
            minimum_index,
            maximum_index,
            literal_length,
        ) else {
            return false;
        };
        let (start, _) = interval;
        // Natural alignment: the literal's retained alignment, the constant
        // offset and every scaled index step must preserve it.
        i128::from(literal.alignment) >= shape.width
            && start.rem_euclid(shape.width) == 0
            && (shape.index.is_none() || shape.scale.rem_euclid(shape.width) == 0)
            && base_offset.rem_euclid(shape.width) == 0
            && shape.displacement.rem_euclid(shape.width) == 0
    }

    fn resolve_base(
        &self,
        register: VirtualRegisterId,
        depth: usize,
    ) -> Option<(&'_ target_vocabulary::NativeByteLiteral, i128)> {
        if depth > MAX_DEFINITION_CHAIN {
            return None;
        }
        let Definition::Instruction(_, def) = self.dominating_definition(register)? else {
            return None;
        };
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only literal addresses, copies and constant offsets can derive a literal base.
        match def.kind {
            SelectedInstructionKind::ImageAddress { reference } if def.operands.len() == 1 => {
                let literal = super::cleanup_passes::published_byte_literal(
                    self.policy.facts,
                    self.function.machine,
                    self.function.payloads.image(reference)?,
                )?;
                Some((literal, 0))
            }
            SelectedInstructionKind::CopyI64 if def.operands.len() == 2 => {
                self.resolve_base(def.operands[0].virtual_register, depth + 1)
            }
            SelectedInstructionKind::AddressOffset { byte_offset } if def.operands.len() == 2 => {
                let (literal, offset) =
                    self.resolve_base(def.operands[0].virtual_register, depth + 1)?;
                Some((literal, offset.checked_add(i128::from(byte_offset))?))
            }
            SelectedInstructionKind::WrappingAddI64Immediate { offset }
                if def.operands.len() == 2 =>
            {
                let (literal, base) =
                    self.resolve_base(def.operands[0].virtual_register, depth + 1)?;
                Some((literal, base.checked_add(i128::from(offset))?))
            }
            _ => None,
        }
    }

    /// Inclusive unsigned index interval proved at the header.
    fn index_range(&self, register: VirtualRegisterId, depth: usize) -> Option<(i128, i128)> {
        if depth > MAX_DEFINITION_CHAIN {
            return None;
        }
        let definition = self.dominating_definition(register)?;
        let structural = match definition {
            Definition::BlockStart(_) => None,
            Definition::Instruction(_, def) => self.structural_range(def, depth),
        };
        let proved = self.ranges_at_header(register);
        let (minimum, maximum) = match (structural, proved) {
            (Some(left), Some(right)) => (left.0.max(right.0), left.1.min(right.1)),
            (Some(range), None) | (None, Some(range)) => range,
            (None, None) => return None,
        };
        (minimum <= maximum).then_some((minimum, maximum))
    }

    fn ranges_at_header(&self, register: VirtualRegisterId) -> Option<(i128, i128)> {
        let range = (self.header_range)(register)?;
        Some((range.min, range.max))
    }

    fn structural_range(&self, def: &SelectedInstruction, depth: usize) -> Option<(i128, i128)> {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only masking, zero-extension, constants and copies bound an index.
        match def.kind {
            SelectedInstructionKind::BitwiseAndI64Immediate { mask } if def.operands.len() == 2 => {
                Some((0, i128::from(mask)))
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width }
                if def.operands.len() == 2 && width < 64 =>
            {
                Some((0, (1i128 << width) - 1))
            }
            SelectedInstructionKind::ZeroExtendU8 if def.operands.len() == 2 => {
                Some((0, i128::from(u8::MAX)))
            }
            SelectedInstructionKind::ZeroExtendU16 if def.operands.len() == 2 => {
                Some((0, i128::from(u16::MAX)))
            }
            SelectedInstructionKind::ZeroExtendU32 if def.operands.len() == 2 => {
                Some((0, i128::from(u32::MAX)))
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift }
                if def.operands.len() == 2 && shift < 64 =>
            {
                Some((0, i128::from(u64::MAX >> shift)))
            }
            SelectedInstructionKind::MaterializeI64 { value } if def.operands.len() == 1 => {
                let bits = match value.into_integer_value() {
                    IntegerValue::Unsigned(value) => i128::try_from(value).ok()?,
                    IntegerValue::Signed(value) => value,
                };
                Some((bits, bits))
            }
            SelectedInstructionKind::CopyI64 if def.operands.len() == 2 => {
                self.index_range(def.operands[0].virtual_register, depth + 1)
            }
            _ => None,
        }
    }

    /// The register's unique definition, if it provably dominates the header.
    fn dominating_definition(&self, register: VirtualRegisterId) -> Option<Definition<'_>> {
        let function = self.function;
        let origin = function
            .virtual_registers
            .iter()
            .find(|candidate| candidate.id == register)?
            .origin;
        let mut found: Option<(usize, usize, &SelectedInstruction)> = None;
        for (block_index, block) in function.blocks.iter().enumerate() {
            for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                for operand in &instruction.operands {
                    if operand.virtual_register == register
                        && matches!(
                            operand.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        )
                    {
                        if found.is_some() {
                            return None;
                        }
                        found = Some((block_index, instruction_index, instruction));
                    }
                }
            }
            let terminator = selected_instructions::terminator_instruction(&block.terminator);
            if terminator.operands.iter().any(|operand| {
                operand.virtual_register == register
                    && matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    )
            }) {
                return None;
            }
        }
        let definition = match (origin, found) {
            (VirtualRegisterOrigin::EntryParameter { .. }, None) => {
                Definition::BlockStart(function.block_index(function.entry_block)?)
            }
            (VirtualRegisterOrigin::BlockParameter { block, .. }, None) => {
                Definition::BlockStart(function.block_index(block)?)
            }
            (VirtualRegisterOrigin::EntryParameter { .. }, Some(_))
            | (VirtualRegisterOrigin::BlockParameter { .. }, Some(_)) => return None,
            (_, Some((block_index, instruction_index, instruction))) => {
                if block_index == self.header && instruction_index >= self.insertion_limit {
                    return None;
                }
                Definition::Instruction(block_index, instruction)
            }
            (_, None) => return None,
        };
        let defining_block = match definition {
            Definition::Instruction(block_index, _) | Definition::BlockStart(block_index) => {
                block_index
            }
        };
        self.block_dominates_header(defining_block)
            .then_some(definition)
    }

    /// `candidate` dominates the header when removing it disconnects the header
    /// from the entry block.
    fn block_dominates_header(&self, candidate: usize) -> bool {
        if candidate == self.header {
            return true;
        }
        let function = self.function;
        let Some(entry) = function.block_index(function.entry_block) else {
            return false;
        };
        if entry == candidate {
            return true;
        }
        let mut visited = vec![false; function.blocks.len()];
        let mut pending = vec![entry];
        visited[entry] = true;
        while let Some(current) = pending.pop() {
            if current == self.header {
                return false;
            }
            for successor in terminator_successors(&function.blocks[current].terminator) {
                let Some(next) = function.block_index(successor.block) else {
                    // An unresolved edge target could bypass the candidate.
                    return false;
                };
                if next != candidate && !visited[next] {
                    visited[next] = true;
                    pending.push(next);
                }
            }
        }
        true
    }
}

fn load_shape(instruction: &SelectedInstruction) -> Option<LoadShape> {
    use RegisterOperandAccess::{Def, Use};
    let access = |index: usize| {
        instruction
            .operands
            .get(index)
            .map(|operand| operand.access)
    };
    let direct = |byte_offset: u32, width: i128| {
        (instruction.operands.len() == 2 && access(0) == Some(Use) && access(1) == Some(Def)).then(
            || LoadShape {
                base: instruction.operands[0].virtual_register,
                index: None,
                displacement: i128::from(byte_offset),
                scale: 0,
                width,
            },
        )
    };
    let indexed = |displacement: i128, scale: i128, width: i128| {
        (instruction.operands.len() == 3
            && access(0) == Some(Use)
            && access(1) == Some(Use)
            && access(2) == Some(Def))
        .then(|| LoadShape {
            base: instruction.operands[0].virtual_register,
            index: Some(instruction.operands[1].virtual_register),
            displacement,
            scale,
            width,
        })
    };
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only ordinary scalar integer loads can be literal reads.
    match instruction.kind {
        SelectedInstructionKind::Load8 { byte_offset } => direct(byte_offset, 1),
        SelectedInstructionKind::Load16 { byte_offset } => direct(byte_offset, 2),
        SelectedInstructionKind::Load32 { byte_offset } => direct(byte_offset, 4),
        SelectedInstructionKind::Load64 { byte_offset } => direct(byte_offset, 8),
        SelectedInstructionKind::Load8Indexed => indexed(0, 1, 1),
        SelectedInstructionKind::Load16Indexed => indexed(0, 2, 2),
        SelectedInstructionKind::Load32Indexed => indexed(0, 4, 4),
        SelectedInstructionKind::Load64Indexed => indexed(0, 8, 8),
        SelectedInstructionKind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            ..
        } if matches!(byte_size, 1 | 2 | 4 | 8) => indexed(
            i128::from(byte_offset),
            i128::from(scale),
            i128::from(byte_size),
        ),
        _ => None,
    }
}

/// The first byte and one-past-the-last byte reached by the read, proved inside
/// `0..literal_length`. Any overflow or out-of-range bound refuses.
fn effective_interval(
    base_offset: i128,
    shape: &LoadShape,
    minimum_index: i128,
    maximum_index: i128,
    literal_length: i128,
) -> Option<(i128, i128)> {
    if minimum_index < 0 || maximum_index < minimum_index {
        return None;
    }
    let fixed = base_offset.checked_add(shape.displacement)?;
    let minimum_offset = fixed.checked_add(minimum_index.checked_mul(shape.scale)?)?;
    let maximum_end = fixed
        .checked_add(maximum_index.checked_mul(shape.scale)?)?
        .checked_add(shape.width)?;
    (minimum_offset >= 0 && maximum_end <= literal_length).then_some((minimum_offset, maximum_end))
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::provenance::PsiProvenance;
    use operation_evidence::value_ranges::ValueRange;
    use operation_operands::values::ValueBinding;
    use register_model::{RegisterConstraintKey, RegisterInstructionConstraint};
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
        SelectedFunctionContracts, SelectedImageAddressReference, SelectedInstruction,
        SelectedInstructionId, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedOperand, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding, SelectedValueRanges,
        SelectedValueTransport, VirtualRegister,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ObligationId, OperationId, PlaceId,
        ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::{
        NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts, TerminalPsiProvenance,
    };

    fn shape(displacement: i128, scale: i128, width: i128) -> LoadShape {
        LoadShape {
            base: VirtualRegisterId(0),
            index: Some(VirtualRegisterId(1)),
            displacement,
            scale,
            width,
        }
    }

    #[test]
    fn interval_accepts_exact_fit_and_refuses_one_past() {
        assert!(effective_interval(0, &shape(0, 1, 1), 0, 255, 256).is_some());
        assert!(effective_interval(0, &shape(0, 1, 1), 0, 256, 256).is_none());
        assert!(effective_interval(0, &shape(0, 8, 8), 0, 259, 2080).is_some());
        assert!(effective_interval(0, &shape(0, 8, 8), 0, 260, 2080).is_none());
    }

    #[test]
    fn interval_refuses_negative_offsets_and_overflow() {
        assert!(effective_interval(-1, &shape(0, 1, 1), 0, 10, 256).is_none());
        assert!(effective_interval(0, &shape(-4, 1, 1), 0, 10, 256).is_none());
        assert!(effective_interval(0, &shape(0, 1, 1), -1, 10, 256).is_none());
        assert!(effective_interval(0, &shape(0, i128::MAX, 1), 0, 2, i128::MAX).is_none());
        assert!(effective_interval(i128::MAX, &shape(1, 1, 1), 0, 0, i128::MAX).is_none());
    }

    // ---- Function-level matrix ----------------------------------------

    const OPERATION: u64 = 1;
    const PLACE: u64 = 1;
    const CALLEE: u64 = 2;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Index {
        /// `index = param & mask`, defined in the header (before the branch).
        MaskedInHeader(u64),
        /// `index = param & mask`, defined only inside the selected arm.
        MaskedInArm(u64),
        /// The raw entry parameter, with no structural bound.
        Unbounded,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Width {
        Byte,
        Word64,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Role {
        None,
        ReadPlace,
        ReadBacking,
    }

    #[derive(Clone, Copy)]
    struct Spec {
        reference: Image,
        index: Index,
        width: Width,
        displacement: i32,
        arbitrary_pointer: bool,
        obligation: bool,
        role: Role,
        two_loads: bool,
    }

    type Image = SelectedImageAddressReference;

    fn direct() -> Image {
        Image::ByteLiteral {
            operation: OperationId::new(OPERATION).unwrap(),
            place: PlaceId::new(PLACE).unwrap(),
        }
    }

    fn inlined(owner: u64) -> Image {
        Image::InlinedByteLiteral {
            owner: MachineId::new(owner).unwrap(),
            operation: OperationId::new(OPERATION).unwrap(),
            place: PlaceId::new(PLACE).unwrap(),
        }
    }

    fn spec(index: Index) -> Spec {
        Spec {
            reference: direct(),
            index,
            width: Width::Byte,
            displacement: 0,
            arbitrary_pointer: false,
            obligation: false,
            role: Role::None,
            two_loads: false,
        }
    }

    fn publication(machine: u64, length: usize, alignment: u8) -> NativeFunctionPublication {
        NativeFunctionPublication {
            machine: MachineId::new(machine).unwrap(),
            operation_count: 1,
            sites: vec![(
                PsiProvenance::Operation(OperationId::new(OPERATION).unwrap()),
                0,
            )],
            byte_literals: vec![NativeByteLiteral {
                operation: OperationId::new(OPERATION).unwrap(),
                place: PlaceId::new(PLACE).unwrap(),
                alignment,
                bytes: Arc::from(vec![7u8; length]),
            }],
            call_targets: Vec::new(),
        }
    }

    /// The caller (machine 1) publishes `caller_length` bytes and the callee
    /// (machine 2) publishes `callee_length` under the same operation/place.
    fn facts(caller_length: usize, callee_length: usize, alignment: u8) -> NativePublicationFacts {
        NativePublicationFacts::seal(
            vec![
                publication(1, caller_length, alignment),
                publication(CALLEE, callee_length, alignment),
            ],
            Default::default(),
        )
        .unwrap()
    }

    fn op_from(
        row: &RegisterInstructionConstraint,
        index: usize,
        virtual_register: VirtualRegisterId,
    ) -> SelectedOperand {
        let constraint = &row.operands[index];
        SelectedOperand {
            operand: constraint.operand,
            virtual_register,
            access: constraint.access,
            class: constraint.class,
            fixed_view: constraint.fixed_view,
            tied_to: constraint.tied_to,
            early_clobber: constraint.early_clobber,
        }
    }

    // Virtual registers: 0/1 entry parameters, 2/6 load results, 3 join
    // parameter, 4 literal base, 5 masked index.
    fn build(
        env: &register_environment::ValidatedTargetRegisterEnvironment,
        spec: Spec,
    ) -> SelectedFunction {
        let keys = env.selected_keys();
        let class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class,
            scalar_type: u64_type,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let scratch = |id: u32, instruction: u32, operand: u16| {
            mk_vreg(
                id,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(instruction),
                    operand,
                },
            )
        };
        let mk_inst =
            |id: u32, kind: SelectedInstructionKind, key: RegisterConstraintKey, ops: &[u32]| {
                let row = env.constraint(key).unwrap();
                SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind,
                    constraint: key,
                    operands: (ops
                        .iter()
                        .enumerate()
                        .map(|(position, &vreg)| op_from(row, position, VirtualRegisterId(vreg)))
                        .collect::<Vec<_>>())
                    .into(),
                    implicit_uses: (row.implicit_uses.as_slice()).into(),
                    implicit_defs: (row.implicit_defs.as_slice()).into(),
                    clobbers: (row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }
            };
        let mk_binding = |argument: u32, parameter: u32| SelectedValueBinding {
            semantic: ValueBinding {
                argument: ValueId::new(u64::from(argument) + 1).unwrap(),
                parameter: ValueId::new(u64::from(parameter) + 1).unwrap(),
                scalar_type: u64_type,
            },
            transport: SelectedValueTransport::Registers {
                argument: VirtualRegisterId(argument),
                parameter: VirtualRegisterId(parameter),
            },
        };
        let succ = |block: u32, source: u64, edge: u64, bindings: Vec<SelectedValueBinding>| {
            SelectedSuccessor {
                block: SelectedBlockId(block),
                role: SelectedSuccessorRole::Semantic,
                source_target: BlockId::new(source).unwrap(),
                psi_edge: Some(EdgeId::new(edge).unwrap()),
                structural_case: None,
                bindings,
                structural_bindings: vec![],
                work: vec![],
            }
        };

        let index_register = match spec.index {
            Index::Unbounded => 0,
            Index::MaskedInHeader(_) | Index::MaskedInArm(_) => 5,
        };
        let base_register = if spec.arbitrary_pointer { 1 } else { 4 };
        let load = |id: u32, destination: u32| {
            let mut instruction = match spec.width {
                Width::Byte => match keys.load8_indexed {
                    Some(key) if spec.displacement == 0 => mk_inst(
                        id,
                        SelectedInstructionKind::Load8Indexed,
                        key,
                        &[base_register, index_register, destination],
                    ),
                    _ => mk_inst(
                        id,
                        SelectedInstructionKind::LoadIndexed {
                            byte_offset: spec.displacement,
                            byte_size: 1,
                            scale: 1,
                            signed: false,
                        },
                        keys.load_indexed.unwrap(),
                        &[base_register, index_register, destination],
                    ),
                },
                Width::Word64 => mk_inst(
                    id,
                    SelectedInstructionKind::LoadIndexed {
                        byte_offset: spec.displacement,
                        byte_size: 8,
                        scale: 8,
                        signed: false,
                    },
                    keys.load_indexed.unwrap(),
                    &[base_register, index_register, destination],
                ),
            };
            if spec.obligation {
                instruction.provenance =
                    SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                        obligations: vec![ObligationId::new(1).unwrap()],
                        ..Default::default()
                    });
            }
            instruction
        };
        let mask_kind = |mask: u64| SelectedInstructionKind::BitwiseAndI64Immediate { mask };
        let mask_key = keys.extend_integer_word;

        let mut images = selected_instructions::SelectedPayloads::default();
        let mut header = vec![mk_inst(
            1,
            SelectedInstructionKind::ImageAddress {
                reference: images.push_image(spec.reference),
            },
            keys.byte_literal_image_address.unwrap(),
            &[4],
        )];
        let mut then_arm = Vec::new();
        match spec.index {
            Index::MaskedInHeader(mask) => {
                header.push(mk_inst(2, mask_kind(mask), mask_key, &[0, 5]));
            }
            Index::MaskedInArm(mask) => {
                then_arm.push(mk_inst(5, mask_kind(mask), mask_key, &[0, 5]));
            }
            Index::Unbounded => {}
        }
        header.push(mk_inst(
            3,
            SelectedInstructionKind::CompareI64,
            keys.compare_i64,
            &[0, 1],
        ));
        then_arm.push(load(10, 2));

        let branch = mk_inst(
            4,
            SelectedInstructionKind::ConditionalBranchNonZero,
            keys.conditional_branch,
            &[],
        );
        let jump = |id: u32, to: SelectedSuccessor| SelectedTerminator::Jump {
            instruction: mk_inst(id, SelectedInstructionKind::Jump, keys.jump, &[]),
            successor: to,
        };
        let mut blocks = Vec::new();
        let mut virtual_registers = vec![
            mk_vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            mk_vreg(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            scratch(2, 10, 2),
            mk_vreg(
                3,
                VirtualRegisterOrigin::BlockParameter {
                    source_value: ValueId::new(4).unwrap(),
                    block: SelectedBlockId(2),
                    parameter_index: 0,
                },
            ),
            scratch(4, 1, 0),
        ];
        if spec.index != Index::Unbounded {
            let defining = if matches!(spec.index, Index::MaskedInHeader(_)) {
                2
            } else {
                5
            };
            virtual_registers.push(scratch(5, defining, 1));
        }
        if spec.two_loads {
            virtual_registers.push(scratch(6, 12, 2));
        }
        let else_target = if spec.two_loads { 3 } else { 2 };
        let else_bindings = if spec.two_loads {
            vec![]
        } else {
            vec![mk_binding(1, 3)]
        };
        blocks.push(SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: header,
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: branch,
                when_nonzero: succ(1, 2, 1, vec![]),
                when_zero: succ(else_target, 3, 2, else_bindings),
            },
        });
        blocks.push(SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: then_arm,
            terminator: jump(11, succ(2, 3, 3, vec![mk_binding(2, 3)])),
        });
        blocks.push(SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    20,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    &[3],
                ),
                psi_return_edge: EdgeId::new(4).unwrap(),
            },
        });
        if spec.two_loads {
            blocks.push(SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: vec![load(12, 6)],
                terminator: jump(13, succ(2, 3, 5, vec![mk_binding(6, 3)])),
            });
        }
        let memory_accesses = match spec.role {
            Role::None => vec![],
            Role::ReadPlace | Role::ReadBacking => vec![SelectedMemoryAccess {
                instruction: SelectedInstructionId(10),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(9).unwrap()),
                place: PlaceId::new(PLACE).unwrap(),
                byte_offset: 0,
                byte_count: 1,
                role: if spec.role == Role::ReadPlace {
                    SelectedMemoryAccessRole::ReadPlace
                } else {
                    SelectedMemoryAccessRole::ReadBacking
                },
            }],
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: images,
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: std::sync::Arc::from([]),
                    edges: std::sync::Arc::from([]),
                },
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses,
                boundary_settlements: vec![],
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(blocks),
        }
    }

    fn branch_remains(function: &SelectedFunction) -> bool {
        function.blocks.iter().any(|block| {
            matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranch { .. }
            )
        })
    }

    fn has_select(function: &SelectedFunction) -> bool {
        function.blocks.iter().any(|block| {
            block
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. }))
        })
    }

    fn header_has_load(function: &SelectedFunction) -> bool {
        function.blocks[0]
            .instructions
            .iter()
            .any(|inst| load_shape(inst).is_some())
    }

    fn targets() -> [NativeTarget; 2] {
        [NativeTarget::linux_x64(), NativeTarget::macos_arm64()]
    }

    /// Runs if-conversion and checks either full conversion (the data branch
    /// disappears, a select appears, the load moves before the branch) or full
    /// refusal (the conditional access stays in its arm).
    fn check(
        label: &str,
        spec: Spec,
        facts: Option<&NativePublicationFacts>,
        ranges: Option<&SelectedValueRanges>,
        expect_convert: bool,
    ) {
        for target in targets() {
            let env = register_environment::baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
            let mut function = build(&env, spec);
            selected_instructions::verify_selected_function_invariants_with_scratch(
                &function,
                &mut selected_instructions::SelectedInvariantScratch::new(),
            )
            .unwrap_or_else(|error| panic!("{label}: fixture invalid before rewrite: {error:?}"));
            let changed = super::super::if_convert::if_convert_diamonds_in(
                &mut function,
                &env,
                &keys,
                class,
                super::super::if_convert::IfConvertOptions {
                    ranges,
                    publication: facts,
                    scratch: None,
                },
            );
            assert_eq!(changed, expect_convert, "{label} on {target:?}");
            if expect_convert {
                assert!(!branch_remains(&function), "{label}: branch must disappear");
                assert!(has_select(&function), "{label}: select must appear");
                assert!(header_has_load(&function), "{label}: load must be hoisted");
                selected_instructions::verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut selected_instructions::SelectedInvariantScratch::new(),
                )
                .unwrap_or_else(|error| panic!("{label}: invariants after rewrite: {error:?}"));
            } else {
                assert!(branch_remains(&function), "{label}: branch must remain");
                assert!(!has_select(&function), "{label}: no select expected");
                assert!(
                    !header_has_load(&function),
                    "{label}: load must stay guarded"
                );
            }
        }
    }

    fn ranges_for(register: u32, minimum: i128, maximum: i128) -> SelectedValueRanges {
        SelectedValueRanges {
            register_ranges: Arc::from(vec![(
                VirtualRegisterId(register),
                ValueRange::new(minimum, maximum).unwrap(),
            )]),
            block_offsets: Arc::from(Vec::new()),
            block_entries: Arc::from(Vec::new()),
        }
    }

    #[test]
    fn published_256_byte_table_masked_with_255_converts() {
        let facts = facts(256, 16, 1);
        check(
            "lut256",
            spec(Index::MaskedInHeader(255)),
            Some(&facts),
            None,
            true,
        );
    }

    #[test]
    fn published_260_element_u64_table_with_proved_bound_converts() {
        let facts = facts(260 * 8, 16, 8);
        let mut wide = spec(Index::Unbounded);
        wide.width = Width::Word64;
        let ranges = ranges_for(0, 0, 259);
        check("u64 lut", wide, Some(&facts), Some(&ranges), true);
        // One element past the table must still be refused.
        let past = ranges_for(0, 0, 260);
        check("u64 lut past end", wide, Some(&facts), Some(&past), false);
    }

    #[test]
    fn inlined_literal_resolves_the_callee_owner() {
        // The caller's literal with the same operation and place is only 16
        // bytes; only the callee's 256-byte literal makes the access safe.
        let facts = facts(16, 256, 1);
        let mut inlined_spec = spec(Index::MaskedInHeader(255));
        inlined_spec.reference = inlined(CALLEE);
        check("inlined owner", inlined_spec, Some(&facts), None, true);
        check(
            "caller literal too small",
            spec(Index::MaskedInHeader(255)),
            Some(&facts),
            None,
            false,
        );
        let mut unknown_owner = spec(Index::MaskedInHeader(255));
        unknown_owner.reference = inlined(3);
        check(
            "unpublished owner",
            unknown_owner,
            Some(&facts),
            None,
            false,
        );
    }

    #[test]
    fn index_256_into_256_byte_table_is_refused() {
        let facts = facts(256, 256, 1);
        check(
            "mask 256",
            spec(Index::MaskedInHeader(256)),
            Some(&facts),
            None,
            false,
        );
    }

    #[test]
    fn bound_established_only_inside_the_arm_is_refused() {
        let facts = facts(256, 256, 1);
        check(
            "arm-local mask",
            spec(Index::MaskedInArm(255)),
            Some(&facts),
            None,
            false,
        );
    }

    #[test]
    fn unknown_stale_or_ambiguous_ranges_are_refused() {
        let facts = facts(256, 256, 1);
        check(
            "unbounded",
            spec(Index::Unbounded),
            Some(&facts),
            None,
            false,
        );
        // Ranges for an unrelated register prove nothing about the index.
        let unrelated = ranges_for(1, 0, 3);
        check(
            "unrelated range",
            spec(Index::Unbounded),
            Some(&facts),
            Some(&unrelated),
            false,
        );
        // A proved range that is too wide for the table.
        let wide = ranges_for(0, 0, 4096);
        check(
            "wide range",
            spec(Index::Unbounded),
            Some(&facts),
            Some(&wide),
            false,
        );
    }

    #[test]
    fn missing_publication_or_wrong_place_is_refused() {
        let masked = spec(Index::MaskedInHeader(255));
        check("no facts", masked, None, None, false);
        let empty = NativePublicationFacts::seal(
            vec![NativeFunctionPublication {
                machine: MachineId::new(1).unwrap(),
                operation_count: 1,
                sites: vec![],
                byte_literals: vec![],
                call_targets: Vec::new(),
            }],
            Default::default(),
        )
        .unwrap();
        check("no literal", masked, Some(&empty), None, false);
        let facts = facts(256, 256, 1);
        let mut wrong_place = masked;
        wrong_place.reference = Image::ByteLiteral {
            operation: OperationId::new(OPERATION).unwrap(),
            place: PlaceId::new(2).unwrap(),
        };
        check("wrong place", wrong_place, Some(&facts), None, false);
    }

    #[test]
    fn negative_effective_offset_is_refused() {
        let facts = facts(256, 256, 1);
        let mut negative = spec(Index::MaskedInHeader(255));
        negative.displacement = -1;
        check("negative displacement", negative, Some(&facts), None, false);
        let mut past = spec(Index::MaskedInHeader(255));
        past.displacement = 1;
        check("displacement past end", past, Some(&facts), None, false);
    }

    #[test]
    fn insufficient_alignment_is_refused() {
        let facts = facts(260 * 8, 16, 1);
        let mut wide = spec(Index::Unbounded);
        wide.width = Width::Word64;
        let ranges = ranges_for(0, 0, 259);
        check(
            "u64 with byte alignment",
            wide,
            Some(&facts),
            Some(&ranges),
            false,
        );
    }

    #[test]
    fn arbitrary_pointers_and_borrowed_fields_are_refused() {
        let facts = facts(256, 256, 1);
        let mut pointer = spec(Index::MaskedInHeader(255));
        pointer.arbitrary_pointer = true;
        check(
            "entry-parameter pointer",
            pointer,
            Some(&facts),
            None,
            false,
        );
    }

    #[test]
    fn obligations_and_unsupported_memory_roles_are_refused() {
        let facts = facts(256, 256, 1);
        let mut obligated = spec(Index::MaskedInHeader(255));
        obligated.obligation = true;
        check("obligation", obligated, Some(&facts), None, false);
        let mut backing = spec(Index::MaskedInHeader(255));
        backing.role = Role::ReadBacking;
        check("backing role", backing, Some(&facts), None, false);
        // A plain recorded read of the place is still an ordinary read.
        let mut plain = spec(Index::MaskedInHeader(255));
        plain.role = Role::ReadPlace;
        check("plain place read", plain, Some(&facts), None, true);
    }

    #[test]
    fn two_speculative_loads_exceed_the_v1_cap() {
        let facts = facts(256, 256, 1);
        let mut two = spec(Index::MaskedInHeader(255));
        two.two_loads = true;
        check("two loads", two, Some(&facts), None, false);
    }
}
