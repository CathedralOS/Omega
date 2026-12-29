// Lazily populated CFG predecessor/block lookup (`LoopCfgIndex`), pointer-origin
// and memory-access index (`MemoryPlaceIndex`), and target vector memory
// descriptor (`VectorMemory`).

use super::*;

pub(in crate::auto_vectorize) fn row(
    catalog: &PreparedRegisterConstraintCatalog,
    key: RegisterConstraintKey,
) -> Result<&register_model::RegisterInstructionConstraint, VectorizationError> {
    catalog
        .constraint(key)
        .ok_or(VectorizationError::MissingConstraint(key))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::auto_vectorize) enum BlockPredecessor {
    None,
    Single(SelectedBlockId),
    Multiple,
}

pub(in crate::auto_vectorize) struct LoopCfgIndex {
    pub(in crate::auto_vectorize) predecessors: Vec<BlockPredecessor>, // Indexed by `SelectedBlockId.0`; distinguishes single-pred linear chains from merges.
    pub(in crate::auto_vectorize) block_index_by_id: Vec<usize>, // Maps `SelectedBlockId.0` to its position in `function.blocks` (`usize::MAX` if absent).
}

impl LoopCfgIndex {
    pub(in crate::auto_vectorize) fn build(function: &SelectedFunction) -> Self {
        let table_len = function
            .blocks
            .iter()
            .map(|block| block.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut predecessors = vec![BlockPredecessor::None; table_len];
        let mut block_index_by_id = vec![usize::MAX; table_len];
        for (block_index, block) in function.blocks.iter().enumerate() {
            block_index_by_id[block.id.0 as usize] = block_index;
            for successor in terminator_successors(&block.terminator) {
                if let Some(slot) = predecessors.get_mut(successor.block.0 as usize) {
                    *slot = match *slot {
                        BlockPredecessor::None => BlockPredecessor::Single(block.id),
                        BlockPredecessor::Single(existing) if existing == block.id => {
                            BlockPredecessor::Single(existing)
                        }
                        BlockPredecessor::Single(_) | BlockPredecessor::Multiple => {
                            BlockPredecessor::Multiple
                        }
                    };
                }
            }
        }
        Self {
            predecessors,
            block_index_by_id,
        }
    }

    pub(in crate::auto_vectorize) fn block<'a>(
        &self,
        function: &'a SelectedFunction,
        id: SelectedBlockId,
    ) -> Option<&'a SelectedBlock> {
        let block_index = self
            .block_index_by_id
            .get(id.0 as usize)
            .copied()
            .unwrap_or(usize::MAX);
        function.blocks.get(block_index)
    }
}

/// Inlined memory rows can still refer to a callee's places. Only the
/// caller's structural parameters can prove disjointness here. Track each
/// scalar copy or field projection with a single definition, regardless
/// of how many helper calls separate the access from the parameter.
#[derive(Clone, Copy)]
pub(in crate::auto_vectorize) enum PointerOrigin {
    Undefined,
    Parameter(PlaceId),
    Projection(VirtualRegisterId, u32),
    Unknown,
}

impl PointerOrigin {
    pub(in crate::auto_vectorize) fn index(function: &SelectedFunction) -> Vec<Self> {
        use selected_instructions::{SelectedCasePayloadTransport, SelectedValueTransport};
        let mut origins = vec![Self::Undefined; vreg_table_len(function)];
        for register in &function.virtual_registers {
            if let VirtualRegisterOrigin::StructuralParameter { place, .. } = register.origin
                && register.definition_site.is_none()
            {
                origins[register.id.0 as usize] = Self::Parameter(place);
            }
        }
        for block in &function.blocks {
            for instruction in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                for defined in instruction.vreg_defs() {
                    let Some(slot) = origins.get_mut(defined.0 as usize) else {
                        continue;
                    };
                    *slot = match (*slot, instruction.kind, instruction.operands.as_slice()) {
                        (Self::Undefined, SelectedInstructionKind::CopyI64, [input, result])
                            if result.virtual_register == defined =>
                        {
                            Self::Projection(input.virtual_register, 0)
                        }
                        (
                            Self::Undefined,
                            SelectedInstructionKind::AddressOffset { byte_offset },
                            [input, result],
                        ) if result.virtual_register == defined => {
                            Self::Projection(input.virtual_register, byte_offset)
                        }
                        _ => Self::Unknown,
                    };
                }
            }
            for edge in terminator_successors(&block.terminator) {
                for binding in &edge.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport
                        && let Some(slot) = origins.get_mut(parameter.0 as usize)
                    {
                        *slot = Self::Unknown;
                    }
                }
                if let Some(case) = &edge.structural_case {
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers { parameter, .. }
                            | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                if let Some(slot) = origins.get_mut(parameter.0 as usize) {
                                    *slot = Self::Unknown;
                                }
                            }
                            SelectedCasePayloadTransport::Unused => {}
                        }
                    }
                }
            }
        }
        origins
    }
}

#[derive(Clone, Copy)]
enum CopyOrLoad0Def {
    Unseen,
    Unique(SelectedInstructionId, VirtualRegisterId),
    Ambiguous,
}

pub(in crate::auto_vectorize) struct MemoryPlaceIndex {
    pub(in crate::auto_vectorize) pointer_origins: std::cell::OnceCell<Vec<PointerOrigin>>, // Populated lazily only when parameter-projection proofs are needed.
    // Memory rows are appended during emission, so their dense indices
    // remain stable while the function's access table grows.
    pub(in crate::auto_vectorize) access_by_inst: Vec<u32>, // Maps `SelectedInstructionId.0` to index in `function.memory_accesses` (`u32::MAX` if none).
    copy_or_load0_def_by_vreg: std::cell::OnceCell<Vec<CopyOrLoad0Def>>, // Lazily indexes unique `CopyI64` / `Load64 { byte_offset: 0 }` def per vreg.
}

impl MemoryPlaceIndex {
    pub(in crate::auto_vectorize) fn build(function: &SelectedFunction) -> Self {
        let max_inst_id = function
            .memory_accesses
            .iter()
            .map(|access| access.instruction.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut access_by_inst = vec![u32::MAX; max_inst_id];
        for (index, access) in function.memory_accesses.iter().enumerate() {
            let slot = &mut access_by_inst[access.instruction.0 as usize];
            if *slot == u32::MAX {
                *slot = u32::try_from(index).unwrap_or(u32::MAX);
            }
        }
        Self {
            pointer_origins: std::cell::OnceCell::new(),
            access_by_inst,
            copy_or_load0_def_by_vreg: std::cell::OnceCell::new(),
        }
    }

    pub(in crate::auto_vectorize) fn copy_or_load0_def(
        &self,
        function: &SelectedFunction,
        register: VirtualRegisterId,
    ) -> Option<(SelectedInstructionId, VirtualRegisterId)> {
        let table = self.copy_or_load0_def_by_vreg.get_or_init(|| {
            use selected_instructions::{SelectedCasePayloadTransport, SelectedValueTransport};
            let vreg_len = vreg_table_len(function);
            let mut defs = vec![CopyOrLoad0Def::Unseen; vreg_len];
            for block in &function.blocks {
                for inst in block
                    .instructions
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&block.terminator)))
                {
                    let unique_copy_or_load0 = if let [source, destination] =
                        inst.operands.as_slice()
                        && matches!(
                            inst.kind,
                            SelectedInstructionKind::CopyI64
                                | SelectedInstructionKind::Load64 { byte_offset: 0 }
                        )
                        && source.access == register_model::RegisterOperandAccess::Use
                        && destination.access != register_model::RegisterOperandAccess::Use
                    {
                        Some((destination.virtual_register, source.virtual_register))
                    } else {
                        None
                    };
                    for defined in inst.vreg_defs() {
                        let Some(slot) = defs.get_mut(defined.0 as usize) else {
                            continue;
                        };
                        *slot = match (*slot, unique_copy_or_load0) {
                            (CopyOrLoad0Def::Unseen, Some((destination, source)))
                                if destination == defined =>
                            {
                                CopyOrLoad0Def::Unique(inst.id, source)
                            }
                            _ => CopyOrLoad0Def::Ambiguous,
                        };
                    }
                }
                for edge in terminator_successors(&block.terminator) {
                    for binding in &edge.bindings {
                        if let SelectedValueTransport::Registers { parameter, .. } =
                            binding.transport
                            && let Some(slot) = defs.get_mut(parameter.0 as usize)
                        {
                            *slot = CopyOrLoad0Def::Ambiguous;
                        }
                    }
                    if let Some(case) = &edge.structural_case {
                        for payload in &case.payloads {
                            match payload.transport {
                                SelectedCasePayloadTransport::Registers { parameter, .. }
                                | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                    if let Some(slot) = defs.get_mut(parameter.0 as usize) {
                                        *slot = CopyOrLoad0Def::Ambiguous;
                                    }
                                }
                                SelectedCasePayloadTransport::Unused => {}
                            }
                        }
                    }
                }
            }
            defs
        });
        match table.get(register.0 as usize).copied() {
            Some(CopyOrLoad0Def::Unique(inst_id, source)) => Some((inst_id, source)),
            Some(CopyOrLoad0Def::Unseen | CopyOrLoad0Def::Ambiguous) | None => None,
        }
    }

    pub(in crate::auto_vectorize) fn projected_parameter(
        &self,
        function: &SelectedFunction,
        mut register: VirtualRegisterId,
    ) -> Option<(PlaceId, u32)> {
        let origins = self
            .pointer_origins
            .get_or_init(|| PointerOrigin::index(function));
        let mut byte_offset = 0u32;
        // A chain longer than the register table contains a cycle.
        for _ in 0..origins.len() {
            match *origins.get(register.0 as usize)? {
                PointerOrigin::Parameter(place) => return Some((place, byte_offset)),
                PointerOrigin::Projection(input, displacement) => {
                    byte_offset = byte_offset.checked_add(displacement)?;
                    register = input;
                }
                PointerOrigin::Undefined | PointerOrigin::Unknown => return None,
            }
        }
        None
    }

    pub(in crate::auto_vectorize) fn mixed_width_parameter(
        &self,
        function: &SelectedFunction,
        entry: &SelectedBlock,
        structural: &target_vocabulary::LegalizedStructuralContract,
        base: BasePointerSource,
    ) -> Option<PlaceId> {
        let root = base.root_vreg();
        if let Some((place, 0)) = self.projected_parameter(function, root) {
            return Some(place);
        }
        // Descriptor cleanup can hoist the data pointer into the one
        // preheader. Keep using that pointer. Only a view's first word
        // identifies its data, never an arbitrary record's first field.
        let BasePointerSource::Direct { .. } = base else {
            return None;
        };
        if terminator_instruction(&entry.terminator)
            .vreg_defs()
            .any(|def| def == root)
        {
            return None;
        }
        let load = entry
            .instructions
            .iter()
            .rev()
            .find(|inst| inst.vreg_defs().any(|def| def == root))?;
        let (SelectedInstructionKind::Load64 { byte_offset: 0 }, [descriptor, _]) =
            (load.kind, load.operands.as_slice())
        else {
            return None;
        };
        self.view_data_parameter(function, structural, descriptor.virtual_register)
    }

    pub(in crate::auto_vectorize) fn view_data_parameter(
        &self,
        function: &SelectedFunction,
        structural: &target_vocabulary::LegalizedStructuralContract,
        descriptor: VirtualRegisterId,
    ) -> Option<PlaceId> {
        let (place, 0) = self.projected_parameter(function, descriptor)? else {
            return None;
        };
        Self::view_parameter_place(structural, place)
    }

    pub(in crate::auto_vectorize) fn view_parameter_place(
        structural: &target_vocabulary::LegalizedStructuralContract,
        place: PlaceId,
    ) -> Option<PlaceId> {
        let parameter = structural
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == place)?;
        let declaration = structural.structural_type(parameter.semantic.structural_type)?;
        matches!(
            declaration.shape,
            terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                )
        )
        .then_some(place)
    }

    pub(in crate::auto_vectorize) fn access<'a>(
        &self,
        function: &'a SelectedFunction,
        instruction: SelectedInstructionId,
    ) -> Option<&'a SelectedMemoryAccess> {
        let index = *self.access_by_inst.get(instruction.0 as usize)?;
        if index == u32::MAX {
            return None;
        }
        function.memory_accesses.get(index as usize)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::auto_vectorize) enum VectorWidth {
    Bits128,
    Bits256,
    Bits512,
}

#[derive(Clone, Copy)]
pub(in crate::auto_vectorize) struct VectorMemory {
    pub(in crate::auto_vectorize) profile: &'static crate::simd_cost::SimdProfile,
    pub(in crate::auto_vectorize) load: RegisterConstraintKey,
    pub(in crate::auto_vectorize) store: RegisterConstraintKey,
    pub(in crate::auto_vectorize) indexed: bool,
    pub(in crate::auto_vectorize) x86: bool,
    pub(in crate::auto_vectorize) width: VectorWidth,
}

impl VectorMemory {
    pub(in crate::auto_vectorize) fn wide(self) -> bool {
        self.width != VectorWidth::Bits128
    }

    pub(in crate::auto_vectorize) fn sign_extension(
        self,
        count: u8,
        constraints: &SelectedConstraintKeys,
    ) -> [(SelectedInstructionKind, Option<RegisterConstraintKey>); 2] {
        let keys = constraints;
        if self.width == VectorWidth::Bits512 {
            use selected_instructions::instructions::IntegerUnary512 as Unary;
            [Unary::LeftDword(count), Unary::RightArithmeticDword(count)].map(|operation| {
                (
                    SelectedInstructionKind::PackedIntegerUnary512 { operation },
                    keys.packed_copy_512_reg,
                )
            })
        } else if self.wide() {
            [
                (
                    SelectedInstructionKind::PackedSllI32x8Reg { count },
                    keys.packed_copy_256_reg,
                ),
                (
                    SelectedInstructionKind::PackedSraI32x8Reg { count },
                    keys.packed_copy_256_reg,
                ),
            ]
        } else {
            [
                (
                    SelectedInstructionKind::PackedShiftLeftU32x4Reg { count },
                    keys.packed_shift_left_u32x4_reg,
                ),
                (
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count },
                    keys.packed_shift_right_i32x4_reg,
                ),
            ]
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auto_vectorize::tests::{TestLoopKind, build_loop_fixture};
    use target::NativeTarget;

    #[test]
    fn memory_place_index_builds_copy_or_load0_table_lazily_and_cfg_tracks_predecessors() {
        let (function, _, _, _) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Copy);
        let index = MemoryPlaceIndex::build(&function);
        assert!(index.pointer_origins.get().is_none());
        assert!(index.copy_or_load0_def_by_vreg.get().is_none());

        // Querying `access` never forces `copy_or_load0_def_by_vreg` or `pointer_origins`.
        let first_instruction = function.memory_accesses[0].instruction;
        assert!(index.access(&function, first_instruction).is_some());
        assert!(index.pointer_origins.get().is_none());
        assert!(index.copy_or_load0_def_by_vreg.get().is_none());

        // Querying `copy_or_load0_def` populates only the copy/load0 index on demand.
        let _ = index.copy_or_load0_def(&function, VirtualRegisterId(0));
        assert!(index.copy_or_load0_def_by_vreg.get().is_some());
        assert!(index.pointer_origins.get().is_none());

        // LoopCfgIndex resolves every block and records header as having multiple predecessors.
        let cfg = LoopCfgIndex::build(&function);
        assert!(cfg.block(&function, function.entry_block).is_some());
        assert_eq!(
            cfg.predecessors[function.entry_block.0 as usize],
            BlockPredecessor::Single(SelectedBlockId(1))
        );
    }

    #[test]
    fn copy_or_load0_def_rejects_multi_def_and_edge_parameter_registers() {
        let (mut function, _, _, _) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Copy);
        let template_vreg = function.virtual_registers[0].clone();
        let next_vreg = |func: &mut SelectedFunction| {
            let id = VirtualRegisterId(func.virtual_registers.len() as u32);
            let mut register = template_vreg.clone();
            register.id = id;
            func.virtual_registers.push(register);
            id
        };
        let unique_register = next_vreg(&mut function);
        let multi_register = next_vreg(&mut function);
        let parameter_register = next_vreg(&mut function);
        let copy_inst = |id: u32, src: VirtualRegisterId, dst: VirtualRegisterId| {
            selected_instructions::SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::CopyI64,
                constraint: RegisterConstraintKey::instruction(0),
                operands: (vec![
                    selected_instructions::SelectedOperand {
                        operand: 0,
                        virtual_register: src,
                        access: register_model::RegisterOperandAccess::Use,
                        class: template_vreg.class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    selected_instructions::SelectedOperand {
                        operand: 1,
                        virtual_register: dst,
                        access: register_model::RegisterOperandAccess::Def,
                        class: template_vreg.class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: selected_instructions::SelectedInstructionProvenance::default(),
            }
        };
        function.blocks[0]
            .instructions
            .push(copy_inst(900, VirtualRegisterId(0), unique_register));
        function.blocks[0]
            .instructions
            .push(copy_inst(901, VirtualRegisterId(0), multi_register));
        function.blocks[0]
            .instructions
            .push(copy_inst(902, VirtualRegisterId(1), multi_register));
        function.blocks[0].instructions.push(copy_inst(
            903,
            VirtualRegisterId(0),
            parameter_register,
        ));
        if let SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. } =
            &mut function.blocks[0].terminator
        {
            when_less
                .bindings
                .push(selected_instructions::SelectedValueBinding {
                    semantic: target_vocabulary::ValueBinding {
                        parameter: semantic_vocabulary::ValueId::new(90).unwrap(),
                        argument: semantic_vocabulary::ValueId::new(91).unwrap(),
                        scalar_type: template_vreg.scalar_type,
                    },
                    transport: selected_instructions::SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(1),
                        parameter: parameter_register,
                    },
                });
        }

        let index = MemoryPlaceIndex::build(&function);
        assert_eq!(
            index.copy_or_load0_def(&function, unique_register),
            Some((SelectedInstructionId(900), VirtualRegisterId(0)))
        );
        assert_eq!(index.copy_or_load0_def(&function, multi_register), None);
        assert_eq!(index.copy_or_load0_def(&function, parameter_register), None);
    }
}
