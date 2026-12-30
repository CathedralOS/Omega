//! A reduction is a read-only map whose only result crosses the backedge.
//! Trace the new scalar sum back through edge copies and word normalization
//! to the wrapping add. Its other operand must be independent of the sum.
//! Products and partial sums then live in Z/(2^32), so all groups can start
//! at zero and the scalar seed is needed only once, after the horizontal add.

// Provenance: end-to-end reduction tests live in `reduction/tests.rs` and
// `finish_tests` below.

use super::*;
use selected_instructions::{
    SelectedAddressBase, SelectedInstructionKind as Kind, SelectedStructuralBinding,
    SelectedStructuralTransport, SelectedValueTransport,
};

/// Borrowed block-parameter base-pointer prefix at a loop header.
///
/// Selection reloads borrowed block parameters from frame slots via
/// `[FrameAddress, Load64]` pairs before the header test. When Stage 01
/// `local_slot_forwarding` forwards a `Load64` across a materialized
/// `EdgeTransfer` bridge, it removes the `Load64` while keeping the now-dead
/// `FrameAddress` evidence row intact. Keep the entire prefix before both
/// paths, and fail closed if an unpaired `FrameAddress` is still used.
pub(in crate::auto_vectorize) struct ForwardedBases {
    slots: SmallMap<LocalStorageSlotId, Option<VirtualRegisterId>>,
    prefix_instructions: usize,
}

fn register_is_used_anywhere(function: &SelectedFunction, register: VirtualRegisterId) -> bool {
    for block in &function.blocks {
        if block
            .instructions
            .iter()
            .any(|instruction| instruction.vreg_uses().any(|used| used == register))
        {
            return true;
        }
        if terminator_instruction(&block.terminator)
            .vreg_uses()
            .any(|used| used == register)
        {
            return true;
        }
        for edge in terminator_successors(&block.terminator) {
            let mut edge_uses_register = false;
            selected_instructions::compaction::successor_registers(edge, |_, edge_register| {
                edge_uses_register |= edge_register == register;
            });
            if edge_uses_register {
                return true;
            }
        }
    }
    false
}

impl ForwardedBases {
    pub(in crate::auto_vectorize) fn parse(
        function: &SelectedFunction,
        header: &SelectedBlock,
    ) -> Option<Self> {
        let mut slots = SmallMap::new();
        let mut cursor = 0usize;
        while cursor < header.instructions.len() {
            let address = &header.instructions[cursor];
            let Kind::FrameAddress {
                slot: packed,
                byte_offset: 0,
            } = address.kind
            else {
                break;
            };
            let FrameStorageSlotId::Local(
                slot @ LocalStorageSlotId::StructuralBlockParameter { .. },
            ) = packed.expand()
            else {
                break;
            };
            if slots.get(&slot).is_some()
                || address.provenance.has_any_obligations()
                || !address.provenance.work_settles_only_claimed_sites()
                || address
                    .operands
                    .iter()
                    .any(|operand| operand.fixed_view.is_some())
            {
                return None;
            }
            let mut address_defs = address.vreg_defs();
            let address_register = address_defs.next()?;
            if address_defs.next().is_some() {
                return None;
            }
            let paired_load = header.instructions.get(cursor + 1).and_then(|load| {
                let [source, result] = load.operands.as_slice() else {
                    return None;
                };
                if load.kind == (Kind::Load64 { byte_offset: 0 })
                    && source.virtual_register == address_register
                    && !load.provenance.has_any_obligations()
                    && load.provenance.work_settles_only_claimed_sites()
                {
                    Some(result.virtual_register)
                } else {
                    None
                }
            });
            if let Some(loaded_register) = paired_load {
                slots.insert(slot, Some(loaded_register));
                cursor += 2;
            } else if !register_is_used_anywhere(function, address_register) {
                slots.insert(slot, None);
                cursor += 1;
            } else {
                return None;
            }
        }
        Some(Self {
            slots,
            prefix_instructions: cursor,
        })
    }

    pub(in crate::auto_vectorize) fn instruction_count(&self) -> usize {
        self.prefix_instructions
    }

    pub(in crate::auto_vectorize) fn forwards(
        &self,
        slot: LocalStorageSlotId,
        source: VirtualRegisterId,
    ) -> bool {
        self.slots.get(&slot) == Some(&Some(source))
    }

    pub(in crate::auto_vectorize) fn has_forwarded_slot(&self, slot: LocalStorageSlotId) -> bool {
        self.slots.get(&slot) == Some(&None)
    }

    pub(in crate::auto_vectorize) fn slot_for_register(
        &self,
        register: VirtualRegisterId,
    ) -> Option<LocalStorageSlotId> {
        let mut found = None;
        for &(slot, loaded) in self.slots.entries.as_slice() {
            if loaded == Some(register) && found.replace(slot).is_some() {
                return None;
            }
        }
        found
    }

    pub(in crate::auto_vectorize) fn preserves(&self, binding: &SelectedStructuralBinding) -> bool {
        match binding.transport {
            SelectedStructuralTransport::Unused => true,
            SelectedStructuralTransport::Address {
                base: SelectedAddressBase::Register(source),
                byte_offset: 0,
                destination,
                ..
            } => binding.source_indices.is_empty() && self.forwards(destination, source),
            SelectedStructuralTransport::ScalarReference { .. }
            | SelectedStructuralTransport::WholeValue { .. }
            | SelectedStructuralTransport::Address { .. } => false,
        }
    }

    pub(in crate::auto_vectorize) fn preserves_invariant(
        &self,
        binding: &SelectedStructuralBinding,
    ) -> bool {
        match binding.transport {
            SelectedStructuralTransport::Unused => {
                binding.source_indices.is_empty()
                    && binding.semantic.argument.place == binding.semantic.parameter
                    && binding.semantic.argument.path.is_empty()
            }
            SelectedStructuralTransport::Address {
                base: SelectedAddressBase::Register(source),
                byte_offset: 0,
                destination,
                ..
            } => binding.source_indices.is_empty() && self.forwards(destination, source),
            SelectedStructuralTransport::ScalarReference { .. }
            | SelectedStructuralTransport::WholeValue { .. }
            | SelectedStructuralTransport::Address { .. } => false,
        }
    }
}

#[derive(Clone, Copy)]
pub(in crate::auto_vectorize) struct Recurrence {
    pub(in crate::auto_vectorize) accumulator: VirtualRegisterId, // Header block parameter carrying the 32-bit modular sum.
    pub(in crate::auto_vectorize) update: SelectedInstructionId, // `WrappingAddI64` instruction combining `accumulator` and `term`.
    pub(in crate::auto_vectorize) term: VirtualRegisterId, // Loop-body operand added into `accumulator` each iteration.
    normalize: Kind, // `SignExtendI32` or `ZeroExtendU32` normalizing the sum after `update`.
}

impl Recurrence {
    pub(in crate::auto_vectorize) fn recognize(
        function: &SelectedFunction,
        blocks: &[SelectedBlockId],
        index: VirtualRegisterId,
        limit: LoopLimit,
    ) -> Option<Self> {
        let SelectedTerminator::Jump { successor, .. } =
            &function.block(*blocks.last()?)?.terminator
        else {
            return None;
        };
        // Fast exit for map loops that carry no scalar value besides the index.
        if !successor.bindings.iter().any(|binding| {
            matches!(
                binding.transport,
                SelectedValueTransport::Registers {
                    parameter,
                    argument,
                } if parameter != index && parameter != argument
            )
        }) {
            return None;
        }
        // A boundary can settle work between instructions. The packed path
        // would skip that event even if every scalar opcode were pure.
        if function.boundary_settlements.iter().any(|settlement| {
            settlement.block == successor.block || blocks.contains(&settlement.block)
        }) {
            return None;
        }
        let mut resolved_blocks = Vec::with_capacity(blocks.len());
        for &block_id in blocks {
            resolved_blocks.push(function.block(block_id)?);
        }
        let body = resolved_blocks.iter().flat_map(|block| &block.instructions);
        // Edge transfers snapshot the arguments before assigning parameters.
        // A bound or coefficient passed through those copies is invariant.
        // The caller rejects duplicate definitions and intermediate rebindings.
        let mut originals: Option<VregTable<VirtualRegisterId>> = None;
        for instruction in body.clone() {
            if let (Kind::CopyI64, [source, destination]) =
                (instruction.kind, instruction.operands.as_slice())
            {
                let table =
                    originals.get_or_insert_with(|| VregTable::new(vreg_table_len(function)));
                let original = table
                    .get(&source.virtual_register)
                    .copied()
                    .unwrap_or(source.virtual_register);
                table.insert(destination.virtual_register, original);
            }
        }
        let mut carried = successor
            .bindings
            .iter()
            .filter_map(|binding| match binding.transport {
                SelectedValueTransport::Registers {
                    parameter,
                    argument,
                } if parameter != index
                    && parameter != argument
                    && originals.as_ref().and_then(|table| table.get(&argument))
                        != Some(&parameter) =>
                {
                    Some((parameter, argument))
                }
                SelectedValueTransport::Unused | SelectedValueTransport::Registers { .. } => None,
            });
        let (accumulator, mut result) = carried.next()?;
        if carried.next().is_some() || limit == LoopLimit::Register(accumulator) {
            return None;
        }
        let ScalarType::Integer(word) = function.virtual_register(accumulator)?.scalar_type else {
            return None;
        };
        if !word.is_computational() || word.bits() != Some(32) {
            return None;
        }
        let normalize = match word.sign() {
            IntegerSign::Signed => Kind::SignExtendI32,
            IntegerSign::Unsigned => Kind::ZeroExtendU32,
        };
        let mut normalized = false;
        let mut recurrence = None;
        for instruction in body.rev() {
            if !instruction.provenance.work_settles_only_claimed_sites()
                || instruction
                    .vreg_defs()
                    .any(|defined| defined == accumulator)
            {
                return None;
            }
            if recurrence.is_none() && instruction.vreg_defs().any(|defined| defined == result) {
                match (instruction.kind, instruction.operands.as_slice()) {
                    (Kind::CopyI64, [input, _]) => result = input.virtual_register,
                    (kind, [input, _]) if kind == normalize && !normalized => {
                        normalized = true;
                        result = input.virtual_register;
                    }
                    (Kind::WrappingAddI64, [left, right, _]) if normalized => {
                        let term = match (
                            left.virtual_register == accumulator,
                            right.virtual_register == accumulator,
                        ) {
                            (true, false) => right.virtual_register,
                            (false, true) => left.virtual_register,
                            _ => return None,
                        };
                        if instruction.provenance.has_any_obligations() {
                            return None;
                        }
                        recurrence = Some(Self {
                            accumulator,
                            update: instruction.id,
                            term,
                            normalize,
                        });
                        continue;
                    }
                    _ => return None,
                }
            }
            // In particular the sum cannot also feed a load, a multiplier
            // or another arithmetic chain disguised as a uniform input.
            if instruction.vreg_uses().any(|input| input == accumulator) {
                return None;
            }
        }
        recurrence
    }

    pub(in crate::auto_vectorize) fn finish(
        self,
        dag: &mut Vec<VecDagNode>,
        root: usize,
        constraints: &SelectedConstraintKeys,
        header: &SelectedBlock,
        reloads: usize,
    ) -> Option<(usize, Reduction)> {
        let keys = constraints;
        keys.packed_materialize_zero?;
        keys.packed_add_u32x4_reg?;
        keys.packed_reduce_int_reg?;
        // Turn the terminal multiply into MLA. Both the indexed cleanup
        // and the grouped loop consume the same load/broadcast leaves.
        let (input, multiplier, leaf_len) = match dag.get(root)? {
            VecDagNode::Load { .. } if dag.len() == 1 => (root, None, 1),
            &VecDagNode::Binary {
                op: VectorBinaryOp::MulI32x4,
                lhs,
                rhs,
            } if root + 1 == dag.len() && root == 1 + usize::from(lhs != rhs) => {
                keys.packed_fma_f32x4_reg?;
                (lhs, Some(rhs), dag.len() - 1)
            }
            VecDagNode::Broadcast(_)
            | VecDagNode::Widening(_)
            | VecDagNode::Load { .. }
            | VecDagNode::SignExtend { .. }
            | VecDagNode::Binary { .. }
            | VecDagNode::Select { .. } => return None,
        };
        let leaves = &dag[..leaf_len];
        if !leaves
            .iter()
            .all(|node| matches!(node, VecDagNode::Load { .. } | VecDagNode::Broadcast(_)))
            || !leaves
                .iter()
                .any(|node| matches!(node, VecDagNode::Load { .. }))
        {
            return None;
        }
        // A materialized bound lives in the original scalar header. The
        // packed path skips it, so it cannot supply a seed or load base.
        for (position, instruction) in header.instructions.iter().enumerate() {
            for defined in instruction.vreg_defs() {
                if defined == self.accumulator
                    || (position >= reloads
                        && leaves.iter().any(|node| {
                            matches!(node, VecDagNode::Load { base, .. } if base.root_vreg() == defined)
                        }))
                {
                    return None;
                }
            }
        }
        if multiplier.is_some() {
            dag.pop();
        }
        Some((
            input,
            Reduction {
                reloads,
                accumulator: self.accumulator,
                normalize: self.normalize,
                multiplier,
            },
        ))
    }
}

#[derive(Clone, Copy)]
pub(in crate::auto_vectorize) struct Reduction {
    pub(in crate::auto_vectorize) reloads: usize, // Number of leading header base-reload instructions preserved before both paths.
    pub(in crate::auto_vectorize) accumulator: VirtualRegisterId, // Scalar accumulator register combined once after horizontal vector reduction.
    pub(in crate::auto_vectorize) normalize: Kind, // Word normalization applied after folding the vector sum into `accumulator`.
    pub(in crate::auto_vectorize) multiplier: Option<usize>, // Second DAG leaf index when a terminal `MulI32x4` was folded into MLA.
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod finish_tests {
    use super::*;
    use crate::auto_vectorize::tests::{TestLoopKind, build_loop_fixture};
    use target::NativeTarget;

    #[test]
    fn finish_preserves_dag_on_rejection_and_pops_terminal_multiply_on_success() {
        let (function, _, mut constraints, _) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Copy);
        let header = &function.blocks[0];
        let recurrence = Recurrence {
            accumulator: VirtualRegisterId(99),
            update: SelectedInstructionId(0),
            term: VirtualRegisterId(98),
            normalize: Kind::SignExtendI32,
        };
        let load_a = VecDagNode::Load {
            lane_bytes: 4,
            base: BasePointerSource::Direct {
                ptr_vreg: VirtualRegisterId(1),
            },
            place: PlaceId::new(1).unwrap(),
            instruction: SelectedInstructionId(1),
            tap_elements: 0,
            offset_exact: true,
        };
        let load_b = VecDagNode::Load {
            lane_bytes: 4,
            base: BasePointerSource::Direct {
                ptr_vreg: VirtualRegisterId(2),
            },
            place: PlaceId::new(2).unwrap(),
            instruction: SelectedInstructionId(2),
            tap_elements: 0,
            offset_exact: true,
        };
        let mul = VecDagNode::Binary {
            op: VectorBinaryOp::MulI32x4,
            lhs: 0,
            rhs: 1,
        };

        // 1. Missing `packed_fma_f32x4_reg` leaves the DAG unmutated.
        let saved_fma = constraints.packed_fma_f32x4_reg.take();
        let mut dag = vec![load_a.clone(), load_b.clone(), mul.clone()];
        assert!(
            recurrence
                .finish(&mut dag, 2, &constraints, header, 0)
                .is_none()
        );
        assert_eq!(dag.len(), 3);

        // 2. With all keys present, `finish` succeeds and pops the terminal multiply.
        constraints.packed_fma_f32x4_reg = saved_fma;
        let (input, reduction) = recurrence
            .finish(&mut dag, 2, &constraints, header, 0)
            .unwrap();
        assert_eq!(input, 0);
        assert_eq!(reduction.multiplier, Some(1));
        assert_eq!(dag.len(), 2);
    }
}
