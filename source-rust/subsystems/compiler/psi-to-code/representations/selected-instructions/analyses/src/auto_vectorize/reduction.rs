//! A reduction is a read-only map whose only result crosses the backedge.
//! Trace the new scalar sum back through edge copies and word normalization
//! to the wrapping add. Its other operand must be independent of the sum.
//! Products and partial sums then live in Z/(2^32), so all groups can start
//! at zero and the scalar seed is needed only once, after the horizontal add.

use super::*;
use selected_instructions::{
    SelectedAddressBase, SelectedInstructionKind as Kind, SelectedStructuralBinding,
    SelectedStructuralTransport, SelectedValueTransport,
};

/// When scalar cleanup is off, selection reloads borrowed block parameters
/// from frame slots before the test and writes the same pointers back on the
/// edge. Keep the reloads before both paths. Only identity transfers may be
/// skipped by the packed iterations.
pub(super) struct ForwardedBases(SmallMap<LocalStorageSlotId, VirtualRegisterId>);

impl ForwardedBases {
    pub(super) fn parse(header: &SelectedBlock) -> Option<Self> {
        let mut bases = SmallMap::new();
        for pair in header.instructions.chunks_exact(2) {
            let [address, load] = pair else { break };
            let Kind::FrameAddress {
                slot:
                    FrameStorageSlotId::Local(
                        slot @ LocalStorageSlotId::StructuralBlockParameter { .. },
                    ),
                byte_offset: 0,
            } = address.kind
            else {
                break;
            };
            let [source, result] = load.operands.as_slice() else {
                return None;
            };
            if load.kind != (Kind::Load64 { byte_offset: 0 })
                || !address.vreg_defs().eq([source.virtual_register])
                || bases.get(&slot).is_some()
                || pair.iter().any(|row| {
                    row.provenance.has_any_obligations()
                        || !row.provenance.work_settles_only_claimed_sites()
                })
            {
                return None;
            }
            bases.insert(slot, result.virtual_register);
        }
        Some(Self(bases))
    }

    pub(super) fn instruction_count(&self) -> usize {
        2 * self.0.entries.len()
    }

    pub(super) fn forwards(&self, slot: LocalStorageSlotId, source: VirtualRegisterId) -> bool {
        self.0.get(&slot) == Some(&source)
    }

    pub(super) fn preserves(&self, binding: &SelectedStructuralBinding) -> bool {
        match binding.transport {
            SelectedStructuralTransport::Unused => true,
            SelectedStructuralTransport::Address {
                base: SelectedAddressBase::Register(source),
                byte_offset: 0,
                destination,
                ..
            } => binding.source_indices.is_empty() && self.forwards(destination, source),
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Recurrence {
    pub(super) accumulator: VirtualRegisterId,
    pub(super) update: SelectedInstructionId,
    pub(super) term: VirtualRegisterId,
    normalize: Kind,
}

impl Recurrence {
    pub(super) fn recognize(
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
        // A boundary can settle work between instructions. The packed path
        // would skip that event even if every scalar opcode were pure.
        if function.boundary_settlements.iter().any(|settlement| {
            settlement.block == successor.block || blocks.contains(&settlement.block)
        }) {
            return None;
        }
        let body = blocks
            .iter()
            .flat_map(|block| &function.blocks[block.0 as usize].instructions);
        // Edge transfers snapshot the arguments before assigning parameters.
        // A bound or coefficient passed through those copies is invariant.
        // The caller rejects duplicate definitions and intermediate rebindings.
        let mut originals = VregTable::new(function.virtual_registers.len());
        for instruction in body.clone() {
            if let (Kind::CopyI64, [source, destination]) =
                (instruction.kind, instruction.operands.as_slice())
            {
                let original = originals
                    .get(&source.virtual_register)
                    .copied()
                    .unwrap_or(source.virtual_register);
                originals.insert(destination.virtual_register, original);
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
                    && originals.get(&argument) != Some(&parameter) =>
                {
                    Some((parameter, argument))
                }
                _ => None,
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

    pub(super) fn finish(
        self,
        dag: &mut Vec<VecDagNode>,
        root: usize,
        constraints: &SelectedSelectionConstraints,
        header: &SelectedBlock,
        reloads: usize,
    ) -> Option<(usize, Reduction)> {
        let keys = &constraints.keys;
        keys.packed_materialize_zero?;
        keys.packed_add_u32x4_reg?;
        keys.packed_reduce_int_reg?;
        // A materialized bound lives in the original scalar header. The
        // packed path skips it, so it cannot supply a seed or load base.
        for (position, instruction) in header.instructions.iter().enumerate() {
            for defined in instruction.vreg_defs() {
                if defined == self.accumulator || (position >= reloads && dag.iter().any(|node| {
                    matches!(node, VecDagNode::Load { base, .. } if base.root_vreg() == defined)
                })) {
                    return None;
                }
            }
        }
        // Turn the terminal multiply into MLA. Both the indexed cleanup
        // and the grouped loop consume the same load/broadcast leaves.
        let (input, multiplier) = match dag.get(root)? {
            VecDagNode::Load { .. } if dag.len() == 1 => (root, None),
            &VecDagNode::Binary {
                op: VectorBinaryOp::MulI32x4,
                lhs,
                rhs,
            } if root + 1 == dag.len() && root == 1 + usize::from(lhs != rhs) => {
                keys.packed_fma_f32x4_reg?;
                dag.pop();
                (lhs, Some(rhs))
            }
            _ => return None,
        };
        if !dag
            .iter()
            .all(|node| matches!(node, VecDagNode::Load { .. } | VecDagNode::Broadcast(_)))
            || !dag
                .iter()
                .any(|node| matches!(node, VecDagNode::Load { .. }))
        {
            return None;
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
pub(super) struct Reduction {
    pub(super) reloads: usize,
    pub(super) accumulator: VirtualRegisterId,
    pub(super) normalize: Kind,
    pub(super) multiplier: Option<usize>,
}

#[cfg(test)]
mod tests;
