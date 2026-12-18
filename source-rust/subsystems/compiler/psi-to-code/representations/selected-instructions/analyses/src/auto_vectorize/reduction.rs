//! A reduction is a read-only map whose only result crosses the backedge.
//! Trace the new scalar sum back through edge copies and word normalization
//! to the wrapping add. Its other operand must be independent of the sum.
//! Products and partial sums then live in Z/(2^32), so all groups can start
//! at zero and the scalar seed is needed only once, after the horizontal add.

use super::*;
use selected_instructions::{SelectedInstructionKind as Kind, SelectedValueTransport};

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
        let mut carried = successor
            .bindings
            .iter()
            .filter_map(|binding| match binding.transport {
                SelectedValueTransport::Registers {
                    parameter,
                    argument,
                } if parameter != index && parameter != argument => Some((parameter, argument)),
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
        let body = blocks
            .iter()
            .flat_map(|block| &function.blocks[block.0 as usize].instructions);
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
    ) -> Option<(usize, Reduction)> {
        let keys = &constraints.keys;
        keys.packed_materialize_zero?;
        keys.packed_add_u32x4_reg?;
        keys.packed_reduce_int_reg?;
        // A materialized bound lives in the original scalar header. The
        // packed path skips it, so it cannot supply a seed or load base.
        for defined in header
            .instructions
            .iter()
            .flat_map(SelectedInstruction::vreg_defs)
        {
            if defined == self.accumulator || dag.iter().any(|node| {
                matches!(node, VecDagNode::Load { base, .. } if base.root_vreg() == defined)
            }) {
                return None;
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
                accumulator: self.accumulator,
                normalize: self.normalize,
                multiplier,
            },
        ))
    }
}

#[derive(Clone, Copy)]
pub(super) struct Reduction {
    pub(super) accumulator: VirtualRegisterId,
    pub(super) normalize: Kind,
    pub(super) multiplier: Option<usize>,
}

#[cfg(test)]
mod tests;
