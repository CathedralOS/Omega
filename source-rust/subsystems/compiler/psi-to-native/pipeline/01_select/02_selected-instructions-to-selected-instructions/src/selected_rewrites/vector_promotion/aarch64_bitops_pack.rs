use super::cleanup::make_operands;
use super::*;
use selected_instructions::scratch::StampMap;

#[derive(Clone, Copy)]
struct Binary {
    index: usize,
    left: VirtualRegisterId,
    right: VirtualRegisterId,
}

impl Binary {
    fn other(self, operand: VirtualRegisterId) -> Option<VirtualRegisterId> {
        if operand == self.left {
            Some(self.right)
        } else {
            (operand == self.right).then_some(self.left)
        }
    }
}

// Packed lane boundaries do not affect XOR, AND, BIC or BSL.
pub(super) fn fold_block(
    block: &mut SelectedBlock,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &PackedRegKeys,
    uses: &StampMap<usize>,
    multi_def: &impl Fn(VirtualRegisterId) -> bool,
    mut transfer: impl FnMut(usize, usize),
) {
    use SelectedInstructionKind as K;
    if !block
        .instructions
        .iter()
        .any(|inst| matches!(inst.kind, K::PackedBitXorU32x4Reg | K::PackedBitXorU64x2Reg))
    {
        return;
    }
    let mut xors = StampMap::<Binary>::new();
    let mut ands = StampMap::<Binary>::new();
    let mut ones = StampMap::<()>::new();
    for (index, inst) in block.instructions.iter_mut().enumerate() {
        let [lhs, rhs, result] = inst.operands.as_slice() else {
            continue;
        };
        let (left, right, dst) = (
            lhs.virtual_register,
            rhs.virtual_register,
            result.virtual_register,
        );
        if [left, right, dst].into_iter().any(multi_def) {
            continue;
        }
        let producer = Binary { index, left, right };
        let track = uses.get(dst.0) == Some(&1) && inst.provenance.edges.is_empty();
        let orders = [(left, right), (right, left)];
        #[allow(clippy::wildcard_enum_match_arm)]
        // Other operations cannot establish these bitwise identities.
        match inst.kind {
            K::PackedBitXorU32x4Reg | K::PackedBitXorU64x2Reg => {
                let blend = orders.into_iter().find_map(|(masked, base)| {
                    let and = *ands.get(masked.0)?;
                    [(and.left, and.right), (and.right, and.left)]
                        .into_iter()
                        .find_map(|(diff, mask)| {
                            let xor = *xors.get(diff.0)?;
                            Some((xor.index, and.index, mask, xor.other(base)?, base))
                        })
                });
                if let Some((xor, and, mask, a, b)) = blend
                    && let Some(key) = keys.bit_select_i16x8_reg
                    && let Some(row) = environment.constraint(key)
                {
                    inst.kind = K::PackedBitSelectI16x8Reg;
                    replace_operands(inst, key, row, &[mask, a, b, dst]);
                    transfer(xor, index);
                    transfer(and, index);
                } else if track {
                    xors.insert(dst.0, producer);
                }
            }
            K::PackedBitAndI16x8Reg | K::PackedBitAndU32x4Reg | K::PackedBitAndU8x16Reg => {
                let clear = orders.into_iter().find_map(|(inverted, value)| {
                    let xor = *xors.get(inverted.0)?;
                    [xor.left, xor.right].into_iter().find_map(|v| {
                        ones.get(v.0)?;
                        Some((xor.index, xor.other(v)?, value))
                    })
                });
                let key = keys.bit_andnot_i16x8_reg;
                if let Some((xor, mask, value)) = clear
                    && let Some(row) = environment.constraint(key)
                {
                    inst.kind = K::PackedBitAndNotI16x8Reg;
                    replace_operands(inst, key, row, &[mask, value, dst]);
                    transfer(xor, index);
                } else if track {
                    ands.insert(dst.0, producer);
                }
            }
            K::PackedCmpEqI16x8Reg
            | K::PackedCmpEqU8x16Reg
            | K::PackedCmpEqU32x4Reg
            | K::PackedCmpEqU64x2Reg
                if left == right =>
            {
                ones.insert(dst.0, ());
            }
            _ => {}
        }
    }
}

fn replace_operands(
    inst: &mut SelectedInstruction,
    key: RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    regs: &[VirtualRegisterId],
) {
    inst.constraint = key;
    inst.operands = make_operands(row, regs);
    inst.implicit_uses.clone_from(&row.implicit_uses);
    inst.implicit_defs.clone_from(&row.implicit_defs);
    inst.clobbers.clone_from(&row.clobbers);
}
