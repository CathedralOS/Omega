//! Minimum instruction cover for adjacent x86 bit trees, including the
//! destructive and wide forms excluded from the untied region extractor.
use super::super::{
    emit_rows::{integer_value_to_u64, make_operands},
    liveness::LiveImplicitUnits,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::machine_effects::machine_semantic_kind;
use selected_instructions::{
    SelectedInstruction as Row, SelectedInstructionKind as Kind, VirtualRegisterId as Register,
    instructions::IntegerBinary512 as Binary,
};
use target::{X86FeatureSet, X86TargetFeature as Feature};

#[derive(Clone, Copy)]
enum Logic {
    And,
    Or,
    Xor,
    AndNot,
}

impl Logic {
    fn evaluate(self, left: u8, right: u8) -> u8 {
        match self {
            Self::And => left & right,
            Self::Or => left | right,
            Self::Xor => left ^ right,
            Self::AndNot => !left & right,
        }
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn logic(kind: Kind) -> Option<(u16, Logic)> {
    use Logic::*;
    Some(match kind {
        Kind::PackedBitAndU32x4Reg | Kind::PackedBitAndI16x8Reg | Kind::PackedBitAndU8x16Reg => {
            (128, And)
        }
        Kind::PackedBitOrU32x4Reg | Kind::PackedBitOrU8x16Reg => (128, Or),
        Kind::PackedBitXorU32x4Reg | Kind::PackedBitXorU64x2Reg => (128, Xor),
        Kind::PackedBitAndNotU32x4Reg | Kind::PackedBitAndNotI16x8Reg => (128, AndNot),
        Kind::PackedAndU8x32Reg => (256, And),
        Kind::PackedOrU8x32Reg => (256, Or),
        Kind::PackedXorU8x32Reg => (256, Xor),
        Kind::PackedAndNotU8x32Reg => (256, AndNot),
        Kind::PackedIntegerBinary512 {
            operation: Binary::And,
        } => (512, And),
        Kind::PackedIntegerBinary512 {
            operation: Binary::Or,
        } => (512, Or),
        Kind::PackedIntegerBinary512 {
            operation: Binary::Xor,
        } => (512, Xor),
        Kind::PackedIntegerBinary512 {
            operation: Binary::AndNot,
        } => (512, AndNot),
        _ => return None,
    })
}

struct Tile {
    kind: Kind,
    registers: Vec<Register>,
}

fn input(row: &Row, index: usize) -> Register {
    row.operands[index].virtual_register
}
fn output(row: &Row) -> Register {
    row.operands.last().unwrap().virtual_register
}

pub(in crate::aegraph) fn has_any_eligible_feature(features: X86FeatureSet) -> bool {
    features.contains(Feature::Bmi1)
        || features.contains(Feature::Bmi2)
        || features.contains(Feature::Avx512f)
}

pub(in crate::aegraph) fn eligible_root(kind: Kind, features: X86FeatureSet) -> bool {
    (kind == Kind::BitwiseAndI64
        && (features.contains(Feature::Bmi1) || features.contains(Feature::Bmi2)))
        || (features.contains(Feature::Avx512f) && logic(kind).is_some())
}

#[inline]
pub(crate) fn might_be_eligible_root(kind: Kind) -> bool {
    kind == Kind::BitwiseAndI64 || logic(kind).is_some()
}

fn vector(rows: &[Row], features: X86FeatureSet) -> Option<Tile> {
    let root = rows.last()?;
    let (width, _) = logic(root.kind)?;
    if !features.contains(Feature::Avx512f)
        || (width != 512 && !features.contains(Feature::Avx512vl))
    {
        return None;
    }
    // Bit i of each column is that input at Intel row i = 4*a + 2*b + c.
    // Evaluate the whole tree on all eight triples in parallel.
    let mut leaves = [Register(0); 3];
    let mut count = 0;
    let mut tables = [0; 3];
    for (position, row) in rows.iter().enumerate() {
        let (current, operation) = logic(row.kind)?;
        if current != width || row.operands.len() != 3 {
            return None;
        }
        let mut column = |register| {
            if let Some(index) = rows[..position]
                .iter()
                .position(|prior| output(prior) == register)
            {
                return Some(tables[index]);
            }
            let index = leaves[..count]
                .iter()
                .position(|&leaf| leaf == register)
                .unwrap_or(count);
            *leaves.get_mut(index)? = register;
            count = count.max(index + 1);
            Some([0xf0, 0xcc, 0xaa][index])
        };
        tables[position] = operation.evaluate(column(input(row, 0))?, column(input(row, 1))?);
    }
    if count != 3 {
        return None;
    }
    let imm8 = tables[rows.len() - 1];
    let kind = match width {
        128 => Kind::Vpternlogd128 { imm8 },
        256 => Kind::Vpternlogd256 { imm8 },
        512 => Kind::Vpternlogd512 { imm8 },
        _ => return None,
    };
    let [accumulator, left, right] = leaves;
    Some(Tile {
        kind,
        registers: vec![left, right, accumulator, output(root)],
    })
}

pub(in crate::aegraph) struct Facts<'facts> {
    pub features: X86FeatureSet,
    pub uses: &'facts [u32],
    pub definitions: &'facts [u32],
    pub constants: &'facts [Option<u64>],
    pub ranges: &'facts [Option<operation_evidence::value_ranges::ValueRange>],
    pub live: &'facts LiveImplicitUnits,
    pub environment: &'facts ValidatedTargetRegisterEnvironment,
}

impl Facts<'_> {
    fn scalar(&self, rows: &[Row]) -> Option<Tile> {
        let (root, producers) = rows.split_last()?;
        if root.kind != Kind::BitwiseAndI64 || root.operands.len() != 3 {
            return None;
        }
        let mask = producers.last()?;
        let value = if input(root, 0) == output(mask) {
            input(root, 1)
        } else if input(root, 1) == output(mask) {
            input(root, 0)
        } else {
            return None;
        };
        if mask.operands.len() != 2 {
            return None;
        }
        if producers.len() == 1
            && mask.kind == Kind::BitwiseNotI64
            && self.features.contains(Feature::Bmi1)
        {
            return Some(Tile {
                kind: Kind::Bmi1AndnI64,
                registers: vec![input(mask, 0), value, output(root)],
            });
        }
        let [shift, _] = producers else { return None };
        let Kind::WrappingSubtractI64Immediate { immediate } = mask.kind else {
            return None;
        };
        if !self.features.contains(Feature::Bmi2)
            || integer_value_to_u64(immediate) != Some(1)
            || input(mask, 0) != output(shift)
            || shift.operands.len() != 3
            || !matches!(
                shift.kind,
                Kind::WrappingShiftLeftI64
                    | Kind::Bmi2WrappingShiftI64 {
                        direction: selected_instructions::instructions::Bmi2ShiftDirection::Left
                    }
            )
            || self.constants[input(shift, 0).0 as usize] != Some(1)
        {
            return None;
        }
        // Wrapping shifts reduce modulo 64. BZHI instead retains all
        // bits for indices 64..255, so require an unsigned six-bit count.
        let count = input(shift, 1);
        let index = count.0 as usize;
        if !self.ranges[index].is_some_and(|range| range.min >= 0 && range.max < 64)
            && !self.constants[index].is_some_and(|constant| constant < 64)
        {
            return None;
        }
        Some(Tile {
            kind: Kind::Bmi2BzhiU64,
            registers: vec![value, count, output(root)],
        })
    }

    fn candidate(&self, rows: &[Row], start: usize) -> Option<Row> {
        let root = rows.last()?;
        let tile = if root.kind == Kind::BitwiseAndI64 {
            self.scalar(rows)?
        } else {
            vector(rows, self.features)?
        };
        // Every removed definition must be consumed inside this cover.
        for (position, row) in rows.iter().enumerate() {
            if position + 1 < rows.len() {
                let uses = rows[position + 1..]
                    .iter()
                    .flat_map(|later| &later.operands)
                    .filter(|operand| {
                        operand.access.reads() && operand.virtual_register == output(row)
                    })
                    .count();
                if uses == 0 || uses != self.uses[output(row).0 as usize] as usize {
                    return None;
                }
            }
            if self.live.clobbers_live_at(start + position, &row.clobbers) {
                return None;
            }
        }
        let key = self
            .environment
            .selected_keys()
            .for_semantic(machine_semantic_kind(tile.kind))?;
        let constraint = self.environment.constraint(key)?;
        if constraint.operands.len() != tile.registers.len()
            || !constraint.implicit_defs.is_empty()
            || !constraint.implicit_uses.is_empty()
            || self
                .live
                .clobbers_live_at(start + rows.len() - 1, &constraint.clobbers)
        {
            return None;
        }
        let operands = make_operands(constraint, &tile.registers);
        if operands.iter().any(|operand| {
            !rows.iter().flat_map(|row| &row.operands).any(|source| {
                source.virtual_register == operand.virtual_register && source.class == operand.class
            })
        }) {
            return None;
        }
        let mut provenance = root.provenance.clone();
        for producer in &rows[..rows.len() - 1] {
            if tile.registers.contains(&output(producer))
                || producer.provenance.inlined_machine() != provenance.inlined_machine()
                || producer.provenance.inlined_call_chain() != provenance.inlined_call_chain()
            {
                return None;
            }
            super::super::emit_rows::merge_provenance_into(&mut provenance, &producer.provenance);
        }
        Some(Row {
            id: root.id,
            kind: tile.kind,
            constraint: key,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: constraint.clobbers.as_slice().into(),
            provenance,
        })
    }

    pub(in crate::aegraph) fn extract(
        &self,
        rows: &[Row],
        barrier: impl Fn(&Row) -> bool,
    ) -> Option<Vec<Row>> {
        let mut costs = vec![0; rows.len() + 1];
        let mut choices = vec![None; rows.len()];
        let mut replacements = Vec::new();
        let mut run = 0;
        for (index, row) in rows.iter().enumerate() {
            let end = index + 1;
            costs[end] = costs[index] + 1;
            if row.operands.is_empty()
                || !row.implicit_defs.is_empty()
                || !row.implicit_uses.is_empty()
                || !row.provenance.edges.is_empty()
                || barrier(row)
                || row.operands.iter().enumerate().any(|(slot, operand)| {
                    self.definitions.get(operand.virtual_register.0 as usize) != Some(&1)
                        || operand.access
                            != if slot + 1 == row.operands.len() {
                                register_model::RegisterOperandAccess::Def
                            } else {
                                register_model::RegisterOperandAccess::Use
                            }
                })
            {
                run = 0;
                continue;
            }
            run += 1;
            for length in 2..=run.min(3) {
                let start = end - length;
                if costs[start] + 1 < costs[end]
                    && let Some(replacement) = self.candidate(&rows[start..end], start)
                {
                    costs[end] = costs[start] + 1;
                    choices[index] = Some((start, replacements.len()));
                    replacements.push(Some(replacement));
                }
            }
        }
        if costs[rows.len()] == rows.len() {
            return None;
        }
        let mut result = Vec::with_capacity(costs[rows.len()]);
        let mut end = rows.len();
        while end > 0 {
            if let Some((start, replacement)) = choices[end - 1].take() {
                result.push(replacements[replacement].take()?);
                end = start;
            } else {
                end -= 1;
                result.push(rows[end].clone());
            }
        }
        result.reverse();
        Some(result)
    }
}

#[cfg(test)]
#[path = "bitwise_tests.rs"]
mod tests;
