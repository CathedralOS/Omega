// Combine independent register operations after inlining has exposed the halves.
// Keep each original result definition in place. Only hoist a load across
// a store when both addresses resolve to distinct local frame slots.
use super::*;
use crate::selected_rewrites::loop_optimization::LoopFeatureAvailability;
use crate::selected_rewrites::structural_rewrites::instruction_from_row;
use selected_instruction_analyses::feature_availability::{
    analyze_feature_availability, compute_x86_entry_feature,
};
use selected_instructions::{
    RegisterOperation, SelectedInstructionKind as Kind, SelectedProgramContracts,
    instructions::{IntegerBinary512 as Binary, IntegerUnary512 as Unary},
};
use target::{CpuFeature, X86TargetFeature};

#[path = "halves.rs"]
mod halves;

#[derive(Clone, Copy)]
enum Operation {
    Binary(Binary),
    Unary(Unary),
    Widen,
    Quarters(Unary),
    BinaryQuarters(Binary),
}

fn operation(kind: Kind) -> Option<Operation> {
    use Operation::{Binary as Pair, Quarters, Unary as Single, Widen};
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "Only independent pure packed operations can form a wider instruction"
    )]
    Some(match kind {
        // u8x32::avg is itself two 128-bit averages.
        Kind::PackedAvgU8x16Reg => Operation::BinaryQuarters(Binary::AverageUnsignedByte),
        Kind::PackedAndNotU8x32Reg => Pair(Binary::AndNot),
        Kind::PackedAndU8x32Reg => Pair(Binary::And),
        Kind::PackedOrU8x32Reg => Pair(Binary::Or),
        Kind::PackedXorU8x32Reg => Pair(Binary::Xor),
        Kind::PackedAddI16x16Reg => Pair(Binary::AddWord),
        Kind::PackedSubI16x16Reg => Pair(Binary::SubWord),
        Kind::PackedAddI32x8Reg => Pair(Binary::AddDword),
        Kind::PackedSubI32x8Reg => Pair(Binary::SubDword),
        Kind::PackedSaturatingAddU16x16Reg => Pair(Binary::AddUnsignedWordSaturating),
        Kind::PackedSaturatingSubU16x16Reg => Pair(Binary::SubUnsignedWordSaturating),
        Kind::PackedMinU16x16Reg => Pair(Binary::MinUnsignedWord),
        Kind::PackedMaxU16x16Reg => Pair(Binary::MaxUnsignedWord),
        Kind::PackedAddI64x4Reg => Pair(Binary::AddQword),
        Kind::PackedSubI64x4Reg => Pair(Binary::SubQword),
        Kind::PackedSaturatingAddI8x32Reg => Pair(Binary::AddSignedByteSaturating),
        Kind::PackedSaturatingSubI8x32Reg => Pair(Binary::SubSignedByteSaturating),
        Kind::PackedMinI8x32Reg => Pair(Binary::MinSignedByte),
        Kind::PackedMaxI8x32Reg => Pair(Binary::MaxSignedByte),
        Kind::PackedAbsI8x32Reg => Single(Unary::AbsByte),
        Kind::PackedMulI16x16Reg => Pair(Binary::MulLowWord),
        Kind::PackedMinU8x32Reg => Pair(Binary::MinUnsignedByte),
        Kind::PackedMaxU8x32Reg => Pair(Binary::MaxUnsignedByte),
        Kind::PackedAddU8x32Reg => Pair(Binary::AddByte),
        Kind::PackedSubU8x32Reg => Pair(Binary::SubByte),
        Kind::PackedSaturatingAddU8x32Reg => Pair(Binary::AddUnsignedByteSaturating),
        Kind::PackedSaturatingSubU8x32Reg => Pair(Binary::SubUnsignedByteSaturating),
        Kind::PackedMinI16x16Reg => Pair(Binary::MinSignedWord),
        Kind::PackedMaxI16x16Reg => Pair(Binary::MaxSignedWord),
        Kind::PackedMinI32x8Reg => Pair(Binary::MinSignedDword),
        Kind::PackedMaxI32x8Reg => Pair(Binary::MaxSignedDword),
        Kind::PackedAbsI16x16Reg => Single(Unary::AbsWord),
        Kind::PackedAbsI32x8Reg => Single(Unary::AbsDword),
        Kind::PackedAbsI8x16Reg => Quarters(Unary::AbsByte),
        Kind::PackedAbsI16x8Reg => Quarters(Unary::AbsWord),
        Kind::PackedAbsI32x4Reg => Quarters(Unary::AbsDword),
        Kind::PackedShiftRightLogicalI16x8Reg { count } if count < 16 => {
            Quarters(Unary::RightWord(count))
        }
        Kind::PackedShiftLeftU32x4Reg { count } if count < 32 => Quarters(Unary::LeftDword(count)),
        Kind::PackedSllI16x16Reg { count } if count < 16 => Single(Unary::LeftWord(count)),
        Kind::PackedSraI16x16Reg { count } if count < 16 => {
            Single(Unary::RightArithmeticWord(count))
        }
        Kind::PackedSllI32x8Reg { count } if count < 32 => Single(Unary::LeftDword(count)),
        Kind::PackedSraI32x8Reg { count } if count < 32 => {
            Single(Unary::RightArithmeticDword(count))
        }
        Kind::PackedSrlI32x8Reg { count } if count < 32 => Single(Unary::RightDword(count)),
        Kind::PackedMulHighRoundScaleI16x16Reg | Kind::PackedMulHighRoundScaleI16x16RawReg => {
            Pair(Binary::MulHighRoundScaleWord)
        }
        Kind::PackedMaddI16x16ToI32x8Reg => Pair(Binary::MulAddWords),
        Kind::PackedMulAddBytesU8I8SatToI16x16Reg => Pair(Binary::MulAddBytesSaturating),
        Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg | Kind::PackedNarrowI16x16ToU8x32Reg => {
            Pair(Binary::PackUnsignedBytes)
        }
        Kind::PackedPackInLanesI32x8ToI16x16Reg | Kind::PackedPackI32x8ToI16x16Reg => {
            Pair(Binary::PackSignedWords)
        }
        Kind::PackedWidenU8x16ToI16x16Reg => Widen,
        _ => return None,
    })
}

// The portable byte average is expressed as two XMM averages per YMM.
// Follow both inputs back through matching low/high views. A pair of
// unrelated inserts (or swapped halves) is not an average of the YMMs.
fn average_inputs(rows: &[SelectedInstruction], end: usize) -> Option<[VirtualRegisterId; 2]> {
    let [left_low, right_low, left_high, right_high, low, high, join] =
        rows.get(end.checked_sub(6)?..=end)?
    else {
        return None;
    };
    if join.kind != Kind::PackedInsertHigh128Of256Reg
        || low.kind != Kind::PackedAvgU8x16Reg
        || high.kind != Kind::PackedAvgU8x16Reg
        || !join.vreg_uses().eq(low.vreg_defs().chain(high.vreg_defs()))
    {
        return None;
    }
    let mut inputs = [VirtualRegisterId(0); 2];
    let mut definitions = [VirtualRegisterId(0); 6];
    for (index, row) in rows[end - 6..end].iter().enumerate() {
        let output = row.vreg_defs().next()?;
        if definitions[..index].contains(&output) {
            return None;
        }
        definitions[index] = output;
    }
    for (index, (lower, upper)) in [(left_low, left_high), (right_low, right_high)]
        .into_iter()
        .enumerate()
    {
        let source = lower.vreg_uses().next()?;
        if lower.kind != Kind::PackedExtractLow128Of256Reg
            || upper.kind != Kind::PackedExtractHigh128Of256Reg
            || upper.vreg_uses().next()? != source
            || low.vreg_uses().nth(index)? != lower.vreg_defs().next()?
            || high.vreg_uses().nth(index)? != upper.vreg_defs().next()?
            || definitions.contains(&source)
        {
            return None;
        }
        inputs[index] = source;
    }
    Some(inputs)
}

fn candidate_at(rows: &[SelectedInstruction], position: usize) -> Option<Operation> {
    let kind = rows[position].kind;
    if kind == Kind::PackedInsertHigh128Of256Reg {
        average_inputs(rows, position)?;
        return Some(Operation::Binary(Binary::AverageUnsignedByte));
    }
    operation(kind)
}

// Only reorder full-width transfers between distinct, directly addressed
// frame objects. Preserve calls, unknown aliases, address definitions and
// all other observable operations.
fn can_advance_load(rows: &[SelectedInstruction], start: usize, load: usize) -> bool {
    let Kind::PackedLoad256 { .. } = rows[load].kind else {
        return false;
    };
    let Some(output) = rows[load].vreg_defs().next() else {
        return false;
    };
    let frame = |position: usize| {
        let pointer = rows[position].vreg_uses().next()?;
        let definition = rows[..position]
            .iter()
            .rposition(|row| row.vreg_defs().any(|register| register == pointer))?;
        let Kind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot),
            ..
        } = rows[definition].kind
        else {
            return None;
        };
        Some((slot, definition))
    };
    let Some((source, address)) = frame(load) else {
        return false;
    };
    address < start
        && (start..load).all(|position| {
            let row = &rows[position];
            !row.operands
                .iter()
                .any(|operand| operand.virtual_register == output)
                && (position == start
                    || matches!(row.kind, Kind::FrameAddress { .. })
                    || (matches!(row.kind, Kind::PackedStore256 { .. })
                        && frame(position).is_some_and(|(destination, _)| destination != source)))
        })
}

pub(super) fn promote(
    functions: &mut [SelectedFunction],
    contracts: &SelectedProgramContracts,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> Result<(), StructuralRewriteError> {
    use X86TargetFeature::{Avx512bw, Avx512f};
    let policies = LoopFeatureAvailability::target_policies(environment, Some(contracts));
    let probes = |instruction: &SelectedInstruction| {
        matches!(
            instruction.kind,
            Kind::RegisterAccess {
                operation: RegisterOperation::CpuFeatureProbe(CpuFeature::X86_64(feature))
            } if target::X86FeatureSet::from_feature(feature).with_implied().contains(Avx512f)
        )
    };
    if !contracts
        .x86_deployment_features()
        .with_implied()
        .contains(Avx512f)
        && !functions
            .iter()
            .any(|function| function.instructions().any(probes))
    {
        return Ok(());
    }
    let foundation = compute_x86_entry_feature(functions, contracts, Avx512f);
    let byte_word = compute_x86_entry_feature(functions, contracts, Avx512bw);
    for ((function, foundation), byte_word) in functions.iter_mut().zip(foundation).zip(byte_word) {
        if is_checked_assembly_function(Some(contracts), function.machine)
            || (!foundation && !function.instructions().any(probes))
        {
            continue;
        }
        let facts = (!byte_word && function.instructions().any(probes))
            .then(|| analyze_feature_availability(function, policies));
        let has_wide_storage = halves::Copies::has_wide_storage(function);
        let mut next = function
            .instructions_and_terminators()
            .map(|row| row.id.0)
            .max()
            .unwrap_or(0)
            + 1;
        let mut changed = false;
        let mut folded_average = false;
        let mut copies = None;
        for index in 0..function.blocks.len() {
            let block = &function.blocks[index];
            let available = |feature| {
                facts.as_ref().is_some_and(|availability| {
                    availability
                        .x86_features_at_block(block.id)
                        .contains(feature)
                })
            };
            if !foundation && !available(Avx512f) {
                continue;
            }
            let has_bw = byte_word || available(Avx512bw);
            if has_wide_storage
                && block.instructions.len() >= 32
                && !function
                    .boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == block.id)
                && block.instructions.iter().any(|row| {
                    matches!(
                        row.kind,
                        Kind::Load8Frame { .. }
                            | Kind::Load16Frame { .. }
                            | Kind::Load8 { .. }
                            | Kind::Load16 { .. }
                    )
                })
            {
                let copies = copies.get_or_insert_with(|| halves::Copies::new(function));
                let mut builder = Builder {
                    environment,
                    keys,
                    next: &mut next,
                    registers: &mut std::sync::Arc::make_mut(&mut function.contracts)
                        .virtual_registers,
                    prefix: Vec::new(),
                };
                changed |=
                    copies.rewrite(&mut function.blocks[index].instructions, &mut builder)?;
            }
            let mut start = 0;
            while start < function.blocks[index].instructions.len() {
                let rows = &function.blocks[index].instructions;
                let Some(candidate) = candidate_at(rows, start) else {
                    start += 1;
                    continue;
                };
                if !has_bw
                    && !matches!(
                        candidate,
                        Operation::Binary(
                            Binary::MinSignedDword
                                | Binary::MaxSignedDword
                                | Binary::AddQword
                                | Binary::SubQword
                                | Binary::AddDword
                                | Binary::SubDword
                                | Binary::And
                                | Binary::AndNot
                                | Binary::Or
                                | Binary::Xor
                        ) | Operation::Unary(
                            Unary::AbsDword
                                | Unary::LeftDword(_)
                                | Unary::RightDword(_)
                                | Unary::RightArithmeticDword(_)
                        ) | Operation::Quarters(Unary::AbsDword | Unary::LeftDword(_))
                    )
                {
                    start += 1;
                    continue;
                }
                let count = if matches!(
                    candidate,
                    Operation::Quarters(_) | Operation::BinaryQuarters(_)
                ) {
                    4
                } else {
                    2
                };
                let mut positions = [start; 4];
                let mut found = 1;
                for position in start + 1..rows.len().min(start + 65) {
                    // A new wide temporary must never span an ABI boundary.
                    if is_call_like_inst(&rows[position].kind)
                        || rows[position].kind == Kind::VZeroUpper
                    {
                        break;
                    }
                    if rows[position].kind == rows[start].kind
                        && candidate_at(rows, position).is_some()
                    {
                        positions[found] = position;
                        found += 1;
                        if found == count {
                            break;
                        }
                    }
                }
                let positions = &positions[..count];
                if found != count {
                    start += 1;
                    continue;
                }
                // Every input must denote the same value at the first operation.
                // A late load can move only across disjoint local stores.
                let mut late_load = None;
                let mut independent = true;
                for &position in &positions[1..] {
                    let average = average_inputs(rows, position);
                    let original = rows[position].vreg_uses().filter(|_| average.is_none());
                    for input in original.chain(average.into_iter().flatten()) {
                        if let Some(offset) = rows[start..position]
                            .iter()
                            .rposition(|row| row.vreg_defs().any(|output| output == input))
                        {
                            let definition = start + offset;
                            if average.is_some()
                                || late_load.is_some()
                                || !can_advance_load(rows, start, definition)
                            {
                                independent = false;
                                break;
                            }
                            late_load = Some(definition);
                        }
                    }
                }
                if !independent {
                    start += 1;
                    continue;
                }
                let mut adjusted = [start; 4];
                let adjusted = &mut adjusted[..count];
                adjusted.copy_from_slice(positions);
                if let Some(load) = late_load {
                    if function.boundary_settlements.iter().any(|settlement| {
                        settlement.block == function.blocks[index].id
                            && (start + 1..=load).contains(&(settlement.instruction_index as usize))
                    }) {
                        start += 1;
                        continue;
                    }
                    function.blocks[index].instructions[start..=load].rotate_right(1);
                    for position in adjusted.iter_mut() {
                        if *position < load {
                            *position += 1;
                        }
                    }
                    start += 1;
                }
                let mut builder = Builder {
                    environment,
                    keys,
                    next: &mut next,
                    registers: &mut std::sync::Arc::make_mut(&mut function.contracts)
                        .virtual_registers,
                    prefix: Vec::new(),
                };
                builder.combine(
                    &mut function.blocks[index].instructions,
                    adjusted,
                    candidate,
                )?;
                let added = builder.prefix.len();
                let block = &mut function.blocks[index];
                block.instructions.splice(start..start, builder.prefix);
                for settlement in
                    &mut std::sync::Arc::make_mut(&mut function.contracts).boundary_settlements
                {
                    if settlement.block == block.id && settlement.instruction_index as usize > start
                    {
                        settlement.instruction_index += added as u32;
                    }
                }
                changed = true;
                folded_average |=
                    matches!(candidate, Operation::Binary(Binary::AverageUnsignedByte));
                start += added + 1;
            }
        }
        if changed {
            if let Some(copies) = copies {
                copies.remap_accesses(function);
            }
            if folded_average {
                run_baseline_dce(function);
            }
            if folded_average || has_wide_storage {
                // DCE can remove address materializations as well as the
                // XMM average tree. Retire their accesses before renumbering.
                reconcile_memory_accesses_with(function, |_| None, |_| false);
                prune_dead_metadata(function);
            }
            renumber_function(function);
        }
    }
    Ok(())
}

struct Builder<'a> {
    environment: &'a ValidatedTargetRegisterEnvironment,
    keys: &'a SelectedConstraintKeys,
    next: &'a mut u32,
    registers: &'a mut Vec<VirtualRegister>,
    prefix: Vec<SelectedInstruction>,
}

impl Builder<'_> {
    fn emit(
        &mut self,
        kind: Kind,
        key: Option<RegisterConstraintKey>,
        inputs: &[VirtualRegisterId],
        bits: u16,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        let row = constraint_row(
            self.environment,
            key.ok_or_else(StructuralRewriteError::custody)?,
        )?;
        let instruction = SelectedInstructionId(*self.next);
        *self.next += 1;
        let output = VirtualRegisterId(self.registers.len() as u32);
        let operand = inputs.len();
        self.registers.push(VirtualRegister {
            id: output,
            scalar_type: ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, bits).expect("vector width"),
            ),
            class: row.operands[operand].class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: operand as u16,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let mut operands = inputs.to_vec();
        operands.push(output);
        self.prefix.push(instruction_from_row(
            instruction,
            kind,
            &operands,
            Default::default(),
            row,
        )?);
        Ok(output)
    }

    fn unary(
        &mut self,
        operation: Unary,
        source: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        self.emit(
            Kind::PackedIntegerUnary512 { operation },
            self.keys.packed_copy_512_reg,
            &[source],
            512,
        )
    }

    fn join(
        &mut self,
        halves: [VirtualRegisterId; 2],
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        self.emit(
            Kind::PackedInsertHigh256Of512Reg,
            self.keys.packed_insert_high_256_of_512_reg,
            &halves,
            512,
        )
    }

    fn combine(
        &mut self,
        rows: &mut [SelectedInstruction],
        positions: &[usize],
        operation: Operation,
    ) -> Result<(), StructuralRewriteError> {
        let original = rows[positions[0]].kind;
        let inputs = |operand: usize, first: usize| {
            [first, first + 1].map(|index| {
                let position = positions[index];
                average_inputs(rows, position).map_or_else(
                    || rows[position].operands[operand].virtual_register,
                    |inputs| inputs[operand],
                )
            })
        };
        let join_operand = |builder: &mut Self, operand| {
            if positions.len() == 2 {
                return builder.join(inputs(operand, 0));
            }
            let mut join_pair = |first| {
                builder.emit(
                    Kind::PackedInsertHigh128Of256Reg,
                    builder.keys.packed_insert_high_128_of_256_reg,
                    &inputs(operand, first),
                    256,
                )
            };
            let halves = [join_pair(0)?, join_pair(2)?];
            builder.join(halves)
        };
        let result = match operation {
            Operation::Binary(operation) | Operation::BinaryQuarters(operation) => {
                let left = join_operand(self, 0)?;
                let right = join_operand(self, 1)?;
                let product = self.emit(
                    Kind::PackedIntegerBinary512 { operation },
                    self.keys.packed_add_f32x16,
                    &[left, right],
                    512,
                )?;
                if original == Kind::PackedMulHighRoundScaleI16x16Reg {
                    // PMULHRSW wraps only MIN * MIN. abs(MIN) has its sign bit
                    // set, so subtracting that bit wraps just this result to MAX.
                    let absolute = self.unary(Unary::AbsWord, product)?;
                    let overflow = self.unary(Unary::RightWord(15), absolute)?;
                    self.emit(
                        Kind::PackedIntegerBinary512 {
                            operation: Binary::SubWord,
                        },
                        self.keys.packed_add_f32x16,
                        &[product, overflow],
                        512,
                    )?
                } else {
                    product
                }
            }
            Operation::Unary(operation) | Operation::Quarters(operation) => {
                let source = join_operand(self, 0)?;
                self.unary(operation, source)?
            }
            Operation::Widen => {
                let source = self.emit(
                    Kind::PackedInsertHigh128Of256Reg,
                    self.keys.packed_insert_high_128_of_256_reg,
                    &inputs(0, 0),
                    256,
                )?;
                self.emit(
                    Kind::PackedWidenU8x32ToI16x32Reg,
                    self.keys.packed_widen_u8x32_to_i16x32_reg,
                    &[source],
                    512,
                )?
            }
        };
        let linear_pack = matches!(
            original,
            Kind::PackedPackI32x8ToI16x16Reg | Kind::PackedNarrowI16x16ToU8x32Reg
        );
        let mut half = result;
        for (index, &position) in positions.iter().enumerate() {
            let row = &mut rows[position];
            let output = row
                .vreg_defs()
                .next()
                .ok_or_else(StructuralRewriteError::custody)?;
            let (kind, key) = if positions.len() == 4 {
                if index % 2 == 0 {
                    half = self.emit(
                        Kind::PackedExtract256Of512Reg {
                            high: index == 2,
                            linear_pack: false,
                        },
                        self.keys.packed_extract_256_of_512_reg,
                        &[result],
                        256,
                    )?;
                    (
                        Kind::PackedExtractLow128Of256Reg,
                        self.keys.packed_extract_128_of_256_reg,
                    )
                } else {
                    (
                        Kind::PackedExtractHigh128Of256Reg,
                        self.keys.packed_extract_128_of_256_reg,
                    )
                }
            } else {
                (
                    Kind::PackedExtract256Of512Reg {
                        high: index == 1,
                        linear_pack,
                    },
                    self.keys.packed_extract_256_of_512_reg,
                )
            };
            let constraint = constraint_row(
                self.environment,
                key.ok_or_else(StructuralRewriteError::custody)?,
            )?;
            *row = instruction_from_row(
                row.id,
                kind,
                &[half, output],
                row.provenance.clone(),
                constraint,
            )?;
        }
        Ok(())
    }
}
