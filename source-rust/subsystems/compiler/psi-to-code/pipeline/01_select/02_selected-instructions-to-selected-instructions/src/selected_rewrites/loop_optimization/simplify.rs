// Lightweight candidate-local simplifier for widened and interleaved loop bodies.
//
// Runs strictly inside a single emitted loop body block to clean up local
// artifacts introduced by widening or interleaving:
// 1. Shared base/stride & duplicate broadcast/materialization CSE (`AddressOffset`,
//    `WrappingAddI64Immediate`, `MaterializeI64`, `PackedMaterializeZero*`,
//    `PackedBroadcastGpr256`, `PackedSplatF32x8Reg`).
// 2. Constant displacement folding (`AddressOffset { byte_offset: d1 }` into
//    `PackedLoad{128,256}` / `PackedStore{128,256}`).
// 3. Redundant copy propagation and dead-copy elimination (`CopyI64`,
//    `PackedCopy128Reg`, `PackedCopy256Reg`).

use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlockId, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    VirtualRegisterId,
};

use super::counted_loop::block_index;

/// Counts of candidate-local simplifications applied to a loop body block.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct LoopSimplificationStats {
    pub(crate) folded_shared_addresses: usize,
    pub(crate) eliminated_duplicate_broadcasts: usize,
    pub(crate) folded_displacements: usize,
    pub(crate) eliminated_redundant_copies: usize,
}

#[cfg(test)]
impl LoopSimplificationStats {
    pub(crate) const fn total_changes(self) -> usize {
        self.folded_shared_addresses
            + self.eliminated_duplicate_broadcasts
            + self.folded_displacements
            + self.eliminated_redundant_copies
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CseCategory {
    Address,
    Broadcast,
}

#[derive(Clone)]
struct CseEntry {
    kind: SelectedInstructionKind,
    inputs: Vec<VirtualRegisterId>,
    result: VirtualRegisterId,
}

#[derive(Clone, Copy)]
struct AddressOffsetDef {
    base: VirtualRegisterId,
    byte_offset: u32,
    result: VirtualRegisterId,
}

#[derive(Clone, Copy)]
struct CopyDef {
    source: VirtualRegisterId,
    destination: VirtualRegisterId,
}

/// Simplify a single emitted loop body block in place, preserving all
/// non-empty provenance and never mutating values used outside the block.
pub(crate) fn simplify_loop_body_block(
    function: &mut SelectedFunction,
    block_id: SelectedBlockId,
) -> LoopSimplificationStats {
    let Some(target_index) = block_index(function, block_id) else {
        return LoopSimplificationStats::default();
    };

    // Collect registers referenced anywhere outside `block_id` so we never
    // delete a definition whose value escapes the loop body.
    let mut external_uses: Vec<VirtualRegisterId> = Vec::new();
    for (index, block) in function.blocks.iter().enumerate() {
        if index == target_index {
            continue;
        }
        for instruction in &block.instructions {
            for used in instruction.vreg_uses() {
                if !external_uses.contains(&used) {
                    external_uses.push(used);
                }
            }
        }
        let term = selected_instructions::terminator_instruction(&block.terminator);
        for used in term.vreg_uses() {
            if !external_uses.contains(&used) {
                external_uses.push(used);
            }
        }
    }
    let body_term =
        selected_instructions::terminator_instruction(&function.blocks[target_index].terminator);
    for used in body_term.vreg_uses() {
        if !external_uses.contains(&used) {
            external_uses.push(used);
        }
    }

    let mut stats = LoopSimplificationStats::default();
    let instructions = &mut function.blocks[target_index].instructions;

    let mut cse_table: Vec<CseEntry> = Vec::new();
    let mut address_offsets: Vec<AddressOffsetDef> = Vec::new();
    let mut active_copies: Vec<CopyDef> = Vec::new();
    let mut aliases: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut remove_flags = vec![false; instructions.len()];

    for position in 0..instructions.len() {
        // 1. Rewrite use operands through active copy / CSE aliases.
        for operand in &mut instructions[position].operands {
            if operand.access == RegisterOperandAccess::Use {
                if let Some(replacement) = resolve_alias(&aliases, operand.virtual_register) {
                    operand.virtual_register = replacement;
                } else if let Some(copy_source) = active_copies.iter().rev().find_map(|entry| {
                    (entry.destination == operand.virtual_register).then_some(entry.source)
                }) {
                    operand.virtual_register = copy_source;
                }
            }
        }

        // 2. Fold constant `AddressOffset` into direct packed 128b/256b load/store displacements.
        if try_fold_displacement(&mut instructions[position], &address_offsets) {
            stats.folded_displacements += 1;
        }

        // 3. Check for redundant pure copy (`CopyI64`, `PackedCopy128Reg`, `PackedCopy256Reg`).
        if let Some((source, destination)) = match_simple_copy(&instructions[position]) {
            if source == destination {
                if instructions[position].provenance.work_slice().is_empty() {
                    remove_flags[position] = true;
                    stats.eliminated_redundant_copies += 1;
                }
                continue;
            }
            if !external_uses.contains(&destination)
                && instructions[position].provenance.work_slice().is_empty()
            {
                invalidate_register(
                    destination,
                    &mut cse_table,
                    &mut address_offsets,
                    &mut active_copies,
                    &mut aliases,
                );
                active_copies.push(CopyDef {
                    source,
                    destination,
                });
                remove_flags[position] = true;
                stats.eliminated_redundant_copies += 1;
                continue;
            }
        }

        // 4. Check for duplicate pure address/broadcast producer (CSE).
        if let Some((category, inputs, result)) = match_cse_producer(&instructions[position])
            && !external_uses.contains(&result)
            && instructions[position].provenance.work_slice().is_empty()
        {
            if let Some(existing) = cse_table
                .iter()
                .find(|entry| entry.kind == instructions[position].kind && entry.inputs == inputs)
            {
                let canonical = existing.result;
                invalidate_register(
                    result,
                    &mut cse_table,
                    &mut address_offsets,
                    &mut active_copies,
                    &mut aliases,
                );
                aliases.push((result, canonical));
                remove_flags[position] = true;
                match category {
                    CseCategory::Address => stats.folded_shared_addresses += 1,
                    CseCategory::Broadcast => stats.eliminated_duplicate_broadcasts += 1,
                }
                continue;
            }
            invalidate_register(
                result,
                &mut cse_table,
                &mut address_offsets,
                &mut active_copies,
                &mut aliases,
            );
            cse_table.push(CseEntry {
                kind: instructions[position].kind,
                inputs,
                result,
            });
            if let SelectedInstructionKind::AddressOffset { byte_offset } =
                instructions[position].kind
                && let [base_op, dst_op] = instructions[position].operands.as_slice()
            {
                address_offsets.push(AddressOffsetDef {
                    base: base_op.virtual_register,
                    byte_offset,
                    result: dst_op.virtual_register,
                });
            }
            continue;
        }

        // 5. Invalidate any state killed by definitions in this instruction.
        let defs: Vec<VirtualRegisterId> = instructions[position].vreg_defs().collect();
        for defined in defs {
            invalidate_register(
                defined,
                &mut cse_table,
                &mut address_offsets,
                &mut active_copies,
                &mut aliases,
            );
        }
    }

    if remove_flags.iter().any(|&remove| remove) {
        let mut keep_index = 0usize;
        instructions.retain(|_| {
            let keep = !remove_flags[keep_index];
            keep_index += 1;
            keep
        });
    }

    stats
}

fn resolve_alias(
    aliases: &[(VirtualRegisterId, VirtualRegisterId)],
    register: VirtualRegisterId,
) -> Option<VirtualRegisterId> {
    let mut current = register;
    let mut found = false;
    for _ in 0..8 {
        if let Some(&(_, next)) = aliases.iter().rev().find(|&&(from, _)| from == current) {
            current = next;
            found = true;
        } else {
            break;
        }
    }
    found.then_some(current)
}

fn invalidate_register(
    register: VirtualRegisterId,
    cse_table: &mut Vec<CseEntry>,
    address_offsets: &mut Vec<AddressOffsetDef>,
    active_copies: &mut Vec<CopyDef>,
    aliases: &mut Vec<(VirtualRegisterId, VirtualRegisterId)>,
) {
    cse_table.retain(|entry| entry.result != register && !entry.inputs.contains(&register));
    address_offsets.retain(|entry| entry.result != register && entry.base != register);
    active_copies.retain(|entry| entry.destination != register && entry.source != register);
    aliases.retain(|&(from, to)| from != register && to != register);
}

fn match_simple_copy(
    instruction: &SelectedInstruction,
) -> Option<(VirtualRegisterId, VirtualRegisterId)> {
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
    ) {
        return None;
    }
    let [source, destination] = instruction.operands.as_slice() else {
        return None;
    };
    if source.access == RegisterOperandAccess::Use
        && destination.access == RegisterOperandAccess::Def
    {
        Some((source.virtual_register, destination.virtual_register))
    } else {
        None
    }
}

fn match_cse_producer(
    instruction: &SelectedInstruction,
) -> Option<(CseCategory, Vec<VirtualRegisterId>, VirtualRegisterId)> {
    // Subset classification over the 600+ variant ISA `SelectedInstructionKind` catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let category = match instruction.kind {
        SelectedInstructionKind::AddressOffset { .. }
        | SelectedInstructionKind::WrappingAddI64Immediate { .. } => CseCategory::Address,
        SelectedInstructionKind::MaterializeI64 { .. }
        | SelectedInstructionKind::PackedMaterializeZero
        | SelectedInstructionKind::PackedSseMaterializeZero
        | SelectedInstructionKind::PackedMaterializeZero256
        | SelectedInstructionKind::PackedBroadcastGpr256 { .. }
        | SelectedInstructionKind::PackedSplatF32x8Reg => CseCategory::Broadcast,
        _ => return None,
    };
    let mut inputs = Vec::new();
    let mut result = None;
    for operand in &instruction.operands {
        match operand.access {
            RegisterOperandAccess::Use => inputs.push(operand.virtual_register),
            RegisterOperandAccess::Def => {
                if result.is_some() {
                    return None;
                }
                result = Some(operand.virtual_register);
            }
            RegisterOperandAccess::UseDef => return None,
        }
    }
    let destination = result?;
    // Never CSE self-updating instructions such as `iv = iv + step`.
    if inputs.contains(&destination) {
        return None;
    }
    Some((category, inputs, destination))
}

fn try_fold_displacement(
    instruction: &mut SelectedInstruction,
    address_offsets: &[AddressOffsetDef],
) -> bool {
    // Subset classification over the 600+ variant ISA `SelectedInstructionKind` catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let base_operand_index = match instruction.kind {
        SelectedInstructionKind::PackedLoad128 { .. }
        | SelectedInstructionKind::PackedStore128 { .. }
        | SelectedInstructionKind::PackedLoad256 { .. }
        | SelectedInstructionKind::PackedStore256 { .. } => 0usize,
        _ => return false,
    };
    let Some(base_operand) = instruction.operands.get(base_operand_index) else {
        return false;
    };
    if base_operand.access != RegisterOperandAccess::Use {
        return false;
    }
    let Some(offset_def) = address_offsets
        .iter()
        .rev()
        .find(|entry| entry.result == base_operand.virtual_register)
    else {
        return false;
    };

    // Subset classification over the 600+ variant ISA `SelectedInstructionKind` catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let folded_kind = match instruction.kind {
        SelectedInstructionKind::PackedLoad128 { byte_offset } => {
            let Some(sum) = byte_offset.checked_add(offset_def.byte_offset) else {
                return false;
            };
            SelectedInstructionKind::PackedLoad128 { byte_offset: sum }
        }
        SelectedInstructionKind::PackedStore128 { byte_offset } => {
            let Some(sum) = byte_offset.checked_add(offset_def.byte_offset) else {
                return false;
            };
            SelectedInstructionKind::PackedStore128 { byte_offset: sum }
        }
        SelectedInstructionKind::PackedLoad256 { byte_offset } => {
            let Some(sum) = byte_offset.checked_add(offset_def.byte_offset) else {
                return false;
            };
            SelectedInstructionKind::PackedLoad256 { byte_offset: sum }
        }
        SelectedInstructionKind::PackedStore256 { byte_offset } => {
            let Some(sum) = byte_offset.checked_add(offset_def.byte_offset) else {
                return false;
            };
            SelectedInstructionKind::PackedStore256 { byte_offset: sum }
        }
        _ => return false,
    };
    instruction.kind = folded_kind;
    instruction.operands[base_operand_index].virtual_register = offset_def.base;
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstructionId, SelectedInstructionProvenance, SelectedOperand, SelectedTerminator,
        VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType};
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    fn u64_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn u256_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap())
    }

    fn make_inst(
        id: u32,
        kind: SelectedInstructionKind,
        key: register_model::RegisterConstraintKey,
        registers: &[VirtualRegisterId],
        environment: &register_environment::ValidatedTargetRegisterEnvironment,
    ) -> SelectedInstruction {
        let row = environment.constraint(key).unwrap();
        let operands = row
            .operands
            .iter()
            .zip(registers.iter())
            .enumerate()
            .map(|(index, (row_op, &vreg))| SelectedOperand {
                operand: index as u16,
                virtual_register: vreg,
                access: row_op.access,
                class: row_op.class,
                fixed_view: row_op.fixed_view,
                tied_to: row_op.tied_to,
                early_clobber: row_op.early_clobber,
            })
            .collect();
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn simplifier_folds_shared_addresses_duplicate_broadcasts_displacements_and_copies() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let gpr = environment.constraint(keys.add_i64).unwrap().operands[0].class;
        let vec256 = environment
            .constraint(keys.packed_load_256.unwrap())
            .unwrap()
            .operands[1]
            .class;

        let base = VirtualRegisterId(0);
        let addr_a = VirtualRegisterId(1);
        let addr_b = VirtualRegisterId(2);
        let zero_a = VirtualRegisterId(3);
        let zero_b = VirtualRegisterId(4);
        let loaded = VirtualRegisterId(5);
        let copied = VirtualRegisterId(6);
        let sum = VirtualRegisterId(7);

        let vreg = |id, class, scalar_type| VirtualRegister {
            id,
            class,
            scalar_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };

        let block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                // Duplicate AddressOffset(16) off `base`.
                make_inst(
                    0,
                    SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                    keys.address_offset.expect("address_offset"),
                    &[base, addr_a],
                    &environment,
                ),
                make_inst(
                    1,
                    SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                    keys.address_offset.expect("address_offset"),
                    &[base, addr_b],
                    &environment,
                ),
                // Duplicate zero256 materialization.
                make_inst(
                    2,
                    SelectedInstructionKind::PackedMaterializeZero256,
                    keys.packed_materialize_zero_256.unwrap(),
                    &[zero_a],
                    &environment,
                ),
                make_inst(
                    3,
                    SelectedInstructionKind::PackedMaterializeZero256,
                    keys.packed_materialize_zero_256.unwrap(),
                    &[zero_b],
                    &environment,
                ),
                // Load256 at offset 32 off `addr_b` -> should fold to offset 48 off `base`!
                make_inst(
                    4,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 32 },
                    keys.packed_load_256.unwrap(),
                    &[addr_b, loaded],
                    &environment,
                ),
                // Redundant 256-bit copy `loaded -> copied`.
                make_inst(
                    5,
                    SelectedInstructionKind::PackedCopy256Reg,
                    keys.packed_copy_256_reg.unwrap(),
                    &[loaded, copied],
                    &environment,
                ),
                // Add using `copied` and `zero_b` -> rewritten to `loaded` and `zero_a`.
                make_inst(
                    6,
                    SelectedInstructionKind::PackedAddF32x8Reg,
                    keys.packed_add_f32x8_reg.unwrap(),
                    &[copied, zero_b, sum],
                    &environment,
                ),
                // Store256 at offset 0 off `addr_a` -> should fold to offset 16 off `base`!
                make_inst(
                    7,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    keys.packed_store_256.unwrap(),
                    &[addr_a, sum],
                    &environment,
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: make_inst(
                    8,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    &[],
                    &environment,
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };

        let mut function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    vreg(base, gpr, u64_ty()),
                    vreg(addr_a, gpr, u64_ty()),
                    vreg(addr_b, gpr, u64_ty()),
                    vreg(zero_a, vec256, u256_ty()),
                    vreg(zero_b, vec256, u256_ty()),
                    vreg(loaded, vec256, u256_ty()),
                    vreg(copied, vec256, u256_ty()),
                    vreg(sum, vec256, u256_ty()),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![block]),
        };

        let stats = simplify_loop_body_block(&mut function, SelectedBlockId(0));
        assert_eq!(stats.folded_shared_addresses, 1);
        assert_eq!(stats.eliminated_duplicate_broadcasts, 1);
        assert_eq!(stats.folded_displacements, 2);
        assert_eq!(stats.eliminated_redundant_copies, 1);
        assert_eq!(stats.total_changes(), 5);

        let body = &function.blocks[0].instructions;
        assert!(body.iter().any(|inst| {
            inst.kind == SelectedInstructionKind::PackedLoad256 { byte_offset: 48 }
                && inst.operands[0].virtual_register == base
        }));
        assert!(body.iter().any(|inst| {
            inst.kind == SelectedInstructionKind::PackedStore256 { byte_offset: 16 }
                && inst.operands[0].virtual_register == base
        }));
        assert!(body.iter().any(|inst| {
            inst.kind == SelectedInstructionKind::PackedAddF32x8Reg
                && inst.operands[0].virtual_register == loaded
                && inst.operands[1].virtual_register == zero_a
        }));
    }
}
