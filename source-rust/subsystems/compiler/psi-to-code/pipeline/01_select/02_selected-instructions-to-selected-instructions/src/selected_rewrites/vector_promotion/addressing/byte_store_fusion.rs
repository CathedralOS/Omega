//! A word emitted most-significant byte first is one byte reversal and one
//! unaligned store on hosted AArch64. Match after address folding, when the
//! first byte may use [base,index] and its siblings [base+index,offset].
//!
//! Each original write keeps its sequence or backing-span access and accepted
//! bounds fact. Only the physical instruction changes. No gaps, speculative bytes,
//! intervening observations or changes to control flow are allowed.

// Fuses contiguous big-endian 4-byte or 8-byte scalar byte-store sequences on hosted
// AArch64 into a single `SwapBytesU32`/`SwapBytesU64` followed by one word store.

use super::*;
use selected_instructions::compaction::OriginInstructionIndex;
use selected_instructions::{
    SelectedInstructionKind as Kind, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
};

// One extraction, descriptor read, index adjustment and store per byte.
const WINDOW: usize = 32;

fn byte_store(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Store { byte_size: 1, .. }
            | Kind::StoreIndexed {
                byte_size: 1,
                byte_offset: 0,
                scale: 1
            }
    )
}

fn definition(
    rows: &[SelectedInstruction],
    register: VirtualRegisterId,
) -> Option<&SelectedInstruction> {
    rows.iter().rev().take(WINDOW).find(|row| {
        row.operands
            .iter()
            .any(|operand| operand.access.writes() && operand.virtual_register == register)
    })
}

fn extraction(
    rows: &[SelectedInstruction],
    register: VirtualRegisterId,
) -> Option<(VirtualRegisterId, u8)> {
    let row = definition(rows, register)?;
    let [input, _] = row.operands.as_slice() else {
        return None;
    };
    #[allow(clippy::wildcard_enum_match_arm)] // A byte store discards all bits above bit seven.
    let shift = match row.kind {
        Kind::ExtractBitsU64 { shift, width: 8 } | Kind::ShiftRightU64Immediate { shift } => shift,
        Kind::ZeroExtendU8
        | Kind::BitwiseAndI64Mask { width: 8 }
        | Kind::BitwiseAndI64Immediate { mask: 255 } => 0,
        _ => return None,
    };
    Some((input.virtual_register, shift))
}

fn immediate_offset(
    rows: &[SelectedInstruction],
    index: VirtualRegisterId,
    original: VirtualRegisterId,
    offset: u32,
) -> bool {
    let Some(row) = definition(rows, index) else {
        return false;
    };
    if !matches!(row.operands.as_slice(), [source, _] if source.virtual_register == original) {
        return false;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only additions of a known byte displacement qualify.
    match row.kind {
        Kind::WrappingAddI64Immediate { offset: delta } => u32::try_from(delta) == Ok(offset),
        Kind::ExactAddI64Immediate { immediate, .. } => {
            integer_value_to_u64(immediate.into_integer_value()) == Some(u64::from(offset))
        }
        Kind::AddressOffset { byte_offset } => byte_offset == offset,
        _ => false,
    }
}

#[derive(Clone, Copy)]
struct Destination {
    base: VirtualRegisterId,
    index: Option<VirtualRegisterId>,
    offset: u32,
}

impl Destination {
    fn of(store: &SelectedInstruction) -> Option<(Self, VirtualRegisterId)> {
        let (base, index, offset, value) = match (store.kind, store.operands.as_slice()) {
            (
                Kind::Store {
                    byte_size: 1,
                    byte_offset,
                },
                [base, value],
            ) => (base, None, byte_offset, value),
            (
                Kind::StoreIndexed {
                    byte_size: 1,
                    byte_offset: 0,
                    scale: 1,
                },
                [base, index, value],
            ) => (base, Some(index.virtual_register), 0, value),
            _ => return None,
        };
        Some((
            Self {
                base: base.virtual_register,
                index,
                offset,
            },
            value.virtual_register,
        ))
    }

    fn matches_lane(
        self,
        rows: &[SelectedInstruction],
        other: Self,
        lane: u32,
        descriptor: Option<Kind>,
        after_first_store: usize,
    ) -> bool {
        let Some(index) = self.index else {
            return other.index.is_none()
                && self.base == other.base
                && self.offset.checked_add(lane) == Some(other.offset);
        };
        if let Some(other_index) = other.index {
            let same_base = self.base == other.base
                || descriptor.is_some_and(|load| {
                    // Only this suffix has been checked for intervening slot writes.
                    definition(&rows[after_first_store..], other.base)
                        .is_some_and(|row| row.kind == load)
                });
            return same_base && immediate_offset(rows, other_index, index, lane);
        }
        other.offset == lane
            && definition(rows, other.base).is_some_and(|row| {
                matches!(row.kind, Kind::WrappingAddI64 | Kind::ByteViewAddress)
                    && matches!(row.operands.as_slice(), [left, right, _]
                    if (left.virtual_register, right.virtual_register) == (self.base, index)
                        || (right.virtual_register, left.virtual_register) == (self.base, index))
            })
    }
}

struct WordStore {
    word: VirtualRegisterId,
    width: u8,
    stores: [usize; 8],
}

struct Facts<'input> {
    accesses: Vec<&'input SelectedMemoryAccess>,
    origins: OriginInstructionIndex,
    multiple_definitions: VregSet,
}

#[derive(PartialEq, Eq)]
struct WriteTarget {
    place: semantic_vocabulary::PlaceId,
    byte_count: u32,
    inline_site: Option<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )>,
}

impl Facts<'_> {
    fn write(&self, store: &SelectedInstruction) -> Option<WriteTarget> {
        let start = self
            .accesses
            .partition_point(|access| access.instruction < store.id);
        let access = self.accesses.get(start)?;
        let SelectedMemoryAccessOrigin::Operation(operation) = access.origin else {
            return None;
        };
        // A borrowed subview records its backing root and dynamic extent.
        // The selected store supplies the physical width in both forms.
        // Each store can measure length afresh. Preserve each length and fact
        // independently and establish adjacency from the actual addresses.
        (access.instruction == store.id
            && self
                .accesses
                .get(start + 1)
                .is_none_or(|next| next.instruction != store.id)
            && access.byte_offset == 0
            && matches!(
                (access.role, access.byte_count),
                (SelectedMemoryAccessRole::WriteByteSequence { .. }, 1)
                    | (SelectedMemoryAccessRole::WriteByteSpan { .. }, 0)
            )
            && store.provenance.operations_slice().contains(&operation)
            && !self.origins.has_any(store.id))
        .then_some(WriteTarget {
            place: access.place,
            byte_count: access.byte_count,
            inline_site: store
                .provenance
                .inlined_machine()
                .map(|machine| (machine, operation)),
        })
    }

    fn match_word(&self, rows: &[SelectedInstruction], start: usize) -> Option<WordStore> {
        let first = &rows[start];
        let (destination, high_byte) = Destination::of(first)?;
        let (word, shift) = extraction(&rows[..start], high_byte)?;
        let width = match shift {
            56 => 8,
            24 => 4,
            _ => return None,
        };
        // All extractions can precede the first store. The original word must
        // still denote their input when the reversal replaces that store.
        if self.multiple_definitions.contains(&word)
            || !destination.offset.is_multiple_of(u32::from(width))
        {
            return None;
        }
        let target = self.write(first)?;
        // A byte write through a block's view mutates its backing, never the
        // compiler-private slot holding that view's pointer and length.
        let descriptor = definition(&rows[start.saturating_sub(1)..start], destination.base)
            .map(|row| row.kind)
            .filter(|kind| {
                matches!(
                    kind,
                    Kind::Load64Frame {
                        slot,
                        byte_offset: 0,
                    } if matches!(slot.expand(), FrameStorageSlotId::Local(LocalStorageSlotId::StructuralBlockParameter { .. }))
                )
            });
        let mut stores = [start; 8];
        let mut lane = 0u8;
        for (position, row) in rows.iter().enumerate().skip(start).take(WINDOW) {
            if !row.provenance.edges_slice().is_empty()
                || !row.implicit_defs.is_empty()
                // A frame load reads SP. It stays in place until ordinary
                // dead-code elimination proves its loaded pointer unused.
                || (!row.implicit_uses.is_empty() && Some(row.kind) != descriptor)
                || !row.clobbers.is_empty()
                || row.operands.iter().any(|operand| {
                    operand.fixed_view.is_some()
                        || operand.tied_to.is_some()
                        || operand.early_clobber
                        || self
                            .multiple_definitions
                            .contains(&operand.virtual_register)
                })
            {
                return None;
            }
            if !byte_store(row.kind) {
                if row.provenance.has_any_obligations()
                    || row.kind.effect().may_trap
                    || (!matches!(
                        row.kind,
                        Kind::ExtractBitsU64 { .. }
                            | Kind::ShiftRightU64Immediate { .. }
                            | Kind::ZeroExtendU8
                            | Kind::BitwiseAndI64Mask { .. }
                            | Kind::BitwiseAndI64Immediate { .. }
                            | Kind::ExactAddI64Immediate { .. }
                            | Kind::WrappingAddI64Immediate { .. }
                            | Kind::AddressOffset { .. }
                    ) && Some(row.kind) != descriptor)
                {
                    return None;
                }
                continue;
            }
            let (address, byte) = Destination::of(row)?;
            let expected_shift = shift - lane * 8;
            if self.write(row)? != target
                || (lane != 0
                    && !destination.matches_lane(
                        &rows[..position],
                        address,
                        u32::from(lane),
                        descriptor,
                        start + 1,
                    ))
                || (!(expected_shift == 0 && byte == word)
                    && extraction(&rows[..position], byte) != Some((word, expected_shift)))
            {
                return None;
            }
            stores[usize::from(lane)] = position;
            lane += 1;
            if lane == width {
                let last_index = stores[usize::from(width) - 1];
                let mut merged_prov = rows[last_index].provenance.clone();
                for &store_idx in &stores[..usize::from(width) - 1] {
                    if (!rows[store_idx].provenance.work_slice().is_empty()
                        || rows[store_idx].provenance.has_any_obligations())
                        && (store_idx + 1..last_index).any(|between_index| {
                            !stores[..usize::from(width)].contains(&between_index)
                                && (!rows[between_index].provenance.work_slice().is_empty()
                                    || rows[between_index].provenance.has_any_obligations()
                                    || rows[between_index].kind.is_call_or_barrier()
                                    || rows[between_index].kind.effect().may_trap)
                        })
                    {
                        return None;
                    }
                    cleanup::merge_provenance_into(
                        &mut merged_prov,
                        rows[store_idx].provenance.clone(),
                    );
                }
                if !merged_prov.work_settles_only_claimed_sites() {
                    return None;
                }
                return Some(WordStore {
                    word,
                    width,
                    stores,
                });
            }
        }
        None
    }
}

#[cfg(test)]
pub(super) fn fuse(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    fuse_with_scratch(function, environment, keys, &mut BaselineScratch::default())
}

pub(super) fn fuse_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    scratch: &mut BaselineScratch,
) -> bool {
    if environment.target().architecture != target::Architecture::Aarch64
        || !target::NativeTarget::hosted_targets().contains(&environment.target())
        || !function.normalized_foreign_calls.is_empty()
        || !function.blocks.iter().any(|block| {
            block
                .instructions
                .iter()
                .filter(|row| byte_store(row.kind))
                .nth(3)
                .is_some()
        })
    {
        return false;
    }
    let Some(reverse) = environment.constraint(keys.copy_i64) else {
        return false;
    };
    let mut accesses: Vec<_> = function.memory_accesses.iter().collect();
    if !accesses.is_sorted_by_key(|access| access.instruction) {
        accesses.sort_unstable_by_key(|access| access.instruction);
    }
    let facts = Facts {
        accesses,
        origins: OriginInstructionIndex::from_function(function),
        multiple_definitions: collect_multi_def_vregs(function),
    };
    let (_, settled) = cleanup::collect_settled_blocks(function);
    let mut plans = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        if settled.contains(block.id.0) {
            continue;
        }
        let mut start = 0;
        while start < block.instructions.len() {
            if byte_store(block.instructions[start].kind)
                && let Some(plan) = facts.match_word(&block.instructions, start)
            {
                start = plan.stores[usize::from(plan.width) - 1] + 1;
                plans.push((block_index, plan));
            } else {
                start += 1;
            }
        }
    }
    if plans.is_empty() {
        return false;
    }
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|virtual_register| virtual_register.id.0)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1));
    let mut remap = selected_instructions::scratch::StampMap::new();
    for (block_index, plan) in plans {
        let stores = &plan.stores[..usize::from(plan.width)];
        let first = stores[0];
        let last = stores[stores.len() - 1];
        let Some(next_after) = next_vreg_id.checked_add(1) else {
            continue;
        };
        let Ok(integer) = IntegerType::new(IntegerSign::Unsigned, u16::from(plan.width) * 8) else {
            continue;
        };
        let result = VirtualRegisterId(next_vreg_id);
        next_vreg_id = next_after;
        let mut store = function.blocks[block_index].instructions[first].clone();
        let reverse_id = store.id;
        let (Kind::Store { byte_size, .. } | Kind::StoreIndexed { byte_size, .. }) =
            &mut store.kind
        else {
            continue;
        };
        let Some(payload) = store.operands.last_mut() else {
            continue;
        };
        *byte_size = plan.width;
        payload.virtual_register = result;
        function.virtual_registers.push(VirtualRegister {
            id: result,
            scalar_type: ScalarType::Integer(integer),
            class: reverse.operands[1].class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: reverse_id,
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let rows = &mut function.blocks[block_index].instructions;
        store.id = rows[last].id;
        store.provenance = std::mem::take(&mut rows[last].provenance);
        for &index in stores[..stores.len() - 1].iter().rev() {
            remap.insert(rows[index].id.0, store.id);
            cleanup::merge_provenance_into(
                &mut store.provenance,
                std::mem::take(&mut rows[index].provenance),
            );
        }
        rows[first] = SelectedInstruction {
            id: reverse_id,
            kind: if plan.width == 8 {
                Kind::SwapBytesU64
            } else {
                Kind::SwapBytesU32
            },
            constraint: keys.copy_i64,
            operands: make_operands(reverse, &[plan.word, result]).into(),
            implicit_uses: (reverse.implicit_uses.as_slice()).into(),
            implicit_defs: (reverse.implicit_defs.as_slice()).into(),
            clobbers: (reverse.clobbers.as_slice()).into(),
            provenance: Default::default(),
        };
        rows[last] = store;
    }
    for access in &mut function.memory_accesses {
        if let Some(&store) = remap.get(access.instruction.0) {
            access.instruction = store;
        }
    }
    for block in &mut function.blocks {
        block
            .instructions
            .retain(|row| !byte_store(row.kind) || !remap.contains_key(row.id.0));
    }
    scratch.run_dce(function);
    reconcile_memory_accesses_with(function, |_| None, |_| false);
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
        SelectedInstructionProvenance, SelectedMemoryAccessRole, SelectedOperand,
        SelectedTerminator, VirtualRegister,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ObligationId, OperationId, PlaceId,
        ValueId,
    };
    use target::NativeTarget;

    #[test]
    fn fuse_guards_sunk_store_obligations_and_early_clobber() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let integer_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let store_key = keys.store.unwrap();
        let op_id = OperationId::new(1).unwrap();
        let work_op_id = OperationId::new(2).unwrap();
        let place_id = PlaceId::new(1).unwrap();

        let mk_op = |operand, reg, access, early_clobber| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber,
        };
        let mk_inst = |id, kind, constraint, operands, provenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance,
        };

        let build = |store0_obl: bool, mid_work: bool, early_clobber_store: bool| {
            let mut store0_prov = SelectedInstructionProvenance::default();
            store0_prov.extend_operations([op_id]);
            if store0_obl {
                store0_prov.push_obligation(ObligationId::new(1).unwrap());
            }
            let mut store_prov = SelectedInstructionProvenance::default();
            store_prov.extend_operations([op_id]);

            let mut mid_prov = SelectedInstructionProvenance::default();
            if mid_work {
                mid_prov.extend_operations([work_op_id]);
                mid_prov.push_work(WorkSettlement {
                    site: PsiProvenance::Operation(work_op_id),
                    units: 1,
                });
            }

            let entry_vreg = |id: u32| VirtualRegister {
                id: VirtualRegisterId(id),
                class: gpr,
                scalar_type: integer_type,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                    parameter_index: id as usize,
                },
                definition_site: None,
                entry_fixed_view: None,
            };
            let scratch_vreg = |id: u32, inst: u32| VirtualRegister {
                id: VirtualRegisterId(id),
                class: gpr,
                scalar_type: integer_type,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(inst),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            };

            let access = |inst_id: u32| SelectedMemoryAccess {
                instruction: SelectedInstructionId(inst_id),
                origin: SelectedMemoryAccessOrigin::Operation(op_id),
                place: place_id,
                byte_offset: 0,
                byte_count: 1,
                role: SelectedMemoryAccessRole::WriteByteSequence {
                    index: ValueId::new(1).unwrap(),
                    value: ValueId::new(2).unwrap(),
                    length: ValueId::new(3).unwrap(),
                    obligation: ObligationId::new(1).unwrap(),
                    accepted_fact:
                        optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
                            b"byte_store_fusion_test",
                        ),
                },
            };

            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    payloads: Default::default(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![access(2), access(4), access(6), access(8)],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        entry_vreg(0),
                        entry_vreg(1),
                        scratch_vreg(10, 1),
                        scratch_vreg(11, 3),
                        scratch_vreg(12, 5),
                        scratch_vreg(13, 7),
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        mk_inst(
                            1,
                            Kind::ShiftRightU64Immediate { shift: 24 },
                            keys.copy_i64,
                            vec![
                                mk_op(0, 1, RegisterOperandAccess::Use, false),
                                mk_op(1, 10, RegisterOperandAccess::Def, false),
                            ]
                            .into(),
                            SelectedInstructionProvenance::default(),
                        ),
                        mk_inst(
                            2,
                            Kind::Store {
                                byte_offset: 0,
                                byte_size: 1,
                            },
                            store_key,
                            vec![
                                mk_op(0, 0, RegisterOperandAccess::Use, false),
                                mk_op(1, 10, RegisterOperandAccess::Use, early_clobber_store),
                            ]
                            .into(),
                            store0_prov,
                        ),
                        mk_inst(
                            3,
                            Kind::ShiftRightU64Immediate { shift: 16 },
                            keys.copy_i64,
                            vec![
                                mk_op(0, 1, RegisterOperandAccess::Use, false),
                                mk_op(1, 11, RegisterOperandAccess::Def, false),
                            ]
                            .into(),
                            mid_prov,
                        ),
                        mk_inst(
                            4,
                            Kind::Store {
                                byte_offset: 1,
                                byte_size: 1,
                            },
                            store_key,
                            vec![
                                mk_op(0, 0, RegisterOperandAccess::Use, false),
                                mk_op(1, 11, RegisterOperandAccess::Use, false),
                            ]
                            .into(),
                            store_prov.clone(),
                        ),
                        mk_inst(
                            5,
                            Kind::ShiftRightU64Immediate { shift: 8 },
                            keys.copy_i64,
                            vec![
                                mk_op(0, 1, RegisterOperandAccess::Use, false),
                                mk_op(1, 12, RegisterOperandAccess::Def, false),
                            ]
                            .into(),
                            SelectedInstructionProvenance::default(),
                        ),
                        mk_inst(
                            6,
                            Kind::Store {
                                byte_offset: 2,
                                byte_size: 1,
                            },
                            store_key,
                            vec![
                                mk_op(0, 0, RegisterOperandAccess::Use, false),
                                mk_op(1, 12, RegisterOperandAccess::Use, false),
                            ]
                            .into(),
                            store_prov.clone(),
                        ),
                        mk_inst(
                            7,
                            Kind::ZeroExtendU8,
                            keys.copy_i64,
                            vec![
                                mk_op(0, 1, RegisterOperandAccess::Use, false),
                                mk_op(1, 13, RegisterOperandAccess::Def, false),
                            ]
                            .into(),
                            SelectedInstructionProvenance::default(),
                        ),
                        mk_inst(
                            8,
                            Kind::Store {
                                byte_offset: 3,
                                byte_size: 1,
                            },
                            store_key,
                            vec![
                                mk_op(0, 0, RegisterOperandAccess::Use, false),
                                mk_op(1, 13, RegisterOperandAccess::Use, false),
                            ]
                            .into(),
                            store_prov,
                        ),
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            99,
                            Kind::ReturnUnit,
                            keys.return_unit,
                            vec![].into(),
                            SelectedInstructionProvenance::default(),
                        ),
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            }
        };

        // Positive twin: clean 4-byte big-endian sequence fuses into SwapBytesU32 + Store(4).
        let mut clean = build(false, false, false);
        assert!(fuse(&mut clean, &env, &keys));
        assert!(
            clean.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == Kind::SwapBytesU32)
        );
        assert!(clean.blocks[0].instructions.iter().any(|inst| {
            inst.kind
                == Kind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                }
        }));

        // Negative twin 1: sinking an obligation-bearing byte store across intervening work is rejected.
        let mut obl_crosses_work = build(true, true, false);
        assert!(
            !fuse(&mut obl_crosses_work, &env, &keys),
            "must not sink obligation-bearing byte store past intervening provenance.work"
        );

        // Negative twin 2: early-clobber byte store operand is rejected.
        let mut ec = build(false, false, true);
        assert!(
            !fuse(&mut ec, &env, &keys),
            "must not fuse byte store carrying an early_clobber operand"
        );
    }
}
