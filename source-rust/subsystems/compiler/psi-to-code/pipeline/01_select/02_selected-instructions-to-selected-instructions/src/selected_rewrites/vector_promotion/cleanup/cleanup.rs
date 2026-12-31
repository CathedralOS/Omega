// Post-promotion cleanup driver and shared helpers for selected functions. We own the
// core CFG/dataflow cleanup passes — boolean-branch fusion (`fold_boolean_branches`),
// backward byte-level dead local store elimination (`eliminate_dead_local_stores_cfg`),
// dead entry zero-init removal (`eliminate_entry_block_dead_zero_init`), and fixed-point
// copy propagation + load CSE + dead-instruction/edge-binding removal (`dce_and_copy_prop`) —
// and re-export the specialized peephole and constant-folding passes from `cleanup_passes.rs`
// and `scalar_immediates.rs`. We also host the shared virtual-register use counters,
// provenance merging helpers, memory-access reconciliation, and symbolic byte matchers
// that those sibling passes call.
//
// We never drop semantic provenance or break foreign-call and boundary-settlement contracts:
// blocks referenced by `boundary_settlements` are shielded from instruction reindexing,
// foreign-call argument/return transport instructions and obligation-bearing reads stay
// anchored, deleted or fused instructions merge their `SelectedInstructionProvenance` into
// a surviving instruction or the block terminator, and `memory_accesses` are reconciled
// against surviving instruction IDs after every deletion pass.

#[cfg(test)]
pub(crate) use super::cleanup_passes::fold_constant_branches;
#[cfg(test)]
pub(super) use super::cleanup_passes::forward_split_store32_to_load64;
pub(crate) use super::cleanup_passes::{ConstBranchScratch, fold_constant_branches_with_scratch};
pub(super) use super::cleanup_passes::{
    SplitStoreScratch, SplitStoreTarget, WidthFoldScratch, elide_x86_mul_high_round_scale_clamp,
    eliminate_redundant_extensions, fuse_compare_zero_branches, fuse_packed_reg_ops,
    fuse_rotate_right_in_place, pair_aarch64_packed_128_frame_transfers, published_byte_literal,
    split_x86_tbl_u8x16,
};
pub(super) use super::scalar_immediates::ScalarImmScratch;
#[cfg(test)]
pub(super) use super::scalar_immediates::fold_scalar_immediates;
use super::strength_reduce::{flags_dead_into_successors, spill_register_of_memory_access};
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

mod analysis;
mod boolean_branches;
#[path = "dce_and_copy_prop.rs"]
mod dce;

#[cfg(test)]
pub(super) use analysis::dead_local_stores::eliminate_dead_local_stores_cfg;
use analysis::dead_local_stores::eliminate_entry_block_dead_zero_init;
use analysis::dead_local_stores::{DseFacts, DseScratch, collect_const_u64_into};
use analysis::liveness::{
    build_predecessor_csr_into, solve_dead_store_liveness_worklist,
    solve_protected_liveness_worklist,
};
pub(super) use analysis::provenance::*;
#[cfg(test)]
pub(super) use boolean_branches::fold_boolean_branches;
pub(super) use boolean_branches::{
    BooleanBranchFacts, BooleanBranchScratch, fold_boolean_branches_with_scratch,
};
#[cfg(test)]
pub(super) use dce::dce_and_copy_prop;
pub(super) use dce::{DceInputs, DceScratch};

pub(super) fn collect_vreg_use_counts_into(
    function: &SelectedFunction,
    counts: &mut StampMap<usize>,
) {
    collect_vreg_uses(function, counts, None);
}

pub(super) fn collect_vreg_uses(
    function: &SelectedFunction,
    counts: &mut StampMap<usize>,
    origins: Option<&mut selected_instructions::compaction::OriginInstructionIndex>,
) {
    collect_spill_uses(function, counts, |_, _| {});
    let count_use = |register: VirtualRegisterId, reference| {
        if counts_as_use(reference) {
            *counts.get_or_insert_with(register.0, || 0) += 1;
        }
    };
    if let Some(index) = origins {
        index.rebuild_with(function, count_use);
    } else {
        selected_instructions::compaction::register_references(function, count_use);
    }
}

fn collect_spill_uses(
    function: &SelectedFunction,
    counts: &mut StampMap<usize>,
    mut visit_register: impl FnMut(usize, &VirtualRegister),
) {
    counts.clear();
    counts.prepare_len(function.virtual_registers.len());
    for (position, reg) in function.virtual_registers.iter().enumerate() {
        visit_register(position, reg);
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            *counts.get_or_insert_with(register.0, || 0) += 1;
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            *counts.get_or_insert_with(register.0, || 0) += 1;
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            *counts.get_or_insert_with(register.0, || 0) += 1;
        }
    }
}

#[inline]
fn counts_as_use(reference: selected_instructions::compaction::RegisterReference) -> bool {
    use selected_instructions::compaction::RegisterReference;
    match reference {
        RegisterReference::Instruction(access) => access.reads(),
        RegisterReference::Terminator(_) => true,
        RegisterReference::Edge(role) => {
            !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
        }
    }
}

pub(super) fn collect_vreg_use_counts(function: &SelectedFunction) -> StampMap<usize> {
    let mut counts = StampMap::new();
    collect_vreg_use_counts_into(function, &mut counts);
    counts
}

pub(super) fn term_prov_mut(term: &mut SelectedTerminator) -> &mut SelectedInstructionProvenance {
    match term {
        SelectedTerminator::EliminateEmpty { instruction, .. }
        | SelectedTerminator::InvokeNoNormal { instruction, .. }
        | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
        | SelectedTerminator::OperationTrap { instruction, .. }
        | SelectedTerminator::Crash { instruction, .. }
        | SelectedTerminator::PrivilegeExit { instruction, .. }
        | SelectedTerminator::HostedExitProcess { instruction, .. }
        | SelectedTerminator::Jump { instruction, .. }
        | SelectedTerminator::ConditionalBranch { instruction, .. }
        | SelectedTerminator::ConditionalBranchZero { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { instruction, .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { instruction, .. }
        | SelectedTerminator::Return { instruction, .. }
        | SelectedTerminator::TailCall { instruction, .. } => &mut instruction.provenance,
    }
}

pub(super) fn collect_settled_blocks(function: &SelectedFunction) -> (bool, StampSet) {
    let mut settled_blocks = StampSet::new();
    let has_settlements = collect_settled_blocks_into(function, &mut settled_blocks);
    (has_settlements, settled_blocks)
}

pub(super) fn collect_settled_blocks_into(
    function: &SelectedFunction,
    settled_blocks: &mut StampSet,
) -> bool {
    settled_blocks.clear();
    let has_settlements = !function.boundary_settlements.is_empty();
    if has_settlements {
        for settlement in &function.boundary_settlements {
            settled_blocks.insert(settlement.block.0);
        }
    }
    has_settlements
}

/// Collect every `OperationId` pinned by a `NormalizedForeignCall` in
/// `function`: the foreign call's own operations (argument setup, stack
/// restore, and result normalization) plus each scalar argument's
/// `defining_operation` whose exact producer Stage 03 (`foreign_call_plans`)
/// validates.
pub(crate) fn collect_protected_foreign_ops(
    function: &SelectedFunction,
) -> Vec<semantic_vocabulary::OperationId> {
    let mut ops = Vec::new();
    collect_protected_foreign_ops_into(function, &mut ops);
    ops
}

pub(crate) fn collect_protected_foreign_ops_into(
    function: &SelectedFunction,
    operations: &mut Vec<semantic_vocabulary::OperationId>,
) {
    use target_vocabulary::TargetUnitScalarArgumentSource as Src;

    operations.clear();
    operations.extend(
        function
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .filter(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            })
            .flat_map(|inst| inst.provenance.operations_slice().iter().copied()),
    );
    for record in &function.normalized_foreign_calls {
        if let Some(operation) = record.invocation_site.operation() {
            operations.push(operation);
        }
        for argument in record.call.scalar_arguments.iter() {
            let defining_operation = match argument.source {
                Src::Home(home) => Some(home.defining_operation),
                Src::IntegerImmediate {
                    defining_operation, ..
                }
                | Src::BooleanImmediate {
                    defining_operation, ..
                }
                | Src::IeeeFloatImmediate {
                    defining_operation, ..
                } => Some(defining_operation),
                Src::BlockParameter(_) | Src::Parameter { .. } => None,
            };
            if let Some(operation) = defining_operation {
                operations.push(operation);
            }
        }
    }
    if operations.len() > 1 && !operations.is_sorted() {
        operations.sort_unstable();
    }
    operations.dedup();
}

pub(crate) fn has_protected_foreign_op(
    instruction: &SelectedInstruction,
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    !protected_foreign_ops.is_empty()
        && instruction
            .provenance
            .operations_slice()
            .iter()
            .any(|operation| protected_foreign_ops.binary_search(operation).is_ok())
}

pub(crate) fn is_protected_foreign_instruction(
    instruction: &SelectedInstruction,
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
    protected_foreign_return_insts: &[SelectedInstructionId],
) -> bool {
    has_protected_foreign_op(instruction, protected_foreign_ops)
        || (!protected_foreign_return_insts.is_empty()
            && protected_foreign_return_insts
                .binary_search(&instruction.id)
                .is_ok())
}

/// Collect sorted, deduplicated instruction IDs belonging to every normalized
/// foreign call's return-transport sequence (`call_position..=normalization_position`),
/// including any `follow_copies` `CopyI64` instructions whose `provenance.operations`
/// may be empty.
pub(crate) fn collect_protected_foreign_return_transport_inst_ids(
    function: &SelectedFunction,
) -> Vec<SelectedInstructionId> {
    let mut ids = Vec::new();
    collect_foreign_transport_into(function, &mut ids);
    ids
}

pub(super) fn collect_foreign_transport_into(
    function: &SelectedFunction,
    ids: &mut Vec<SelectedInstructionId>,
) {
    ids.clear();
    for record in &function.normalized_foreign_calls {
        ids.push(record.instruction);
        let Some(block_index) = function.blocks.instruction_block(record.instruction) else {
            continue;
        };
        let block = &function.blocks[block_index];
        if let Some(transport) =
            selected_instructions::calls::normalized_foreign::return_transport::resolve(
                function, block, record,
            )
        {
            let end = transport
                .normalization_position
                .min(block.instructions.len().saturating_sub(1));
            for instruction in &block.instructions[transport.call_position..=end] {
                ids.push(instruction.id);
            }
        }
    }
    ids.sort_unstable();
    ids.dedup();
}

#[cfg(test)]
fn collect_used_vregs_into(function: &SelectedFunction, used: &mut StampSet) {
    collect_storage_uses(function, used);
    for block in &function.blocks {
        collect_block_uses(block, used);
    }
}

pub(super) fn collect_storage_uses(function: &SelectedFunction, used: &mut StampSet) {
    used.clear();
    used.prepare_len(function.virtual_registers.len());
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            used.insert(register.0);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            used.insert(register.0);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            used.insert(register.0);
        }
    }
}

#[cfg(test)]
fn collect_block_uses(block: &selected_instructions::SelectedBlock, used: &mut StampSet) {
    for inst in &block.instructions {
        for operand in &inst.operands {
            if matches!(
                operand.access,
                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
            ) {
                used.insert(operand.virtual_register.0);
            }
        }
    }
    collect_terminator_uses(block, used);
}

pub(super) fn collect_terminator_uses(block: &SelectedBlock, used: &mut StampSet) {
    let term = terminator_instruction(&block.terminator);
    for operand in &term.operands {
        used.insert(operand.virtual_register.0);
    }
    for succ in terminator_successors(&block.terminator) {
        successor_registers(succ, |role, register| {
            if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                used.insert(register.0);
            }
        });
    }
}

#[cfg(test)]
pub(super) fn collect_used_vregs(function: &SelectedFunction) -> StampSet {
    let mut used = StampSet::new();
    collect_used_vregs_into(function, &mut used);
    used
}

/// Reusable per-worker scratch buffers for `reconcile_memory_accesses_with_scratch`.
#[derive(Default)]
pub(super) struct ReconcileScratch {
    expanded: Vec<selected_instructions::SelectedMemoryAccess>,
    surviving_insts: StampSet,
}

pub(super) fn reconcile_memory_accesses_with<'a>(
    function: &mut SelectedFunction,
    get_remap: impl Fn(SelectedInstructionId) -> Option<&'a [(bool, SelectedInstructionId)]>,
    is_deleted: impl Fn(SelectedInstructionId) -> bool,
) {
    let mut scratch = ReconcileScratch::default();
    reconcile_memory_accesses_with_scratch(function, get_remap, is_deleted, &mut scratch);
}

pub(super) fn reconcile_memory_accesses_with_scratch<'a>(
    function: &mut SelectedFunction,
    get_remap: impl Fn(SelectedInstructionId) -> Option<&'a [(bool, SelectedInstructionId)]>,
    is_deleted: impl Fn(SelectedInstructionId) -> bool,
    scratch: &mut ReconcileScratch,
) {
    if function.memory_accesses.is_empty() {
        return;
    }
    let expanded = &mut scratch.expanded;
    expanded.clear();
    expanded.reserve(function.memory_accesses.len());
    for access in function.memory_accesses.drain(..) {
        if is_deleted(access.instruction) {
            continue;
        }
        if let Some(targets) = get_remap(access.instruction) {
            let is_write = matches!(
                access.role,
                SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::WriteLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
            );
            let mut assigned = false;
            for &(target_is_read, new_id) in targets {
                if target_is_read != is_write {
                    let mut cloned = access.clone();
                    cloned.instruction = new_id;
                    expanded.push(cloned);
                    assigned = true;
                    break;
                }
            }
            let _ = assigned;
        } else {
            expanded.push(access);
        }
    }

    let surviving_insts = &mut scratch.surviving_insts;
    surviving_insts.clear();
    for block in &function.blocks {
        for inst in &block.instructions {
            surviving_insts.insert(inst.id.0);
        }
        surviving_insts.insert(terminator_instruction(&block.terminator).id.0);
    }
    expanded.retain(|access| surviving_insts.contains(access.instruction.0));
    function.memory_accesses.append(expanded);
}

pub(super) fn make_operands(
    row: &RegisterInstructionConstraint,
    virtual_registers: &[VirtualRegisterId],
) -> Vec<SelectedOperand> {
    assert_eq!(row.operands.len(), virtual_registers.len());
    row.operands
        .iter()
        .zip(virtual_registers.iter().copied())
        .map(|(constraint_operand, vreg)| SelectedOperand {
            operand: constraint_operand.operand,
            virtual_register: vreg,
            access: constraint_operand.access,
            class: constraint_operand.class,
            fixed_view: constraint_operand.fixed_view,
            tied_to: constraint_operand.tied_to,
            early_clobber: constraint_operand.early_clobber,
        })
        .collect()
}

pub(super) fn is_pure_provenance(provenance: &SelectedInstructionProvenance) -> bool {
    provenance.work_slice().is_empty()
        && !provenance.has_any_obligations()
        && provenance.edges_slice().is_empty()
}

pub(super) fn is_pure_scalar_provenance(provenance: &SelectedInstructionProvenance) -> bool {
    provenance.work_slice().is_empty() && provenance.edges_slice().is_empty()
}

fn is_provenance_transfer_host(
    instruction: &SelectedInstruction,
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
    protected_foreign_return_insts: &[SelectedInstructionId],
) -> bool {
    !is_call_like_inst(&instruction.kind)
        && !matches!(
            instruction.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
                | SelectedInstructionKind::FrameAddress { .. }
        )
        && !is_protected_foreign_instruction(
            instruction,
            protected_foreign_ops,
            protected_foreign_return_insts,
        )
}

pub(super) fn integer_value_to_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Signed(signed_value) => i64::try_from(signed_value)
            .ok()
            .map(|narrow_value| narrow_value as u64),
        IntegerValue::Unsigned(unsigned_value) => u64::try_from(unsigned_value).ok(),
    }
}

/// Flat FNV-1a interner mapping identical published read-only byte-literal slices
/// to dense function-local `u32` content IDs without `HashMap` or `BTreeMap`.
#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct LiteralContentInterner<'publication> {
    entries: FlatMap<(u64, &'publication [u8]), u32>,
    next_id: u32,
}

impl<'publication> LiteralContentInterner<'publication> {
    pub(in crate::selected_rewrites::vector_promotion) fn intern(
        &mut self,
        bytes: &'publication [u8],
    ) -> u32 {
        let mut digest: u64 = 0xcbf2_9ce4_8422_2325;
        for &octet in bytes {
            digest ^= u64::from(octet);
            digest = digest.wrapping_mul(0x0000_0100_0000_01b3);
        }
        if let Some(existing_id) = self.entries.lookup_or_insert((digest, bytes), self.next_id) {
            return existing_id;
        }
        let content_id = self.next_id;
        self.next_id += 1;
        content_id
    }
}
