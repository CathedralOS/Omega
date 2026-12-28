// Intra-block scalar constant folding, target-immediate folding, redundant
// zero-extension/mask elision, and `ByteViewAddress` reassociation for
// `vector_promotion`.

use super::cleanup::{collect_used_vregs, is_pure_scalar_provenance, merge_provenance_into};
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

struct MultiDefLookup<F>(F);

impl<F: Fn(VirtualRegisterId) -> bool> MultiDefLookup<F> {
    #[inline]
    fn contains(&self, register: &VirtualRegisterId) -> bool {
        (self.0)(*register)
    }
}

/// Generation-stamped O(1) map keyed by dense `VirtualRegisterId`.
struct VregStampMap<V>(StampMap<V>);

impl<V> VregStampMap<V> {
    #[inline]
    fn new() -> Self {
        Self(StampMap::new())
    }

    #[inline]
    fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    fn insert(&mut self, key: VirtualRegisterId, value: V) -> Option<V> {
        self.0.insert(key.0, value)
    }

    #[inline]
    fn get(&self, key: &VirtualRegisterId) -> Option<&V> {
        self.0.get(key.0)
    }

    #[inline]
    fn contains_key(&self, key: &VirtualRegisterId) -> bool {
        self.0.contains_key(key.0)
    }

    #[inline]
    fn remove(&mut self, key: &VirtualRegisterId) -> Option<V> {
        self.0.remove(key.0)
    }

    #[inline]
    fn get_or_insert_with(
        &mut self,
        key: VirtualRegisterId,
        default: impl FnOnce() -> V,
    ) -> &mut V {
        self.0.get_or_insert_with(key.0, default)
    }
}

#[inline]
fn is_clean_within(clean_bits: &VregStampMap<u8>, key: VirtualRegisterId, max_width: u8) -> bool {
    clean_bits.get(&key).is_some_and(|&bits| bits <= max_width)
}

#[inline]
fn clear_dst_facts(
    destination: VirtualRegisterId,
    consts: &mut VregStampMap<u64>,
    clean_bits: &mut VregStampMap<u8>,
    masked_mod64: &mut VregStampMap<VirtualRegisterId>,
    linear_offset: &mut VregStampMap<(VirtualRegisterId, u64)>,
) {
    consts.remove(&destination);
    clean_bits.remove(&destination);
    masked_mod64.remove(&destination);
    linear_offset.remove(&destination);
}

#[inline]
fn is_work_motion_barrier(instruction: &SelectedInstruction) -> bool {
    instruction.kind.is_call_or_barrier()
        || instruction.kind.effect().may_trap
        || instruction.provenance.has_any_obligations()
}

#[inline]
fn row_effects_fit(row: &RegisterInstructionConstraint, existing: &SelectedInstruction) -> bool {
    row.implicit_uses == existing.implicit_uses
        && existing
            .implicit_defs
            .iter()
            .all(|unit| row.implicit_defs.contains(unit))
        && row
            .implicit_defs
            .iter()
            .all(|unit| existing.implicit_defs.contains(unit) || existing.clobbers.contains(unit))
        && row
            .clobbers
            .iter()
            .all(|unit| existing.clobbers.contains(unit) || existing.implicit_defs.contains(unit))
}

#[inline]
fn record_const_and_bits(
    consts: &mut VregStampMap<u64>,
    clean_bits: &mut VregStampMap<u8>,
    destination: VirtualRegisterId,
    value: u64,
) {
    consts.insert(destination, value);
    clean_bits.insert(destination, (64 - value.leading_zeros()) as u8);
}

/// Records the first `(block, inst)` site folding a virtual register, with O(1)
/// deduplication via `StampMap` and deterministic sorted iteration.
struct FirstFoldMap {
    seen: StampMap<()>,
    entries: Vec<(VirtualRegisterId, (usize, usize))>,
}

impl FirstFoldMap {
    fn new() -> Self {
        Self {
            seen: StampMap::new(),
            entries: Vec::new(),
        }
    }

    #[inline]
    fn insert_first(&mut self, key: VirtualRegisterId, site: (usize, usize)) {
        if self.seen.insert(key.0, ()).is_none() {
            self.entries.push((key, site));
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        self.seen.clear();
        self.entries.clear();
    }

    fn sorted_entries(&mut self) -> &[(VirtualRegisterId, (usize, usize))] {
        if !self.entries.is_sorted_by_key(|&(vreg, _)| vreg) {
            self.entries.sort_unstable_by_key(|&(vreg, _)| vreg);
        }
        &self.entries
    }
}

/// Reusable per-block `(lhs, rhs) -> dst` table for `ByteViewAddress` reassociation.
struct BvaTable {
    entries: Vec<((VirtualRegisterId, VirtualRegisterId), VirtualRegisterId)>,
}

impl BvaTable {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.entries.clear();
    }

    #[inline]
    fn get(&self, key: &(VirtualRegisterId, VirtualRegisterId)) -> Option<&VirtualRegisterId> {
        self.entries
            .iter()
            .find_map(|(entry_key, entry_value)| (entry_key == key).then_some(entry_value))
    }

    #[inline]
    fn insert_first(
        &mut self,
        key: (VirtualRegisterId, VirtualRegisterId),
        destination: VirtualRegisterId,
    ) {
        if !self.entries.iter().any(|(entry_key, _)| *entry_key == key) {
            self.entries.push((key, destination));
        }
    }
}

/// Commute a conditional branch terminator after swapping `CompareI64(const_lhs, rhs)`
/// into `CompareI64Zero(rhs)` / `CompareI64Immediate(rhs, const_lhs)`.
/// Only symmetric equality branches and unsigned ordering branches (which have exact
/// mirror variants in `SelectedTerminator`) are commuted; signed ordering branches and
/// case-dispatch continuations fail closed.
fn commute_branch_for_swapped_compare(
    terminator: &mut selected_instructions::SelectedTerminator,
    compare_flag_defs: &[register_model::RegisterUnitId],
) -> bool {
    use selected_instructions::{
        SelectedInstructionKind as Op, SelectedSuccessorRole, SelectedTerminator as Term,
    };
    let check_branch = |inst: &SelectedInstruction,
                        expected_kind: Op,
                        first: &selected_instructions::SelectedSuccessor,
                        second: &selected_instructions::SelectedSuccessor|
     -> bool {
        inst.kind == expected_kind
            && inst.operands.is_empty()
            && inst
                .implicit_uses
                .iter()
                .any(|unit| compare_flag_defs.contains(unit))
            && first.role != SelectedSuccessorRole::CaseDispatchContinuation
            && second.role != SelectedSuccessorRole::CaseDispatchContinuation
    };
    match terminator {
        Term::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } => check_branch(
            instruction,
            Op::ConditionalBranchNonZero,
            when_nonzero,
            when_zero,
        ),
        Term::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } => check_branch(
            instruction,
            Op::ConditionalBranchZero,
            when_zero,
            when_nonzero,
        ),
        Term::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => {
            if !check_branch(
                instruction,
                Op::ConditionalBranchU64LessThan,
                when_less,
                when_not_less,
            ) {
                return false;
            }
            let mut branch = instruction.clone();
            branch.kind = Op::ConditionalBranchU64GreaterThan;
            let when_greater = when_less.clone();
            let when_less_or_equal = when_not_less.clone();
            *terminator = Term::ConditionalBranchU64GreaterThan {
                instruction: branch,
                when_greater,
                when_less_or_equal,
            };
            true
        }
        Term::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => {
            if !check_branch(
                instruction,
                Op::ConditionalBranchU64GreaterOrEqual,
                when_not_less,
                when_less,
            ) {
                return false;
            }
            let mut branch = instruction.clone();
            branch.kind = Op::ConditionalBranchU64LessOrEqual;
            let when_less_or_equal = when_not_less.clone();
            let when_greater = when_less.clone();
            *terminator = Term::ConditionalBranchU64LessOrEqual {
                instruction: branch,
                when_less_or_equal,
                when_greater,
            };
            true
        }
        Term::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal,
            when_greater,
        } => {
            if !check_branch(
                instruction,
                Op::ConditionalBranchU64LessOrEqual,
                when_less_or_equal,
                when_greater,
            ) {
                return false;
            }
            let mut branch = instruction.clone();
            branch.kind = Op::ConditionalBranchU64GreaterOrEqual;
            let when_not_less = when_less_or_equal.clone();
            let when_less = when_greater.clone();
            *terminator = Term::ConditionalBranchU64GreaterOrEqual {
                instruction: branch,
                when_not_less,
                when_less,
            };
            true
        }
        Term::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater,
            when_less_or_equal,
        } => {
            if !check_branch(
                instruction,
                Op::ConditionalBranchU64GreaterThan,
                when_greater,
                when_less_or_equal,
            ) {
                return false;
            }
            let mut branch = instruction.clone();
            branch.kind = Op::ConditionalBranchU64LessThan;
            let when_less = when_greater.clone();
            let when_not_less = when_less_or_equal.clone();
            *terminator = Term::ConditionalBranchU64LessThan {
                instruction: branch,
                when_less,
                when_not_less,
            };
            true
        }
        Term::ConditionalBranchI64LessThan { .. }
        | Term::ConditionalBranchI64GreaterOrEqual { .. }
        | Term::Jump { .. }
        | Term::TailCall { .. }
        | Term::Return { .. }
        | Term::Crash { .. }
        | Term::PrivilegeExit { .. }
        | Term::HostedExitProcess { .. }
        | Term::InvokeNoNormal { .. }
        | Term::EliminateEmpty { .. }
        | Term::OperationInvokeNoNormal { .. }
        | Term::OperationTrap { .. } => false,
    }
}

/// Grow-only per-worker scratch recycled across every `fold_scalar_immediates` call.
pub(crate) struct ScalarImmScratch {
    mem_access_insts: StampSet,
    def_counts: VregStampMap<u8>,
    block_entry_param_seen: StampSet,
    global_consts: VregStampMap<u64>,
    global_masked_mod64: VregStampMap<VirtualRegisterId>,
    mask6_defs: VregStampMap<(usize, usize)>,
    const_defs: VregStampMap<(usize, usize)>,
    folded_into: FirstFoldMap,
    folded_mask6_into: FirstFoldMap,
    consts: VregStampMap<u64>,
    clean_bits: VregStampMap<u8>,
    masked_mod64: VregStampMap<VirtualRegisterId>,
    linear_offset: VregStampMap<(VirtualRegisterId, u64)>,
    indexed_bva: BvaTable,
}

impl Default for ScalarImmScratch {
    fn default() -> Self {
        Self {
            mem_access_insts: StampSet::new(),
            def_counts: VregStampMap::new(),
            block_entry_param_seen: StampSet::new(),
            global_consts: VregStampMap::new(),
            global_masked_mod64: VregStampMap::new(),
            mask6_defs: VregStampMap::new(),
            const_defs: VregStampMap::new(),
            folded_into: FirstFoldMap::new(),
            folded_mask6_into: FirstFoldMap::new(),
            consts: VregStampMap::new(),
            clean_bits: VregStampMap::new(),
            masked_mod64: VregStampMap::new(),
            linear_offset: VregStampMap::new(),
            indexed_bva: BvaTable::new(),
        }
    }
}

/// Intra-block scalar constant and u12 immediate folding for three-address targets (AArch64):
/// - `MultiplyI64` / `WrappingAddI64` / `WrappingSubtractI64` / `ByteViewAddress` on two constants -> `MaterializeI64`
/// - Fold arithmetic and comparisons when the target admits the immediate.
///   This includes Arm64's 12-bit field shifted left by 12. Zero can use
///   a copy or zero comparison. Wrapping adds can use an address offset.
/// - 64-bit register shifts whose count is `BitwiseAndI64Mask { width: 6 }` (`& 63`) -> elide redundant mask
#[cfg(test)]
pub(super) fn fold_scalar_immediates(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    let mut scratch = ScalarImmScratch::default();
    fold_scalar_immediates_with_scratch(function, environment, keys, is_multi_def, &mut scratch)
}

#[path = "scalar_immediates/fold.rs"]
mod fold;
#[cfg(test)]
#[path = "scalar_immediates/tests.rs"]
mod tests;

pub(super) use fold::fold_scalar_immediates_with_scratch;
