// Runtime stack-slot spilling for virtual registers that cannot stay resident.
//
// Spilling runs in two phases separated by `RuntimeSpillDerivation`:
// 1. `derivation` validates the victim's lineage, discovers all definitions and
//    uses (including block parameters, structural edge transfers, and case
//    payloads), verifies target spill instruction constraints (`Word` direct or
//    carrier-converted, `Packed128`/`256`/`512`), plans shared reload spans,
//    retains immediate post-def uses and call-boundary/loop-preheader hoists,
//    preserves live clobbered units (`unit_effects`), and assigns reusable
//    8-byte slots or a private slot (`slot`).
// 2. `rewrite` applies one derivation in place (`apply_runtime_spill`) or a
//    batch of independent derivations in a single pass over touched blocks
//    (`apply_runtime_spills_batch`), remapping boundary settlements and
//    verifying that no reused spill slot is clobbered before a reload.

// Scope boundary: this module owns stack-backed spill rewrites. Cheap
// recomputable values belong to `runtime_rematerialization`, and loop-cold
// live-range splitting belongs to `cold_call_split`.

pub(crate) mod admission;
pub(crate) mod case_payload_address;
#[path = "derivation/derivation.rs"]
pub(crate) mod derivation;
pub(crate) mod dominance;
pub(crate) mod rewrite;
#[path = "slot/slot.rs"]
pub(crate) mod slot;
pub(crate) mod snapshot_copy;
pub(crate) mod unit_effects;

use crate::register_mask::RegisterMask;
use std::sync::Arc;

use optimization_core::OptimizationUnitIdentity;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterInstructionConstraint, RegisterUnitId};
use selected_instructions::{
    FrameStorageSlotId, SelectedFunction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionPlan, SelectedStructuralTransport, VirtualRegisterId,
};
use semantic_vocabulary::{EdgeId, PlaceId, ValueId, WorkScheduleIdentity};

pub(crate) use derivation::{
    RuntimeSpillDerivation, RuntimeSpillOptions, derive_runtime_spill,
    is_foreign_call_return_transport,
};
pub(crate) use dominance::{
    BlockDominance, DefinedUseSet, require_defined_uses, require_dominated_uses,
};
#[cfg(test)]
pub use rewrite::spill_selected_runtime_value;
pub use rewrite::spill_selected_runtime_value_with_crossing_status;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeSpillSpanPolicy {
    /// Emit a dedicated reload immediately before each use without sharing
    /// a reload register across multiple uses in the same block.
    PerUse,
    UnitWriteBounded, // Share one reload across unpinned uses in a block until any instruction writes a class unit.
    UnitWriteCrossing, // Extend shared reload spans across class-unit writes while at least one allocatable view survives.
}

validated_transformed_receipt!(ValidatedRuntimeSpill, RuntimeSpillReceipt);

rewrite_receipt!(RuntimeSpillReceipt);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeSpillError {
    SourceMismatch,
    UnsupportedValue,
    UnsupportedControlFlow,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ClobberedSpillReload,
}

failed_display!(RuntimeSpillError, "invalid runtime-value spill");

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum VictimLineage {
    Scalar(ValueId),
    Structural {
        place: PlaceId,
        byte_offset: u32,
    },
    /// Selection scratch with no Psi value or place, such as a `VECTOR128`
    /// register that vector promotion created.
    Scratch,
}

/// Whether `inst` produces a scalar floating-point value (32-bit or 64-bit)
/// rather than a 128/256-bit packed vector. Used so `InstructionScratch`
/// scalar-float registers (e.g. from `ieee_float_arithmetic`,
/// `scalar_float_promotion`, or `call_inlining` parallel-copy temps) spill
/// cleanly through an 8-byte slot while mis-typed packed vector scratch remains
/// refused.
pub(crate) fn is_scalar_float_scratch_def(
    function: &SelectedFunction,
    instruction: &selected_instructions::SelectedInstruction,
) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match instruction.kind {
        SelectedInstructionKind::ScalarFloatBinaryReg { .. }
        | SelectedInstructionKind::ScalarFloatUnaryReg { .. }
        | SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
        | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
        | SelectedInstructionKind::CopyFloat64
        | SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::BitsToFloat32
        | SelectedInstructionKind::BitsToFloat64
        | SelectedInstructionKind::Vector128ToFloat64
        | SelectedInstructionKind::Float64ToVector128
        | SelectedInstructionKind::PackedFromGpr64ZeroExtend
        | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
        | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
        | SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. }
        | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
        | SelectedInstructionKind::PackedLoad32ScaledIndexed { .. }
        | SelectedInstructionKind::LoadFloat64Frame { .. }
        | SelectedInstructionKind::Load64Frame { .. }
        | SelectedInstructionKind::Load32Frame { .. }
        | SelectedInstructionKind::Load64 { .. }
        | SelectedInstructionKind::Load32 { .. }
        | SelectedInstructionKind::CallScalar { .. }
        | SelectedInstructionKind::NormalizedForeignCall { .. } => true,
        SelectedInstructionKind::PackedCopy128Reg => instruction
            .operands
            .first()
            .and_then(|operand| function.virtual_register(operand.virtual_register))
            .is_some_and(|source| {
                matches!(
                    source.scalar_type,
                    semantic_vocabulary::ScalarType::IeeeFloat(_)
                )
            }),
        _ => false,
    }
}

/// Whether every allocatable view of `class` fits within a 64-bit word
/// (e.g. `GPR64`, AArch64 `FLOAT64`, AArch64 `FLOAT32`), guaranteeing that an
/// 8-byte spill can never truncate a wider 128/256-bit vector register.
pub(crate) fn class_fits_word(
    environment: &ValidatedTargetRegisterEnvironment,
    class: RegisterClassId,
) -> bool {
    let physical = environment.physical().model();
    physical.class(class).is_some_and(|row| {
        !row.views.is_empty()
            && row.views.iter().all(|&view_id| {
                physical
                    .view(view_id)
                    .is_some_and(|view| !view.allocatable || view.bits <= 64)
            })
    })
}

/// How a spill moves its value between its register and its stack slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpillWidth {
    /// An 8-byte `Store64`/`Load64` pair, through a general-purpose carrier
    /// when the value lives in another class.
    Word,
    Packed128,
    Packed256,
    Packed512,
}

impl SpillWidth {
    pub(crate) fn indirect_load(self) -> selected_instructions::SelectedInstructionKind {
        use selected_instructions::SelectedInstructionKind;
        match self {
            Self::Packed128 => SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            Self::Packed256 => SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            Self::Packed512 => SelectedInstructionKind::PackedLoad512 { byte_offset: 0 },
            Self::Word => SelectedInstructionKind::Load64 { byte_offset: 0 },
        }
    }
    pub(crate) fn indirect_store(self) -> selected_instructions::SelectedInstructionKind {
        use selected_instructions::SelectedInstructionKind;
        match self {
            Self::Packed128 => SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            Self::Packed256 => SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            Self::Packed512 => SelectedInstructionKind::PackedStore512 { byte_offset: 0 },
            Self::Word => unreachable!("word stores always address the frame directly"),
        }
    }

    pub(crate) fn frame_load(
        self,
        slot: selected_instructions::FrameStorageSlotId,
    ) -> selected_instructions::SelectedInstructionKind {
        use selected_instructions::SelectedInstructionKind;
        match self {
            Self::Packed128 => SelectedInstructionKind::PackedLoad128Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            Self::Packed256 => SelectedInstructionKind::PackedLoad256Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            Self::Packed512 => SelectedInstructionKind::PackedLoad512Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            Self::Word => unreachable!("expected packed transfer"),
        }
    }
    pub(crate) fn frame_store(
        self,
        slot: selected_instructions::FrameStorageSlotId,
    ) -> selected_instructions::SelectedInstructionKind {
        use selected_instructions::SelectedInstructionKind;
        match self {
            Self::Packed128 => SelectedInstructionKind::PackedStore128Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            Self::Packed256 => SelectedInstructionKind::PackedStore256Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            Self::Packed512 => SelectedInstructionKind::PackedStore512Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            Self::Word => unreachable!("expected packed transfer"),
        }
    }

    /// Packed spills transfer the entire register.
    pub(crate) fn is_packed(self) -> bool {
        matches!(
            self,
            SpillWidth::Packed128 | SpillWidth::Packed256 | SpillWidth::Packed512
        )
    }

    /// The private slot's size and alignment: one naturally aligned word,
    /// or a full vector with 16-byte stack alignment.
    pub(crate) const fn slot_shape(self) -> (u32, u16) {
        match self {
            SpillWidth::Word => (8, 8),
            SpillWidth::Packed128 => (16, 16),
            SpillWidth::Packed256 => (32, 16),
            SpillWidth::Packed512 => (64, 16),
        }
    }
}

pub(crate) struct StorageDefinition {
    pub block_index: usize,          // Block where the spill store is emitted.
    pub position: StoragePosition,   // Exact insertion point inside `block_index`.
    pub register: VirtualRegisterId, // Register whose value is stored into the spill slot.
    pub anchor: u32, // Encoded instruction index in `block_index`, or `NO_DEFINITION_ANCHOR`.
}

/// A dominated back-edge (`block_index` -> `BlockParameter` owner) that passes
/// the spilled `BlockParameter` back to itself unchanged. Because the spill
/// slot already holds the parameter's current value on entry to the back-edge,
/// we elide the redundant copy/reload/store sequence and bind
/// `parameter -> parameter` directly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SelfPassBackEdge {
    pub block_index: usize,
    pub removed_instructions: Vec<SelectedInstructionId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StoragePosition {
    AfterInstruction(SelectedInstructionId),
    AfterUseDef {
        instruction: SelectedInstructionId,
        operand: u16,
    },
    BlockStart,
}

pub(crate) struct StructuralArgumentUse {
    pub block: usize,
    pub edge: EdgeId,
    pub place: PlaceId,
    pub source_byte_offset: u32,
    pub byte_size: u32, // 0 forces a dedicated end-of-block reload with no chunk loads.
    pub source_read_roles: Vec<selected_instructions::SelectedMemoryAccessRole>,
    pub loads: Vec<SelectedInstructionId>, // Chunk-load or snapshot-copy instructions reading the spilled base pointer.
    pub dedicated_reload: bool, // True when chunk loads cannot share one reload up to the terminator.
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct BitsConversion<'source> {
    pub to_bits: &'source RegisterInstructionConstraint, // Float -> GPR carrier conversion constraint.
    pub from_bits: &'source RegisterInstructionConstraint, // GPR carrier -> float conversion constraint.
    pub to_kind: SelectedInstructionKind,
    pub from_kind: SelectedInstructionKind,
}

/// Selection elides a descriptor transfer when the whole value is already
/// installed in the destination slot. The binding still names its address.
pub(crate) fn resident_whole_value(
    definition: SelectedInstructionKind,
    transport: SelectedStructuralTransport,
) -> bool {
    matches!(
        (definition, transport),
        (
            SelectedInstructionKind::FrameAddress {
                slot: packed,
                byte_offset: 0,
            },
            SelectedStructuralTransport::WholeValue {
                source_byte_offset: 0,
                destination,
                ..
            },
        ) if matches!(packed.expand(), FrameStorageSlotId::Local(source) if source == destination)
    )
}

pub(crate) fn stored_transport_size(transport: SelectedStructuralTransport) -> Option<u32> {
    match transport {
        SelectedStructuralTransport::Unused
        | SelectedStructuralTransport::Address { .. }
        | SelectedStructuralTransport::ScalarReference {
            source: selected_instructions::SelectedScalarReferenceSource::Canonical { .. },
            ..
        } => None,
        SelectedStructuralTransport::ScalarReference {
            source: selected_instructions::SelectedScalarReferenceSource::Descriptor,
            ..
        } => Some(16),
        SelectedStructuralTransport::WholeValue { byte_size, .. } => Some(byte_size),
    }
}

pub(crate) fn next_chunk(byte_size: u32, offset: u32) -> Option<u8> {
    [8u32, 4, 2, 1]
        .into_iter()
        .find(|width| *width <= byte_size - offset)
        .map(|width| width as u8)
}

pub(crate) fn surviving_home_exists(
    environment: &ValidatedTargetRegisterEnvironment,
    class: RegisterClassId,
    implicit_use_units: &[RegisterUnitId],
    pinned_units: &[RegisterUnitId],
    written_units: &[RegisterUnitId],
) -> bool {
    let reserved = environment.reservations().reserved_units();
    let physical = environment.physical().model();
    let Some(row) = physical.class(class) else {
        return false;
    };
    let mut all_fit_inline = true;
    let mut reserved_mask = RegisterMask::EMPTY;
    for &unit in reserved {
        if usize::from(unit.0) < RegisterMask::CAPACITY {
            reserved_mask.set(usize::from(unit.0));
        } else {
            all_fit_inline = false;
            break;
        }
    }
    let mut blocked_units_mask = reserved_mask;
    if all_fit_inline {
        for &unit in implicit_use_units
            .iter()
            .chain(pinned_units)
            .chain(written_units)
        {
            if usize::from(unit.0) < RegisterMask::CAPACITY {
                blocked_units_mask.set(usize::from(unit.0));
            } else {
                all_fit_inline = false;
                break;
            }
        }
    }
    if all_fit_inline {
        return row.views.iter().any(|&view_id| {
            physical.view(view_id).is_some_and(|view| {
                view.allocatable
                    && view.units.iter().all(|&unit| {
                        usize::from(unit.0) >= RegisterMask::CAPACITY
                            || !blocked_units_mask.contains(usize::from(unit.0))
                    })
                    && view.write_units.iter().all(|&unit| {
                        usize::from(unit.0) >= RegisterMask::CAPACITY
                            || !reserved_mask.contains(usize::from(unit.0))
                    })
            })
        });
    }
    row.views.iter().any(|&view_id| {
        physical.view(view_id).is_some_and(|view| {
            view.allocatable
                && view
                    .units
                    .iter()
                    .chain(&view.write_units)
                    .all(|unit| reserved.binary_search(unit).is_err())
                && view.units.iter().all(|unit| {
                    implicit_use_units.binary_search(unit).is_err()
                        && pinned_units.binary_search(unit).is_err()
                        && written_units.binary_search(unit).is_err()
                })
        })
    })
}

pub(crate) fn control(
    terminator: &selected_instructions::SelectedTerminator,
) -> (
    &selected_instructions::SelectedInstruction,
    [Option<&selected_instructions::SelectedSuccessor>; 2],
) {
    use selected_instructions::SelectedTerminator;
    match terminator {
        selected_instructions::terminator_no_successor_pattern!(instruction, ..) => {
            (instruction, [None, None])
        }
        SelectedTerminator::Jump {
            instruction,
            successor,
        } => (instruction, [Some(successor), None]),
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } => (instruction, [Some(when_nonzero), Some(when_zero)]),
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } => (instruction, [Some(when_zero), Some(when_nonzero)]),
        selected_instructions::conditional_branch_less_pair_pattern!(
            instruction,
            when_less,
            when_not_less,
            ..
        ) => (instruction, [Some(when_less), Some(when_not_less)]),
        selected_instructions::conditional_branch_greater_or_equal_pair_pattern!(
            instruction,
            when_not_less,
            when_less,
            ..
        ) => (instruction, [Some(when_not_less), Some(when_less)]),
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal,
            when_greater,
        } => (instruction, [Some(when_less_or_equal), Some(when_greater)]),
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater,
            when_less_or_equal,
        } => (instruction, [Some(when_greater), Some(when_less_or_equal)]),
    }
}

pub(crate) fn next_instruction_id(function: &SelectedFunction) -> Option<u32> {
    function
        .blocks
        .maximum_instruction_id()
        .map_or(0, |instruction| instruction.0)
        .checked_add(1)
}

pub(crate) fn next_register_id(function: &SelectedFunction) -> Option<u32> {
    u32::try_from(function.virtual_registers.len()).ok()
}

pub(crate) fn control_mut(
    terminator: &mut selected_instructions::SelectedTerminator,
) -> &mut selected_instructions::SelectedInstruction {
    selected_instructions::terminator_instruction_mut(terminator)
}

pub(crate) fn control_successors_mut(
    terminator: &mut selected_instructions::SelectedTerminator,
) -> [Option<&mut selected_instructions::SelectedSuccessor>; 2] {
    use selected_instructions::SelectedTerminator;
    match terminator {
        selected_instructions::terminator_no_successor_pattern!(..) => [None, None],
        SelectedTerminator::Jump { successor, .. } => [Some(successor), None],
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => [Some(when_nonzero), Some(when_zero)],
        SelectedTerminator::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } => [Some(when_zero), Some(when_nonzero)],
        selected_instructions::conditional_branch_less_pair_pattern!(
            when_less,
            when_not_less,
            ..
        ) => [Some(when_less), Some(when_not_less)],
        selected_instructions::conditional_branch_greater_or_equal_pair_pattern!(
            when_not_less,
            when_less,
            ..
        ) => [Some(when_not_less), Some(when_less)],
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal,
            when_greater,
            ..
        } => [Some(when_less_or_equal), Some(when_greater)],
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => [Some(when_greater), Some(when_less_or_equal)],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use target::NativeTarget;

    #[test]
    fn surviving_home_exists_reflects_blocked_units_for_gpr_class() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = register_environment::baseline_target_register_environment(target)
                .expect("baseline target register environment");
            let physical = env.physical().model();
            let gpr_class = physical
                .classes
                .iter()
                .find(|row| class_fits_word(&env, row.id))
                .expect("word-sized register class")
                .id;
            assert!(surviving_home_exists(&env, gpr_class, &[], &[], &[]));

            // Blocking every unit of every allocatable view in the class must report false.
            let mut all_units: Vec<RegisterUnitId> = physical
                .class(gpr_class)
                .expect("gpr class")
                .views
                .iter()
                .filter_map(|&vid| physical.view(vid))
                .filter(|view| view.allocatable)
                .flat_map(|view| view.units.iter().copied())
                .collect();
            all_units.sort_unstable();
            all_units.dedup();
            assert!(!surviving_home_exists(
                &env,
                gpr_class,
                &[],
                &[],
                &all_units
            ));
        }
    }
}
