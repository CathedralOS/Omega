// Tracks the x86-64 GS.base regime across swapgs transitions so ordinary checked code never runs with user or indeterminate GS.base active.

use crate::refusal;
use semantic_vocabulary::BlockId;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{
    AssemblyHardwareEntry, Operation, OperationKind, RegisterAccessEvent, TerminalMachine,
    Terminator,
};

/// Persistent `GS.base` regime tracked forward over a machine's CFG.
///
/// Ordinary Omega machines enter with kernel `GS.base` active, while exact-control
/// `SYSCALL` hardware entries enter from Ring 3 with user `GS.base` active. Each
/// `swapgs` exchanges active `GS.base` with `IA32_KERNEL_GS_BASE`, toggling between
/// `Kernel` and `User`. Joining two paths with different active regimes yields
/// `Conflict`, which neither ordinary execution nor another `swapgs` can
/// disambiguate.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GsRegime {
    Kernel,
    User,
    Conflict,
}

impl GsRegime {
    fn toggle(self) -> Self {
        match self {
            Self::Kernel => Self::User,
            Self::User => Self::Kernel,
            Self::Conflict => Self::Conflict,
        }
    }

    fn join(&mut self, incoming: Self) -> bool {
        if *self == incoming {
            return false;
        }
        let next = match (*self, incoming) {
            (Self::Conflict, _) | (_, Self::Conflict) => Self::Conflict,
            (Self::User, Self::Kernel) | (Self::Kernel, Self::User) => Self::Conflict,
            (Self::User, Self::User) => Self::User,
            (Self::Kernel, Self::Kernel) => Self::Kernel,
        };
        if next != *self {
            *self = next;
            true
        } else {
            false
        }
    }
}

fn operation_calls_ordinary_code(operation: &Operation) -> bool {
    matches!(
        operation.kind,
        OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
    )
}

fn validate_machine(machine: &TerminalMachine) -> Checked<()> {
    let enters_with_user_gs = machine
        .hardware_entry()
        .is_some_and(AssemblyHardwareEntry::enters_with_user_gs);
    if !enters_with_user_gs
        && !machine.operations().any(|operation| {
            matches!(
                operation.kind,
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::SwapGsBase,
                    ..
                }
            )
        })
    {
        return Ok(());
    }

    let dense_blocks = machine
        .blocks
        .iter()
        .enumerate()
        .all(|(index, block)| block.id.get() == (index as u64) + 1);
    let sorted_blocks: Vec<(BlockId, usize)> = if dense_blocks || machine.blocks.len() <= 8 {
        Vec::new()
    } else {
        let mut entries: Vec<_> = machine
            .blocks
            .iter()
            .enumerate()
            .map(|(index, block)| (block.id, index))
            .collect();
        // Stable sort preserves first-match semantics of `Iterator::position`.
        if !entries.is_sorted_by_key(|&(id, _)| id) {
            entries.sort_by_key(|&(id, _)| id);
        }
        entries
    };
    let block_index = |id: BlockId| -> Option<usize> {
        if dense_blocks {
            let slot = usize::try_from(id.get()).ok()?.checked_sub(1)?;
            return (slot < machine.blocks.len()).then_some(slot);
        }
        if !sorted_blocks.is_empty() {
            let position = sorted_blocks.partition_point(|&(bid, _)| bid < id);
            return sorted_blocks
                .get(position)
                .filter(|&&(bid, _)| bid == id)
                .map(|&(_, index)| index);
        }
        machine.blocks.iter().position(|block| block.id == id)
    };
    let Some(entry_idx) = block_index(machine.entry) else {
        return Ok(());
    };

    let mut entry_states: Vec<Option<GsRegime>> = vec![None; machine.blocks.len()];
    entry_states[entry_idx] = Some(if enters_with_user_gs {
        GsRegime::User
    } else {
        GsRegime::Kernel
    });
    let mut worklist = vec![entry_idx];

    while let Some(current_index) = worklist.pop() {
        let Some(mut regime) = entry_states[current_index] else {
            continue;
        };
        let block = &machine.blocks[current_index];
        let mut halted = false;
        for operation in &block.operations {
            match &operation.kind {
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::SwapGsBase,
                    ..
                } => {
                    regime = regime.toggle();
                }
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::ProcessorHalt,
                    ..
                } => {
                    halted = true;
                    break;
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicFence { .. } => {
                    if operation_calls_ordinary_code(operation) {
                        match regime {
                            GsRegime::Kernel => {}
                            GsRegime::User => {
                                return Err(refusal(
                                    RefusalReason::Violation,
                                    machine.id,
                                    Construct::Operation(operation.id),
                                    "swapgs left user GS.base active before calling ordinary checked code",
                                ));
                            }
                            GsRegime::Conflict => {
                                return Err(refusal(
                                    RefusalReason::Violation,
                                    machine.id,
                                    Construct::Operation(operation.id),
                                    "conflicting swapgs paths leave active GS.base indeterminate before calling ordinary checked code",
                                ));
                            }
                        }
                    }
                }
            }
        }
        if halted {
            continue;
        }
        match &block.terminator {
            Terminator::Return { edge, .. }
            | Terminator::ReturnUnit { edge, .. }
            | Terminator::ReturnStructural { edge, .. }
            | Terminator::InvokeNoNormal { edge, .. }
            | Terminator::ExternalCompletion { edge, .. } => match regime {
                GsRegime::Kernel => {}
                GsRegime::User => {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "swapgs left user GS.base active without restoring kernel GS.base before ordinary checked code resumes",
                    ));
                }
                GsRegime::Conflict => {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "conflicting swapgs paths leave active GS.base indeterminate at ordinary return",
                    ));
                }
            },
            Terminator::PrivilegeExit { edge, kind, .. } => match regime {
                GsRegime::Conflict => {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "conflicting swapgs paths leave active GS.base indeterminate at privilege exit",
                    ));
                }
                GsRegime::Kernel if enters_with_user_gs && kind.is_system_return() => {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "swapgs left kernel GS.base active before returning to Ring 3 via sysretq",
                    ));
                }
                GsRegime::Kernel | GsRegime::User => {}
            },
            Terminator::Crash { .. } | Terminator::EliminateEmpty { .. } => {}
            Terminator::Jump { target, .. } => {
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(*target),
                    regime,
                );
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(when_true.target),
                    regime,
                );
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(when_false.target),
                    regime,
                );
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    propagate(
                        &mut entry_states,
                        &mut worklist,
                        block_index(case.target),
                        regime,
                    );
                }
            }
        }
    }
    Ok(())
}

fn propagate(
    entry_states: &mut [Option<GsRegime>],
    worklist: &mut Vec<usize>,
    target: Option<usize>,
    regime: GsRegime,
) {
    let Some(target) = target else {
        return;
    };
    match &mut entry_states[target] {
        None => {
            entry_states[target] = Some(regime);
            worklist.push(target);
        }
        Some(existing) => {
            if existing.join(regime) {
                worklist.push(target);
            }
        }
    }
}

pub(crate) fn validate(elaboration: &Elaboration) -> Checked<()> {
    for machine in &elaboration.module.machines {
        validate_machine(machine)?;
    }
    Ok(())
}
