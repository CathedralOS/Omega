use super::exact_tokens::{OperandMatch, check_exact_operands};
use super::{ExactArithmeticKind, ExactOperationTokenRecord, sort_if_needed};
use legalized_operations::{LegalizedOperationPlan, LegalizedScalarInstructionKind};
use semantic_vocabulary::{IntegerValue, MachineId, ObligationId, ValueId};
use terminal_psi::ElementViewRegion;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum BackedNonExactKind {
    WrappingDivide {
        left_value: ValueId,
        right_value: ValueId,
    },
    WrappingRemainder {
        left_value: ValueId,
        right_value: ValueId,
    },
    StructuralAddOnly,
    StructuralAddOrSubtract,
    StructuralSubtractOrDivide,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct BackedNonExactFact {
    pub(super) machine: MachineId,
    pub(super) obligation: ObligationId,
    pub(super) accepted_fact: [u8; 32],
    pub(super) kind: BackedNonExactKind, // Bounds which selected exact opcodes may reuse this non-exact proof.
}

pub(super) fn integer_value_to_i128(value: IntegerValue) -> Option<i128> {
    match value {
        IntegerValue::Unsigned(unsigned_value) => i128::try_from(unsigned_value).ok(),
        IntegerValue::Signed(signed_value) => Some(signed_value),
    }
}

pub(super) fn verify_backed_non_exact_token(
    backed_entries: &[BackedNonExactFact],
    downstream: &ExactOperationTokenRecord,
) -> Result<(), String> {
    let mut failure_reason: Option<String> = None;
    for entry in backed_entries {
        match entry.kind {
            BackedNonExactKind::WrappingDivide {
                left_value,
                right_value,
            } => {
                if downstream.operator != ExactArithmeticKind::Divide {
                    failure_reason = Some(format!(
                        "backed WrappingDivide obligation {:?} substituted to {:?}",
                        downstream.obligation, downstream.operator
                    ));
                    continue;
                }
                match check_exact_operands(
                    ExactArithmeticKind::Divide,
                    Some(left_value),
                    Some(right_value),
                    downstream.left_value,
                    downstream.right_value,
                ) {
                    OperandMatch::Exact => return Ok(()),
                    OperandMatch::Commuted => {
                        failure_reason = Some(format!(
                            "non-commutative operands swapped on backed WrappingDivide for obligation {:?}",
                            downstream.obligation
                        ));
                    }
                    OperandMatch::Mismatch(reason) => {
                        failure_reason = Some(format!(
                            "{reason} on backed WrappingDivide for obligation {:?}",
                            downstream.obligation
                        ));
                    }
                }
            }
            BackedNonExactKind::WrappingRemainder {
                left_value,
                right_value,
            } => {
                if downstream.operator != ExactArithmeticKind::Remainder {
                    failure_reason = Some(format!(
                        "backed WrappingRemainder obligation {:?} substituted to {:?}",
                        downstream.obligation, downstream.operator
                    ));
                    continue;
                }
                match check_exact_operands(
                    ExactArithmeticKind::Remainder,
                    Some(left_value),
                    Some(right_value),
                    downstream.left_value,
                    downstream.right_value,
                ) {
                    OperandMatch::Exact => return Ok(()),
                    OperandMatch::Commuted => {
                        failure_reason = Some(format!(
                            "non-commutative operands swapped on backed WrappingRemainder for obligation {:?}",
                            downstream.obligation
                        ));
                    }
                    OperandMatch::Mismatch(reason) => {
                        failure_reason = Some(format!(
                            "{reason} on backed WrappingRemainder for obligation {:?}",
                            downstream.obligation
                        ));
                    }
                }
            }
            BackedNonExactKind::StructuralAddOnly => {
                if downstream.operator == ExactArithmeticKind::Add {
                    return Ok(());
                }
                failure_reason = Some(format!(
                    "structural add-only obligation {:?} substituted to {:?}",
                    downstream.obligation, downstream.operator
                ));
            }
            BackedNonExactKind::StructuralAddOrSubtract => {
                if matches!(
                    downstream.operator,
                    ExactArithmeticKind::Add | ExactArithmeticKind::Subtract
                ) {
                    return Ok(());
                }
                failure_reason = Some(format!(
                    "structural subslice obligation {:?} substituted to {:?}",
                    downstream.obligation, downstream.operator
                ));
            }
            BackedNonExactKind::StructuralSubtractOrDivide => {
                if matches!(
                    downstream.operator,
                    ExactArithmeticKind::Subtract | ExactArithmeticKind::Divide
                ) {
                    return Ok(());
                }
                failure_reason = Some(format!(
                    "structural element-view obligation {:?} substituted to {:?}",
                    downstream.obligation, downstream.operator
                ));
            }
        }
    }
    Err(failure_reason.unwrap_or_else(|| {
        format!(
            "backed non-exact obligation {:?} rejected for {:?}",
            downstream.obligation, downstream.operator
        )
    }))
}

pub(super) fn collect_backed_non_exact_facts(
    legalized_plan: &LegalizedOperationPlan,
    lowered_machines: &[MachineId],
) -> (Vec<BackedNonExactFact>, Vec<(MachineId, ObligationId)>) {
    let mut backed = Vec::new();
    let mut origin_obligations = Vec::new();
    for slab in &legalized_plan.scalar_slabs {
        let function = slab.header();
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        let inlined_origins = legalized_plan.inlined_origins_for(function.machine);
        for instruction in slab.instructions() {
            let backed_entry = match instruction.kind().as_ref() {
                LegalizedScalarInstructionKind::WrappingDivide {
                    left,
                    right,
                    obligation,
                    accepted_fact,
                } => Some((
                    *obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::WrappingDivide {
                        left_value: *left,
                        right_value: *right,
                    },
                )),
                LegalizedScalarInstructionKind::WrappingRemainder {
                    left,
                    right,
                    obligation,
                    accepted_fact,
                } => Some((
                    *obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::WrappingRemainder {
                        left_value: *left,
                        right_value: *right,
                    },
                )),
                LegalizedScalarInstructionKind::ByteSequenceSubslice {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewSubslice {
                    obligation,
                    accepted_fact,
                    ..
                } => Some((
                    *obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::StructuralAddOrSubtract,
                )),
                LegalizedScalarInstructionKind::ByteSequenceRead {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ByteSequenceWrite {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ByteSequenceStore {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewRead {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewWrite {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewFixedArray {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                    obligation,
                    accepted_fact,
                    ..
                } => Some((
                    *obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::StructuralAddOnly,
                )),
                LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                    capacity_obligation,
                    accepted_fact,
                    ..
                } => Some((
                    *capacity_obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::StructuralAddOnly,
                )),
                LegalizedScalarInstructionKind::EstablishElementView {
                    region,
                    accepted_fact: Some(accepted_fact),
                    ..
                } => match region {
                    ElementViewRegion::RepresentationBytes { obligation, .. }
                    | ElementViewRegion::WholeRepresentation { obligation, .. } => Some((
                        *obligation,
                        accepted_fact.bytes(),
                        BackedNonExactKind::StructuralSubtractOrDivide,
                    )),
                    ElementViewRegion::WholeCollection => None,
                },
                LegalizedScalarInstructionKind::EstablishElementView {
                    accepted_fact: None,
                    ..
                }
                | LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                | LegalizedScalarInstructionKind::MachineAddress { .. }
                | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                | LegalizedScalarInstructionKind::FxState { .. }
                | LegalizedScalarInstructionKind::RegisterAccess { .. }
                | LegalizedScalarInstructionKind::PortWrite { .. }
                | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                | LegalizedScalarInstructionKind::AtomicFence { .. }
                | LegalizedScalarInstructionKind::SelectMachine { .. }
                | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                | LegalizedScalarInstructionKind::AtomicAccess { .. }
                | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                | LegalizedScalarInstructionKind::EstablishRecord { .. }
                | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                | LegalizedScalarInstructionKind::EstablishCase { .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                | LegalizedScalarInstructionKind::BorrowAt { .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                | LegalizedScalarInstructionKind::EstablishReference { .. }
                | LegalizedScalarInstructionKind::ReleaseReference { .. }
                | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
                | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                | LegalizedScalarInstructionKind::ElementViewLength { .. }
                | LegalizedScalarInstructionKind::Constant(_)
                | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                | LegalizedScalarInstructionKind::BooleanNot { .. }
                | LegalizedScalarInstructionKind::IntegerWiden { .. }
                | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                | LegalizedScalarInstructionKind::ScalarSelect { .. }
                | LegalizedScalarInstructionKind::ScalarClassify { .. }
                | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
                | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                | LegalizedScalarInstructionKind::Call(_)
                | LegalizedScalarInstructionKind::BoundarySettlement(_)
                | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingConvert { .. }
                | LegalizedScalarInstructionKind::WrappingAdd { .. }
                | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactBinary { .. }
                | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                | LegalizedScalarInstructionKind::BitwiseOr { .. }
                | LegalizedScalarInstructionKind::BitwiseXor { .. }
                | LegalizedScalarInstructionKind::BitwiseNot { .. }
                | LegalizedScalarInstructionKind::BitOp { .. }
                | LegalizedScalarInstructionKind::Compare { .. } => None,
            };
            if let Some((obligation, accepted_fact, kind)) = backed_entry {
                let (origin_machine, _) = inlined_origins
                    .map(|origins| {
                        origins.resolve_operation(function.machine, instruction.operation)
                    })
                    .unwrap_or((function.machine, instruction.operation));
                origin_obligations.push((origin_machine, obligation));
                backed.push(BackedNonExactFact {
                    machine: function.machine,
                    obligation,
                    accepted_fact,
                    kind,
                });
            }
        }
    }
    sort_if_needed(&mut backed);
    backed.dedup();
    (backed, origin_obligations)
}
