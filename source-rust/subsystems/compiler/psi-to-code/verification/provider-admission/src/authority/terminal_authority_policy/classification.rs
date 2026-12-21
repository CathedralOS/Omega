// Enumerates the closed non-parameterized compiler-intrinsic policy roster and
// classifies each intrinsic into its host `TerminalAuthorityDisposition`.

use std::sync::OnceLock;

use language_core::BuiltinFunction;
use native_intrinsics::{
    CompilerIntrinsicExecutionIdentity, CompilerPrimitiveFloatBinaryOperation,
    primitive_float_operation_tag,
};
use numeric_literals::FloatFormat;
use semantic_vocabulary::{TerminalAuthorityClass, TerminalAuthorityDisposition};

use super::UnclassifiedTerminalMechanism;

// 115 fixed non-builtin intrinsics plus every runtime `BuiltinFunction`
// (excluding source special forms); asserted against `closed_policy_mechanisms().len()`.
pub(super) const CLOSED_POLICY_ROW_COUNT: u32 = {
    let mut count = 115;
    let mut ordinal = 0;
    while ordinal < BuiltinFunction::COUNT {
        if !BuiltinFunction::ALL[ordinal].0.is_source_special_form() {
            count += 1;
        }
        ordinal += 1;
    }
    count
};
const FLOAT_FORMATS: [FloatFormat; 2] = [FloatFormat::F32, FloatFormat::F64];

pub(super) fn committed_policy_mechanisms() -> &'static [CompilerIntrinsicExecutionIdentity] {
    static MECHANISMS: OnceLock<Vec<CompilerIntrinsicExecutionIdentity>> = OnceLock::new();
    MECHANISMS.get_or_init(closed_policy_mechanisms)
}

pub(super) fn closed_policy_mechanisms() -> Vec<CompilerIntrinsicExecutionIdentity> {
    let mut mechanisms = Vec::with_capacity(CLOSED_POLICY_ROW_COUNT as usize);
    mechanisms.extend(
        language_core::static_interrupts::StaticInterruptOperation::ALL
            .map(CompilerIntrinsicExecutionIdentity::StaticInterrupt),
    );
    mechanisms.push(CompilerIntrinsicExecutionIdentity::HostedExitProcessI32);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::HostedWriteByteI32);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::ProgramImageRetainedSuffixStart);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::WasmMemoryGrow);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::WasmAtomicWait32);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::WasmAtomicWait64);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::WasmAtomicNotify);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::AlphaConsoleReadByte);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::AlphaConsoleWriteByte);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::ProgramStorageEntry);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::EmptyRunRelease);
    use language_core::sealed_intrinsics::RunPartitionOperation as PartitionOp;
    mechanisms.extend(
        [PartitionOp::Split, PartitionOp::Merge]
            .map(CompilerIntrinsicExecutionIdentity::RunPartition),
    );
    use language_core::sealed_intrinsics::RunSliceOperation as SliceOp;
    mechanisms.extend(
        [SliceOp::Shared, SliceOp::Mutable].map(CompilerIntrinsicExecutionIdentity::RunSlice),
    );
    use language_core::sealed_intrinsics::ByteRunOperation as ByteRunOp;
    mechanisms.extend(
        [
            ByteRunOp::InitializeZeroedBytes,
            ByteRunOp::RetireByteRun,
            ByteRunOp::RetirePlainRun,
        ]
        .map(CompilerIntrinsicExecutionIdentity::ByteRun),
    );
    mechanisms.push(CompilerIntrinsicExecutionIdentity::ZeroedRun);
    use language_core::sealed_intrinsics::CoreResidentOperation as CoreResOp;
    mechanisms.extend(
        [
            CoreResOp::Initialize,
            CoreResOp::InitializePinned,
            CoreResOp::MoveOut,
            CoreResOp::DestroyTake,
            CoreResOp::BorrowShared,
            CoreResOp::BorrowMut,
            CoreResOp::BorrowPinnedMut,
            CoreResOp::PinnedAsRef,
            CoreResOp::StackBackingOpen,
            CoreResOp::StackBackingClose,
            CoreResOp::BorrowSlice,
            CoreResOp::BorrowSliceMut,
            CoreResOp::AdoptZeroed,
            CoreResOp::ZeroInitialize,
            CoreResOp::RetirePlain,
            CoreResOp::Relocate,
        ]
        .map(CompilerIntrinsicExecutionIdentity::CoreResident),
    );
    mechanisms.push(CompilerIntrinsicExecutionIdentity::CoreResidentPinnedFieldMut);
    mechanisms.extend(
        language_core::sealed_intrinsics::CoreEachOperation::ALL
            .map(CompilerIntrinsicExecutionIdentity::CoreEach),
    );
    use language_core::sealed_intrinsics::ActivationOperation as Op;
    mechanisms.extend(
        [
            Op::Prepare,
            Op::StepFixed,
            Op::StepFixedProgress,
            Op::StepSplit,
            Op::StepSplitProgress,
            Op::Park,
            Op::Resume,
            Op::ParkShared,
            Op::ParkMutable,
            Op::OpenLease,
            Op::LeaseGet,
            Op::LeaseGetMutable,
            Op::ResumeLease,
        ]
        .map(CompilerIntrinsicExecutionIdentity::FixedActivation),
    );
    mechanisms.push(CompilerIntrinsicExecutionIdentity::TaskRegisterActivate);
    mechanisms.push(CompilerIntrinsicExecutionIdentity::TaskRegisterRead);
    mechanisms.extend(
        [
            terminal_psi::SegmentReload::Code,
            terminal_psi::SegmentReload::Data,
        ]
        .map(CompilerIntrinsicExecutionIdentity::SegmentReload),
    );
    mechanisms.extend(
        [
            terminal_psi::SegmentRegister::Code,
            terminal_psi::SegmentRegister::Data,
            terminal_psi::SegmentRegister::Extra,
            terminal_psi::SegmentRegister::Stack,
            terminal_psi::SegmentRegister::Fs,
            terminal_psi::SegmentRegister::Gs,
        ]
        .map(CompilerIntrinsicExecutionIdentity::SegmentRead),
    );
    mechanisms.extend(
        [
            terminal_psi::TerminalAccessLifecycleOperation::Initialize,
            terminal_psi::TerminalAccessLifecycleOperation::MoveOut,
            terminal_psi::TerminalAccessLifecycleOperation::View,
            terminal_psi::TerminalAccessLifecycleOperation::Relocate,
        ]
        .map(CompilerIntrinsicExecutionIdentity::AccessLifecycle),
    );
    mechanisms.extend(
        BuiltinFunction::ALL
            .into_iter()
            // Source queries select their own lowering/evidence route. Installing
            // their declarations must not also admit runtime intrinsic providers.
            .filter(|(function, _)| !function.is_source_special_form())
            .map(|(function, _)| CompilerIntrinsicExecutionIdentity::BuiltinFunction(function)),
    );
    for operation in CompilerPrimitiveFloatBinaryOperation::ALL {
        for format in FLOAT_FORMATS {
            mechanisms.push(CompilerIntrinsicExecutionIdentity::PrimitiveFloatBinary {
                operation,
                format,
            });
        }
    }
    mechanisms.extend(
        FLOAT_FORMATS
            .into_iter()
            .map(CompilerIntrinsicExecutionIdentity::NamedFloatNegation),
    );
    assert_eq!(mechanisms.len(), CLOSED_POLICY_ROW_COUNT as usize);
    mechanisms
}

pub(super) fn classify_compiler_intrinsic(
    mechanism: CompilerIntrinsicExecutionIdentity,
) -> TerminalAuthorityDisposition {
    match mechanism {
        CompilerIntrinsicExecutionIdentity::StaticInterrupt(operation) => {
            if operation == language_core::static_interrupts::StaticInterruptOperation::Install {
                disposition([TerminalAuthorityClass::MachineControl])
            } else {
                empty_disposition()
            }
        }
        CompilerIntrinsicExecutionIdentity::ProgramStorageEntry
        | CompilerIntrinsicExecutionIdentity::FixedActivation(_)
        | CompilerIntrinsicExecutionIdentity::EmptyRunRelease
        | CompilerIntrinsicExecutionIdentity::RunPartition(_)
        | CompilerIntrinsicExecutionIdentity::RunSlice(_)
        | CompilerIntrinsicExecutionIdentity::ByteRun(_)
        | CompilerIntrinsicExecutionIdentity::ZeroedRun
        | CompilerIntrinsicExecutionIdentity::CoreResident(_)
        | CompilerIntrinsicExecutionIdentity::CoreResidentPinnedFieldMut
        | CompilerIntrinsicExecutionIdentity::CoreEach(_)
        | CompilerIntrinsicExecutionIdentity::AccessLifecycle(_)
        | CompilerIntrinsicExecutionIdentity::ProgramImageRetainedSuffixStart
        | CompilerIntrinsicExecutionIdentity::WasmMemoryGrow
        | CompilerIntrinsicExecutionIdentity::WasmAtomicWait32
        | CompilerIntrinsicExecutionIdentity::WasmAtomicWait64
        | CompilerIntrinsicExecutionIdentity::WasmAtomicNotify
        | CompilerIntrinsicExecutionIdentity::AccessorScalarAccess { .. } => empty_disposition(),
        CompilerIntrinsicExecutionIdentity::HostedExitProcessI32 => {
            disposition([TerminalAuthorityClass::ProcessTermination])
        }
        CompilerIntrinsicExecutionIdentity::HostedWriteByteI32
        | CompilerIntrinsicExecutionIdentity::AlphaConsoleWriteByte => {
            disposition([TerminalAuthorityClass::ProcessOutput])
        }
        CompilerIntrinsicExecutionIdentity::AlphaConsoleReadByte => {
            disposition([TerminalAuthorityClass::ProcessInput])
        }
        CompilerIntrinsicExecutionIdentity::TaskRegisterActivate
        | CompilerIntrinsicExecutionIdentity::TaskRegisterRead
        | CompilerIntrinsicExecutionIdentity::SegmentReload(_)
        | CompilerIntrinsicExecutionIdentity::SegmentRead(_) => {
            disposition([TerminalAuthorityClass::MachineControl])
        }
        CompilerIntrinsicExecutionIdentity::BuiltinFunction(function) => {
            classify_builtin_function(function)
        }
        CompilerIntrinsicExecutionIdentity::PrimitiveFloatBinary { operation, format } => {
            classify_primitive_float_binary(operation, format)
        }
        CompilerIntrinsicExecutionIdentity::NamedFloatNegation(format) => {
            classify_named_float_negation(format)
        }
        CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison { .. }
        | CompilerIntrinsicExecutionIdentity::NamedFloatConversion { .. } => empty_disposition(),
    }
}

pub(super) fn is_committed_policy_mechanism(mechanism: CompilerIntrinsicExecutionIdentity) -> bool {
    match mechanism {
        CompilerIntrinsicExecutionIdentity::StaticInterrupt(_)
        | CompilerIntrinsicExecutionIdentity::HostedExitProcessI32
        | CompilerIntrinsicExecutionIdentity::HostedWriteByteI32
        | CompilerIntrinsicExecutionIdentity::ProgramImageRetainedSuffixStart
        | CompilerIntrinsicExecutionIdentity::WasmMemoryGrow
        | CompilerIntrinsicExecutionIdentity::WasmAtomicWait32
        | CompilerIntrinsicExecutionIdentity::WasmAtomicWait64
        | CompilerIntrinsicExecutionIdentity::WasmAtomicNotify
        | CompilerIntrinsicExecutionIdentity::AlphaConsoleReadByte
        | CompilerIntrinsicExecutionIdentity::AlphaConsoleWriteByte
        | CompilerIntrinsicExecutionIdentity::ProgramStorageEntry
        | CompilerIntrinsicExecutionIdentity::EmptyRunRelease
        | CompilerIntrinsicExecutionIdentity::RunPartition(_)
        | CompilerIntrinsicExecutionIdentity::RunSlice(_)
        | CompilerIntrinsicExecutionIdentity::ByteRun(_)
        | CompilerIntrinsicExecutionIdentity::ZeroedRun
        | CompilerIntrinsicExecutionIdentity::CoreResident(_)
        | CompilerIntrinsicExecutionIdentity::CoreResidentPinnedFieldMut
        | CompilerIntrinsicExecutionIdentity::CoreEach(_)
        | CompilerIntrinsicExecutionIdentity::FixedActivation(_)
        | CompilerIntrinsicExecutionIdentity::TaskRegisterActivate
        | CompilerIntrinsicExecutionIdentity::TaskRegisterRead
        | CompilerIntrinsicExecutionIdentity::SegmentReload(_)
        | CompilerIntrinsicExecutionIdentity::SegmentRead(_)
        | CompilerIntrinsicExecutionIdentity::AccessLifecycle(_) => true,
        CompilerIntrinsicExecutionIdentity::BuiltinFunction(function) => {
            !function.is_source_special_form()
        }
        CompilerIntrinsicExecutionIdentity::PrimitiveFloatBinary { format, .. }
        | CompilerIntrinsicExecutionIdentity::NamedFloatNegation(format) => {
            matches!(format, FloatFormat::F32 | FloatFormat::F64)
        }
        CompilerIntrinsicExecutionIdentity::AccessorScalarAccess { .. }
        | CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison { .. }
        | CompilerIntrinsicExecutionIdentity::NamedFloatConversion { .. } => false,
    }
}

pub(super) fn classify_committed_intrinsic(
    mechanism: CompilerIntrinsicExecutionIdentity,
) -> Result<TerminalAuthorityDisposition, UnclassifiedTerminalMechanism> {
    if !is_committed_policy_mechanism(mechanism) {
        return Err(UnclassifiedTerminalMechanism {
            mechanism: mechanism.into(),
        });
    }
    Ok(classify_compiler_intrinsic(mechanism))
}

fn classify_primitive_float_binary(
    operation: CompilerPrimitiveFloatBinaryOperation,
    format: FloatFormat,
) -> TerminalAuthorityDisposition {
    let _closed_coordinates = (
        primitive_float_operation_tag(operation),
        float_format_tag(format),
    );
    empty_disposition()
}

fn classify_named_float_negation(format: FloatFormat) -> TerminalAuthorityDisposition {
    let _closed_format = float_format_tag(format);
    empty_disposition()
}

fn classify_builtin_function(function: BuiltinFunction) -> TerminalAuthorityDisposition {
    match function {
        BuiltinFunction::AsmDisableInterrupts | BuiltinFunction::AsmEnableInterrupts => {
            disposition([TerminalAuthorityClass::InterruptControl])
        }
        BuiltinFunction::AsmInterruptReturn
        | BuiltinFunction::AsmSystemReturn
        | BuiltinFunction::AsmSoftwareInterrupt => disposition([
            TerminalAuthorityClass::MachineControl,
            TerminalAuthorityClass::InterruptControl,
        ]),
        BuiltinFunction::AsmHlt
        | BuiltinFunction::AsmSwapGs
        | BuiltinFunction::AsmRestoreFlags
        | BuiltinFunction::AsmReadMsr
        | BuiltinFunction::AsmWriteMsr
        | BuiltinFunction::AsmReadCr0
        | BuiltinFunction::AsmReadCr2
        | BuiltinFunction::AsmReadCr3
        | BuiltinFunction::AsmReadCr4
        | BuiltinFunction::AsmWriteCr0
        | BuiltinFunction::AsmWriteCr3
        | BuiltinFunction::AsmWriteCr4
        | BuiltinFunction::AsmStoreGdtr
        | BuiltinFunction::AsmLoadGdtr
        | BuiltinFunction::AsmWriteBackInvalidate
        | BuiltinFunction::AsmInvalidate
        | BuiltinFunction::AsmWriteBackNoInvalidate
        | BuiltinFunction::AsmReadSctlrEl1
        | BuiltinFunction::AsmReadTcrEl1
        | BuiltinFunction::AsmReadTtbr0El1
        | BuiltinFunction::AsmReadTtbr1El1
        | BuiltinFunction::AsmReadMairEl1
        | BuiltinFunction::AsmReadVbarEl1
        | BuiltinFunction::AsmReadTpidrEl1
        | BuiltinFunction::AsmReadEsrEl1
        | BuiltinFunction::AsmReadFarEl1
        | BuiltinFunction::AsmWriteSctlrEl1
        | BuiltinFunction::AsmWriteTcrEl1
        | BuiltinFunction::AsmWriteTtbr0El1
        | BuiltinFunction::AsmWriteTtbr1El1
        | BuiltinFunction::AsmWriteMairEl1
        | BuiltinFunction::AsmWriteVbarEl1
        | BuiltinFunction::AsmWriteTpidrEl1 => {
            disposition([TerminalAuthorityClass::MachineControl])
        }
        BuiltinFunction::AsmPortOut
        | BuiltinFunction::AsmPortIn
        | BuiltinFunction::AsmPortOut16
        | BuiltinFunction::AsmPortIn16
        | BuiltinFunction::AsmPortOut32
        | BuiltinFunction::AsmPortIn32 => disposition([TerminalAuthorityClass::PortIo]),
        BuiltinFunction::FloatMaximum
        | BuiltinFunction::FloatMinimum
        | BuiltinFunction::FloatSquareRoot
        | BuiltinFunction::AsmLoadFence
        | BuiltinFunction::AsmStoreFence
        | BuiltinFunction::AsmFullFence
        | BuiltinFunction::AsmAarch64LoadFence
        | BuiltinFunction::AsmAarch64StoreFence
        | BuiltinFunction::AsmAarch64FullFence
        | BuiltinFunction::AsmSerialize
        | BuiltinFunction::AsmInstructionSyncBarrier
        | BuiltinFunction::AsmSpinPause
        | BuiltinFunction::AsmYieldHint
        | BuiltinFunction::AsmNop
        | BuiltinFunction::AsmWaitForEvent
        | BuiltinFunction::AsmWaitForInterrupt
        | BuiltinFunction::AsmSendEvent
        | BuiltinFunction::AsmSendEventLocal
        | BuiltinFunction::AsmSnapshotFlags
        | BuiltinFunction::CpuPause
        | BuiltinFunction::PrefetchReadT0
        | BuiltinFunction::PrefetchReadNta
        | BuiltinFunction::AsmReadTsc
        | BuiltinFunction::AsmFxSave64
        | BuiltinFunction::AsmFxRstor64
        | BuiltinFunction::FloatIsNan
        | BuiltinFunction::FloatMultiplyThenAddF32
        | BuiltinFunction::FloatMultiplyThenAddF64
        | BuiltinFunction::FloatFusedMultiplyAddF32
        | BuiltinFunction::FloatFusedMultiplyAddF64
        | BuiltinFunction::FloatIsFinite
        | BuiltinFunction::FloatIsInfinite
        | BuiltinFunction::FloatIsNormal
        | BuiltinFunction::FloatIsSubnormal
        | BuiltinFunction::FloatClassifyF32
        | BuiltinFunction::FloatClassifyF64
        | BuiltinFunction::ContentOld
        | BuiltinFunction::ContentSeparate
        | BuiltinFunction::MeasureRemainder
        | BuiltinFunction::IntegerEmbed
        | BuiltinFunction::LevelMaximum
        | BuiltinFunction::LevelSuccessor
        | BuiltinFunction::AddressOf
        | BuiltinFunction::CodeLayout
        | BuiltinFunction::QuotientLift
        | BuiltinFunction::QuotientDefine
        | BuiltinFunction::FloatAddTowardZeroF32
        | BuiltinFunction::FloatAddTowardZeroF64
        | BuiltinFunction::FloatAddTowardPositiveF32
        | BuiltinFunction::FloatAddTowardPositiveF64
        | BuiltinFunction::FloatAddTowardNegativeF32
        | BuiltinFunction::FloatAddTowardNegativeF64
        | BuiltinFunction::FloatSubtractTowardZeroF32
        | BuiltinFunction::FloatSubtractTowardZeroF64
        | BuiltinFunction::FloatSubtractTowardPositiveF32
        | BuiltinFunction::FloatSubtractTowardPositiveF64
        | BuiltinFunction::FloatSubtractTowardNegativeF32
        | BuiltinFunction::FloatSubtractTowardNegativeF64
        | BuiltinFunction::FloatMultiplyTowardZeroF32
        | BuiltinFunction::FloatMultiplyTowardZeroF64
        | BuiltinFunction::FloatMultiplyTowardPositiveF32
        | BuiltinFunction::FloatMultiplyTowardPositiveF64
        | BuiltinFunction::FloatMultiplyTowardNegativeF32
        | BuiltinFunction::FloatMultiplyTowardNegativeF64
        | BuiltinFunction::FloatDivideTowardZeroF32
        | BuiltinFunction::FloatDivideTowardZeroF64
        | BuiltinFunction::FloatDivideTowardPositiveF32
        | BuiltinFunction::FloatDivideTowardPositiveF64
        | BuiltinFunction::FloatDivideTowardNegativeF32
        | BuiltinFunction::FloatDivideTowardNegativeF64
        | BuiltinFunction::FloatSqrtTowardZeroF32
        | BuiltinFunction::FloatSqrtTowardZeroF64
        | BuiltinFunction::FloatSqrtTowardPositiveF32
        | BuiltinFunction::FloatSqrtTowardPositiveF64
        | BuiltinFunction::FloatSqrtTowardNegativeF32
        | BuiltinFunction::FloatSqrtTowardNegativeF64
        | BuiltinFunction::FloatFusedMultiplyAddTowardZeroF32
        | BuiltinFunction::FloatFusedMultiplyAddTowardZeroF64
        | BuiltinFunction::FloatFusedMultiplyAddTowardPositiveF32
        | BuiltinFunction::FloatFusedMultiplyAddTowardPositiveF64
        | BuiltinFunction::FloatFusedMultiplyAddTowardNegativeF32
        | BuiltinFunction::FloatFusedMultiplyAddTowardNegativeF64 => empty_disposition(),
    }
}

fn disposition<const N: usize>(
    classes: [TerminalAuthorityClass; N],
) -> TerminalAuthorityDisposition {
    TerminalAuthorityDisposition::from_classes(classes)
}

fn empty_disposition() -> TerminalAuthorityDisposition {
    disposition([])
}

const fn float_format_tag(format: FloatFormat) -> u8 {
    match format {
        FloatFormat::F32 => 0,
        FloatFormat::F64 => 1,
    }
}
