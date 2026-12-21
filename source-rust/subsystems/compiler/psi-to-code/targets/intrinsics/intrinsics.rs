// We define the canonical identity and byte encoding for every built-in
// operation that crosses a native boundary (`CompilerIntrinsicExecutionIdentity`).
// Both native lowering and receipt/boundary-coverage accounting hash or compare
// the exact byte vector returned by `compiler_intrinsic_execution_identity_bytes`
// so both sides agree on the operation family, numeric format, arithmetic domain,
// or placed scalar accessor contract.
//
// Each encoded identity begins with a fixed 8-byte header whose byte 0 is a
// stable `IntrinsicTag` discriminant and bytes 1..8 carry sub-operation codes
// or a big-endian builtin ordinal, followed by variable-length payload bytes
// (contract digests, placement commitments, or canonical numeric-type encodings)
// for compound variants.

// We only model intrinsic identity and canonical byte serialization here.
// Dispatch, lowering, and target-specific instruction selection live in the
// per-ISA crates under `targets/`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerIntrinsicExecutionIdentity {
    FixedActivation(language_core::sealed_intrinsics::ActivationOperation),
    StaticInterrupt(language_core::static_interrupts::StaticInterruptOperation),
    HostedExitProcessI32,
    TaskRegisterActivate,
    TaskRegisterRead,
    SegmentReload(terminal_psi::SegmentReload),
    SegmentRead(terminal_psi::SegmentRegister),
    HostedWriteByteI32,
    ProgramImageRetainedSuffixStart,
    WasmMemoryGrow,
    WasmAtomicWait32,
    WasmAtomicWait64,
    WasmAtomicNotify,
    AlphaConsoleReadByte,
    AlphaConsoleWriteByte,
    ProgramStorageEntry,
    AccessLifecycle(terminal_psi::TerminalAccessLifecycleOperation),
    EmptyRunRelease,
    RunPartition(language_core::sealed_intrinsics::RunPartitionOperation),
    RunSlice(language_core::sealed_intrinsics::RunSliceOperation),
    ByteRun(language_core::sealed_intrinsics::ByteRunOperation),
    ZeroedRun,
    CoreResident(language_core::sealed_intrinsics::CoreResidentOperation),
    CoreResidentPinnedFieldMut,
    CoreEach(language_core::sealed_intrinsics::CoreEachOperation),
    AccessorScalarAccess {
        contract: [u8; 32], // Domain-separated BLAKE3 digest from `compiler_accessor_scalar_contract_identity`.
        placement_commitment: [u8; 32], // Hash binding the scalar's physical placement within its container.
        access_slot: u32,               // Zero-based slot index within the placed contract.
        operation: CompilerAccessorScalarOperation,
    },
    BuiltinFunction(language_core::BuiltinFunction),
    PrimitiveFloatBinary {
        operation: CompilerPrimitiveFloatBinaryOperation,
        format: numerics::intrinsics::FloatFormat,
    },
    PrimitiveIntegerComparison {
        operation: CompilerPrimitiveIntegerComparisonOperation,
        integer_type: CompilerNumericType,
    },
    NamedFloatNegation(numerics::intrinsics::FloatFormat),
    NamedFloatConversion {
        source: CompilerNumericType,
        target: CompilerNumericType,
        domain: numerics::arithmetic::ArithmeticDomain,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerAccessorScalarOperation {
    Read,
    Take,
    Write,
    Swap,
}

impl From<numerics::intrinsics::NumericIntrinsic> for CompilerIntrinsicExecutionIdentity {
    fn from(meaning: numerics::intrinsics::NumericIntrinsic) -> Self {
        use numerics::intrinsics::NumericIntrinsic as Meaning;
        match meaning {
            Meaning::Builtin { function, .. } => Self::BuiltinFunction(function),
            Meaning::FloatBinary { operation, format } => {
                Self::PrimitiveFloatBinary { operation, format }
            }
            Meaning::IntegerComparison {
                operation,
                integer_type,
            } => Self::PrimitiveIntegerComparison {
                operation,
                integer_type,
            },
            Meaning::Negation(format) => Self::NamedFloatNegation(format),
            Meaning::Conversion {
                source,
                target,
                domain,
            } => Self::NamedFloatConversion {
                source,
                target,
                domain,
            },
        }
    }
}

impl CompilerIntrinsicExecutionIdentity {
    pub const fn is_numeric(self) -> bool {
        matches!(
            self,
            Self::PrimitiveFloatBinary { .. }
                | Self::PrimitiveIntegerComparison { .. }
                | Self::NamedFloatNegation(_)
                | Self::NamedFloatConversion { .. }
        ) || matches!(self, Self::BuiltinFunction(function) if function.is_float_family())
    }

    pub const fn checked_register(operation: terminal_psi::RegisterOperation) -> Option<Self> {
        use language_core::BuiltinFunction as B;
        use language_core::inline_assembly::AsmControlRegister as C;
        use terminal_psi::{RegisterOperation as O, SystemRegister as R};
        let function = match operation {
            O::TaskRegisterActivate => return Some(Self::TaskRegisterActivate),
            O::TaskRegisterRead => return Some(Self::TaskRegisterRead),
            O::SegmentReload(kind) => return Some(Self::SegmentReload(kind)),
            O::SegmentRead(register) => return Some(Self::SegmentRead(register)),
            O::CpuPause => B::CpuPause,
            O::PrefetchRead { streaming: false } => B::PrefetchReadT0,
            O::PrefetchRead { streaming: true } => B::PrefetchReadNta,
            O::ProcessorHalt => B::AsmHlt,
            O::SwapGsBase => B::AsmSwapGs,
            O::SoftwareInterrupt(_) => B::AsmSoftwareInterrupt,
            O::MemoryFence(kind) => match kind {
                terminal_psi::MemoryFenceKind::Load => B::AsmLoadFence,
                terminal_psi::MemoryFenceKind::Store => B::AsmStoreFence,
                terminal_psi::MemoryFenceKind::Full => B::AsmFullFence,
                terminal_psi::MemoryFenceKind::Aarch64Load => B::AsmAarch64LoadFence,
                terminal_psi::MemoryFenceKind::Aarch64Store => B::AsmAarch64StoreFence,
                terminal_psi::MemoryFenceKind::Aarch64Full => B::AsmAarch64FullFence,
            },
            O::InterruptControl(
                language_core::inline_assembly::AsmInterruptControlKind::Disable,
            ) => B::AsmDisableInterrupts,
            O::InterruptControl(
                language_core::inline_assembly::AsmInterruptControlKind::Enable,
            ) => B::AsmEnableInterrupts,
            O::GlobalDescriptorTable(terminal_psi::GlobalDescriptorTableOperation::Store) => {
                B::AsmStoreGdtr
            }
            O::GlobalDescriptorTable(terminal_psi::GlobalDescriptorTableOperation::Load) => {
                B::AsmLoadGdtr
            }
            O::FxState(terminal_psi::FxStateOperation::Save) => B::AsmFxSave64,
            O::FxState(terminal_psi::FxStateOperation::Restore) => B::AsmFxRstor64,
            O::PrivilegeExit(
                terminal_psi::PrivilegeExitKind::InterruptReturn
                | terminal_psi::PrivilegeExitKind::InterruptReturnFullContext,
            ) => B::AsmInterruptReturn,
            O::PrivilegeExit(
                terminal_psi::PrivilegeExitKind::SystemReturn
                | terminal_psi::PrivilegeExitKind::SystemReturnFullContext,
            ) => B::AsmSystemReturn,
            O::PortRead => B::AsmPortIn,
            O::PortWrite => B::AsmPortOut,
            O::PortRead16 => B::AsmPortIn16,
            O::PortWrite16 => B::AsmPortOut16,
            O::PortRead32 => B::AsmPortIn32,
            O::PortWrite32 => B::AsmPortOut32,
            O::ModelSpecificRead => B::AsmReadMsr,
            O::ModelSpecificWrite | O::ModelSpecificEntryWrite => B::AsmWriteMsr,
            O::CpuFeatureProbe(_) => return None,
            O::TimeStampCounterRead => B::AsmReadTsc,
            O::SystemRead(register) => match register {
                R::Control(C::Cr0) => B::AsmReadCr0,
                R::Control(C::Cr2) => B::AsmReadCr2,
                R::Control(C::Cr3) => B::AsmReadCr3,
                R::Control(C::Cr4) => B::AsmReadCr4,
                R::SctlrEl1 => B::AsmReadSctlrEl1,
                R::TcrEl1 => B::AsmReadTcrEl1,
                R::Ttbr0El1 => B::AsmReadTtbr0El1,
                R::Ttbr1El1 => B::AsmReadTtbr1El1,
                R::MairEl1 => B::AsmReadMairEl1,
                R::VbarEl1 => B::AsmReadVbarEl1,
                R::TpidrEl1 => B::AsmReadTpidrEl1,
                R::EsrEl1 => B::AsmReadEsrEl1,
                R::FarEl1 => B::AsmReadFarEl1,
                R::Rflags => B::AsmSnapshotFlags,
            },
            O::SystemWrite(register) => match register {
                R::Control(C::Cr0) => B::AsmWriteCr0,
                R::Control(C::Cr3) => B::AsmWriteCr3,
                R::Control(C::Cr4) => B::AsmWriteCr4,
                R::Control(C::Cr2) => return None,
                R::SctlrEl1 => B::AsmWriteSctlrEl1,
                R::TcrEl1 => B::AsmWriteTcrEl1,
                R::Ttbr0El1 => B::AsmWriteTtbr0El1,
                R::Ttbr1El1 => B::AsmWriteTtbr1El1,
                R::MairEl1 => B::AsmWriteMairEl1,
                R::VbarEl1 => B::AsmWriteVbarEl1,
                R::TpidrEl1 => B::AsmWriteTpidrEl1,
                R::Rflags => B::AsmRestoreFlags,
                R::EsrEl1 | R::FarEl1 => return None,
            },
        };
        Some(Self::BuiltinFunction(function))
    }
}

pub fn compiler_accessor_scalar_contract_identity(
    schema: semantic_vocabulary::provider_identity::ServiceSchemaDigest,
    placement_commitment: [u8; 32],
    access_slot: u32,
    operation: CompilerAccessorScalarOperation,
) -> [u8; 32] {
    const DOMAIN: &[u8; 38] = b"omega.sealed-placed-scalar-catalog.v1\0";
    // Fixed 107-byte preimage hits `wire::crypto::blake3::hash`'s single-chunk
    // fast path without zeroing a 1.8 KiB streaming `Hasher` stack.
    let mut input = [0_u8; 107];
    input[..38].copy_from_slice(DOMAIN);
    input[38..70].copy_from_slice(schema.as_bytes());
    input[70..102].copy_from_slice(&placement_commitment);
    input[102..106].copy_from_slice(&access_slot.to_be_bytes());
    input[106] = match operation {
        CompilerAccessorScalarOperation::Read => 0,
        CompilerAccessorScalarOperation::Take => 1,
        CompilerAccessorScalarOperation::Write => 2,
        CompilerAccessorScalarOperation::Swap => 3,
    };
    wire::crypto::blake3::hash(&input).into()
}

// @Volatile: byte 0 identifies the operation family in both native receipts
// and boundary coverage identities. Never reuse or renumber published
// discriminants; retired tags (6 and 16) must stay unassigned.
#[repr(u8)]
enum IntrinsicTag {
    HostedExitProcessI32 = 0,
    BuiltinFunction = 1,
    PrimitiveFloatBinary = 2,
    NamedFloatNegation = 3,
    NamedFloatConversion = 4,
    HostedWriteByteI32 = 5,
    // Tag 6 is retired (former hosted byte-read intrinsic) and remains unassigned.
    PrimitiveIntegerComparison = 7,
    AccessorScalarAccess = 8,
    ProgramImageRetainedSuffixStart = 9,
    ProgramStorageEntry = 10,
    AccessLifecycle = 11,
    TaskRegisterActivate = 12,
    TaskRegisterRead = 13,
    SegmentReload = 14,
    SegmentRead = 15,
    // Tag 16 formerly meant either interrupt installation or empty-run release.
    StaticInterrupt = 17,
    EmptyRunRelease = 18,
    FixedActivation = 19,
    RunPartition = 20,
    RunSlice = 21,
    ByteRun = 22,
    ZeroedRun = 23,
    WasmMemoryGrow = 24,
    WasmAtomicWait32 = 25,
    WasmAtomicWait64 = 26,
    WasmAtomicNotify = 27,
    AlphaConsoleReadByte = 28,
    AlphaConsoleWriteByte = 29,
    CoreResident = 30,
    CoreResidentPinnedFieldMut = 31,
    CoreEach = 32,
}

pub fn compiler_intrinsic_execution_identity_bytes(
    identity: CompilerIntrinsicExecutionIdentity,
) -> Vec<u8> {
    use CompilerIntrinsicExecutionIdentity as Execution;

    let capacity = match identity {
        Execution::AccessorScalarAccess { .. } => 76,
        Execution::PrimitiveIntegerComparison { .. } => 18,
        Execution::NamedFloatConversion { .. } => 28,
        Execution::FixedActivation(_)
        | Execution::StaticInterrupt(_)
        | Execution::HostedExitProcessI32
        | Execution::TaskRegisterActivate
        | Execution::TaskRegisterRead
        | Execution::SegmentReload(_)
        | Execution::SegmentRead(_)
        | Execution::HostedWriteByteI32
        | Execution::ProgramImageRetainedSuffixStart
        | Execution::WasmMemoryGrow
        | Execution::WasmAtomicWait32
        | Execution::WasmAtomicWait64
        | Execution::WasmAtomicNotify
        | Execution::AlphaConsoleReadByte
        | Execution::AlphaConsoleWriteByte
        | Execution::ProgramStorageEntry
        | Execution::AccessLifecycle(_)
        | Execution::EmptyRunRelease
        | Execution::RunPartition(_)
        | Execution::RunSlice(_)
        | Execution::ByteRun(_)
        | Execution::ZeroedRun
        | Execution::CoreResident(_)
        | Execution::CoreResidentPinnedFieldMut
        | Execution::CoreEach(_)
        | Execution::BuiltinFunction(_)
        | Execution::PrimitiveFloatBinary { .. }
        | Execution::NamedFloatNegation(_) => 8,
    };
    let mut bytes = Vec::with_capacity(capacity);
    bytes.resize(8, 0);
    let tag = match identity {
        Execution::StaticInterrupt(operation) => {
            bytes[1] = operation.code();
            IntrinsicTag::StaticInterrupt
        }
        Execution::TaskRegisterActivate => IntrinsicTag::TaskRegisterActivate,
        Execution::TaskRegisterRead => IntrinsicTag::TaskRegisterRead,
        Execution::SegmentReload(kind) => {
            bytes[1] = kind.code();
            IntrinsicTag::SegmentReload
        }
        Execution::SegmentRead(register) => {
            bytes[1] = register.code();
            IntrinsicTag::SegmentRead
        }
        Execution::HostedExitProcessI32 => IntrinsicTag::HostedExitProcessI32,
        Execution::HostedWriteByteI32 => IntrinsicTag::HostedWriteByteI32,
        Execution::ProgramImageRetainedSuffixStart => IntrinsicTag::ProgramImageRetainedSuffixStart,
        Execution::WasmMemoryGrow => IntrinsicTag::WasmMemoryGrow,
        Execution::WasmAtomicWait32 => IntrinsicTag::WasmAtomicWait32,
        Execution::WasmAtomicWait64 => IntrinsicTag::WasmAtomicWait64,
        Execution::WasmAtomicNotify => IntrinsicTag::WasmAtomicNotify,
        Execution::AlphaConsoleReadByte => IntrinsicTag::AlphaConsoleReadByte,
        Execution::AlphaConsoleWriteByte => IntrinsicTag::AlphaConsoleWriteByte,
        Execution::ProgramStorageEntry => IntrinsicTag::ProgramStorageEntry,
        Execution::EmptyRunRelease => IntrinsicTag::EmptyRunRelease,
        Execution::RunPartition(operation) => {
            use language_core::sealed_intrinsics::RunPartitionOperation as Op;
            bytes[1] = match operation {
                Op::Split => 0,
                Op::Merge => 1,
            };
            IntrinsicTag::RunPartition
        }
        Execution::RunSlice(operation) => {
            use language_core::sealed_intrinsics::RunSliceOperation as Op;
            bytes[1] = match operation {
                Op::Shared => 0,
                Op::Mutable => 1,
            };
            IntrinsicTag::RunSlice
        }
        Execution::ByteRun(operation) => {
            use language_core::sealed_intrinsics::ByteRunOperation as Op;
            bytes[1] = match operation {
                Op::InitializeZeroedBytes => 0,
                Op::RetireByteRun => 1,
                Op::RetirePlainRun => 2,
            };
            IntrinsicTag::ByteRun
        }
        Execution::ZeroedRun => IntrinsicTag::ZeroedRun,
        Execution::FixedActivation(operation) => {
            use language_core::sealed_intrinsics::ActivationOperation as Op;
            bytes[1] = match operation {
                Op::Prepare => 0,
                Op::StepFixed => 1,
                Op::Park => 2,
                Op::Resume => 3,
                Op::ParkShared => 4,
                Op::ParkMutable => 5,
                Op::OpenLease => 6,
                Op::LeaseGet => 7,
                Op::LeaseGetMutable => 8,
                Op::ResumeLease => 9,
                Op::StepFixedProgress => 10,
                Op::StepSplit => 11,
                Op::StepSplitProgress => 12,
            };
            IntrinsicTag::FixedActivation
        }
        Execution::AccessLifecycle(operation) => {
            bytes[1] = match operation {
                terminal_psi::TerminalAccessLifecycleOperation::Initialize => 0,
                terminal_psi::TerminalAccessLifecycleOperation::MoveOut => 1,
                terminal_psi::TerminalAccessLifecycleOperation::View => 2,
                terminal_psi::TerminalAccessLifecycleOperation::Relocate => 3,
            };
            IntrinsicTag::AccessLifecycle
        }
        Execution::AccessorScalarAccess {
            contract,
            placement_commitment,
            access_slot,
            operation,
        } => {
            bytes[1] = match operation {
                CompilerAccessorScalarOperation::Read => 0,
                CompilerAccessorScalarOperation::Take => 1,
                CompilerAccessorScalarOperation::Write => 2,
                CompilerAccessorScalarOperation::Swap => 3,
            };
            bytes.extend_from_slice(&contract);
            bytes.extend_from_slice(&placement_commitment);
            bytes.extend_from_slice(&access_slot.to_be_bytes());
            IntrinsicTag::AccessorScalarAccess
        }
        Execution::BuiltinFunction(function) => {
            bytes[1..5].copy_from_slice(&(function.ordinal() as u32).to_be_bytes());
            IntrinsicTag::BuiltinFunction
        }
        Execution::PrimitiveFloatBinary { operation, format } => {
            bytes[1] = primitive_float_operation_tag(operation);
            bytes[2] = float_format_tag(format);
            IntrinsicTag::PrimitiveFloatBinary
        }
        Execution::PrimitiveIntegerComparison {
            operation,
            integer_type,
        } => {
            bytes[1] = primitive_integer_comparison_operation_tag(operation);
            bytes.extend_from_slice(&integer_type.canonical_encoding());
            IntrinsicTag::PrimitiveIntegerComparison
        }
        Execution::NamedFloatNegation(format) => {
            bytes[1] = float_format_tag(format);
            IntrinsicTag::NamedFloatNegation
        }
        Execution::NamedFloatConversion {
            source,
            target,
            domain,
        } => {
            bytes[3] = arithmetic_domain_tag(domain);
            bytes.extend_from_slice(&source.canonical_encoding());
            bytes.extend_from_slice(&target.canonical_encoding());
            IntrinsicTag::NamedFloatConversion
        }
        Execution::CoreResident(operation) => {
            bytes[1] = operation as u8;
            IntrinsicTag::CoreResident
        }
        Execution::CoreResidentPinnedFieldMut => IntrinsicTag::CoreResidentPinnedFieldMut,
        Execution::CoreEach(operation) => {
            bytes[1] = operation as u8;
            IntrinsicTag::CoreEach
        }
    };
    bytes[0] = tag as u8;
    bytes
}

const fn float_format_tag(format: numerics::intrinsics::FloatFormat) -> u8 {
    match format {
        numerics::intrinsics::FloatFormat::F32 => 0,
        numerics::intrinsics::FloatFormat::F64 => 1,
    }
}

const fn arithmetic_domain_tag(domain: numerics::arithmetic::ArithmeticDomain) -> u8 {
    match domain {
        numerics::arithmetic::ArithmeticDomain::Exact => 0,
        numerics::arithmetic::ArithmeticDomain::Wrapping => 1,
        numerics::arithmetic::ArithmeticDomain::Saturating => 2,
        numerics::arithmetic::ArithmeticDomain::Trapping => 3,
    }
}

pub use numerics::intrinsics::NumericType as CompilerNumericType;
pub use numerics::intrinsics::PrimitiveFloatBinaryOperation as CompilerPrimitiveFloatBinaryOperation;
pub use numerics::intrinsics::PrimitiveIntegerComparisonOperation as CompilerPrimitiveIntegerComparisonOperation;
pub use numerics::intrinsics::primitive_float_operation_tag;
pub use numerics::intrinsics::primitive_integer_comparison_operation_tag;

#[cfg(test)]
mod tests {
    use super::{
        CompilerIntrinsicExecutionIdentity as Intrinsic,
        compiler_intrinsic_execution_identity_bytes,
    };
    use language_core::static_interrupts::StaticInterruptOperation;

    #[test]
    fn interrupt_and_release_identities_retire_the_ambiguous_encoding() {
        let retired = [16, 0, 0, 0, 0, 0, 0, 0];
        let operations = StaticInterruptOperation::ALL
            .into_iter()
            .map(Intrinsic::StaticInterrupt)
            .chain([Intrinsic::EmptyRunRelease]);
        let mut seen = Vec::new();
        for operation in operations {
            let encoded = compiler_intrinsic_execution_identity_bytes(operation);
            assert_ne!(encoded, retired);
            assert!(
                !seen.contains(&encoded),
                "duplicate identity for {operation:?}"
            );
            seen.push(encoded);
        }
    }

    #[test]
    fn retired_tag_six_leaves_adjacent_discriminants_stable() {
        let write_byte = compiler_intrinsic_execution_identity_bytes(Intrinsic::HostedWriteByteI32);
        let comparison =
            compiler_intrinsic_execution_identity_bytes(Intrinsic::PrimitiveIntegerComparison {
                operation: super::CompilerPrimitiveIntegerComparisonOperation::ALL[0],
                integer_type: super::CompilerNumericType::Integer(
                    numerics::integer_carrier::FixedInteger::new(
                        numerics::integer_carrier::IntegerSign::Signed,
                        32,
                    )
                    .expect("32-bit signed integer"),
                ),
            });
        let interrupt = compiler_intrinsic_execution_identity_bytes(Intrinsic::StaticInterrupt(
            StaticInterruptOperation::ALL[0],
        ));
        assert_eq!(write_byte[0], 5);
        assert_eq!(comparison[0], 7);
        assert_eq!(interrupt[0], 17);
    }
}
