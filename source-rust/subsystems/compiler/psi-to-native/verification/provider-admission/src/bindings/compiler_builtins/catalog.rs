// Sealed conversion from `CompilerIntrinsicExecutionIdentity` to the local
// `CompilerBuiltinExecution` catalog.
//
// `SettledCompilerBuiltin` has no public constructor, so provider proposals and
// private access lifecycles both settle through this exhaustive mapping rather
// than a policy guard beside an independently built catalog entry. Format-free
// custody identities use the Psi-published `boundary_format` while format-bearing
// builtin symbols use their own IEEE format; admission still rejoins the
// complete boundary signature independently.

use native_intrinsics::CompilerIntrinsicExecutionIdentity;
use target_vocabulary::CompilerBuiltinExecution;

/// ```compile_fail
/// let forged = provider_admission::SettledCompilerBuiltin(
///     target_vocabulary::CompilerBuiltinExecution::HostedReadByte,
/// );
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SettledCompilerBuiltin(CompilerBuiltinExecution);

impl SettledCompilerBuiltin {
    pub(crate) fn from_identity(
        identity: CompilerIntrinsicExecutionIdentity,
        boundary: semantic_vocabulary::BoundaryMachineId,
        boundary_format: Option<semantic_vocabulary::IeeeFloatFormat>,
    ) -> Option<Self> {
        compiler_builtin_execution(identity, boundary, boundary_format).map(Self)
    }

    pub const fn execution(self) -> CompilerBuiltinExecution {
        self.0
    }
}

fn compiler_builtin_execution(
    identity: CompilerIntrinsicExecutionIdentity,
    boundary: semantic_vocabulary::BoundaryMachineId,
    boundary_format: Option<semantic_vocabulary::IeeeFloatFormat>,
) -> Option<CompilerBuiltinExecution> {
    match identity {
        CompilerIntrinsicExecutionIdentity::TaskRegisterActivate
        | CompilerIntrinsicExecutionIdentity::TaskRegisterRead
        | CompilerIntrinsicExecutionIdentity::SegmentReload(_)
        | CompilerIntrinsicExecutionIdentity::SegmentRead(_) => None,
        CompilerIntrinsicExecutionIdentity::StaticInterrupt(operation) => {
            Some(CompilerBuiltinExecution::StaticInterrupt {
                boundary,
                operation,
            })
        }
        CompilerIntrinsicExecutionIdentity::AccessLifecycle(operation) => {
            Some(CompilerBuiltinExecution::AccessLifecycle {
                boundary,
                operation,
            })
        }
        CompilerIntrinsicExecutionIdentity::FixedActivation(operation) => Some(
            CompilerBuiltinExecution::FixedActivation(target_vocabulary::FixedActivationBinding {
                boundary,
                operation,
            }),
        ),
        CompilerIntrinsicExecutionIdentity::EmptyRunRelease => {
            Some(CompilerBuiltinExecution::EmptyRunRelease)
        }
        CompilerIntrinsicExecutionIdentity::RunPartition(operation) => {
            Some(CompilerBuiltinExecution::RunPartition(operation))
        }
        CompilerIntrinsicExecutionIdentity::RunSlice(operation) => {
            Some(CompilerBuiltinExecution::RunSlice(operation))
        }
        CompilerIntrinsicExecutionIdentity::ByteRun(operation) => {
            Some(CompilerBuiltinExecution::ByteRun(operation))
        }
        CompilerIntrinsicExecutionIdentity::ZeroedRun => Some(CompilerBuiltinExecution::ZeroedRun),
        CompilerIntrinsicExecutionIdentity::ProgramImageRetainedSuffixStart => {
            Some(CompilerBuiltinExecution::ProgramImageRetainedSuffixStart)
        }
        CompilerIntrinsicExecutionIdentity::WasmMemoryGrow => {
            Some(CompilerBuiltinExecution::WasmMemoryGrow)
        }
        CompilerIntrinsicExecutionIdentity::WasmAtomicWait32 => {
            Some(CompilerBuiltinExecution::WasmAtomicWait32)
        }
        CompilerIntrinsicExecutionIdentity::WasmAtomicWait64 => {
            Some(CompilerBuiltinExecution::WasmAtomicWait64)
        }
        CompilerIntrinsicExecutionIdentity::WasmAtomicNotify => {
            Some(CompilerBuiltinExecution::WasmAtomicNotify)
        }
        CompilerIntrinsicExecutionIdentity::ProgramStorageEntry => {
            Some(CompilerBuiltinExecution::ProgramStorageEntry)
        }
        CompilerIntrinsicExecutionIdentity::HostedExitProcessI32 => {
            Some(CompilerBuiltinExecution::HostedExitProcessI32)
        }
        CompilerIntrinsicExecutionIdentity::HostedWriteByteI32 => {
            Some(CompilerBuiltinExecution::HostedWriteByteI32)
        }
        CompilerIntrinsicExecutionIdentity::AccessorScalarAccess {
            contract,
            placement_commitment,
            access_slot,
            operation,
        } => Some(CompilerBuiltinExecution::AccessorScalarAccess {
            contract,
            placement_commitment,
            access_slot,
            operation: match operation {
                native_intrinsics::CompilerAccessorScalarOperation::Read => {
                    terminal_psi::TerminalAccessorKind::Read
                }
                native_intrinsics::CompilerAccessorScalarOperation::Take => {
                    terminal_psi::TerminalAccessorKind::Take
                }
                native_intrinsics::CompilerAccessorScalarOperation::Write => {
                    terminal_psi::TerminalAccessorKind::Write
                }
                native_intrinsics::CompilerAccessorScalarOperation::Swap => {
                    terminal_psi::TerminalAccessorKind::Swap
                }
            },
        }),
        CompilerIntrinsicExecutionIdentity::HostedReadByte => {
            Some(CompilerBuiltinExecution::HostedReadByte)
        }
        numeric @ (CompilerIntrinsicExecutionIdentity::BuiltinFunction(_)
        | CompilerIntrinsicExecutionIdentity::PrimitiveFloatBinary { .. }
        | CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison { .. }
        | CompilerIntrinsicExecutionIdentity::NamedFloatNegation(_)
        | CompilerIntrinsicExecutionIdentity::NamedFloatConversion { .. }) => {
            numeric_intrinsic_admission::catalog_realization(numeric, boundary_format).map(
                |realization| CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
                    operation: realization.operation,
                    format: realization.format,
                },
            )
        }
    }
}

#[cfg(test)]
mod integer_width_tests {
    use super::*;
    use native_intrinsics::CompilerNumericType;
    use numerics::{arithmetic::ArithmeticDomain, integer_carrier::FixedInteger};

    #[test]
    fn integer_width_native_conversion_requires_an_exact_supported_carrier() {
        let boundary = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
        for (width, supported) in [(13, false), (32, true), (64, true), (257, false)] {
            let meaning = CompilerIntrinsicExecutionIdentity::NamedFloatConversion {
                source: CompilerNumericType::Integer(FixedInteger::unsigned(width)),
                target: CompilerNumericType::F32,
                domain: ArithmeticDomain::Exact,
            };
            assert_eq!(
                compiler_builtin_execution(meaning, boundary, None).is_some(),
                supported
            );
        }
    }

    #[test]
    fn non_catalog_and_private_lifecycle_identities_cannot_settle_as_ordinary_builtins() {
        let boundary = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
        // Register/segment operations are not in the closed native builtin catalog.
        for non_catalog in [
            CompilerIntrinsicExecutionIdentity::TaskRegisterActivate,
            CompilerIntrinsicExecutionIdentity::TaskRegisterRead,
            CompilerIntrinsicExecutionIdentity::SegmentReload(
                language_core::descriptor_tables::SegmentReload::Data,
            ),
            CompilerIntrinsicExecutionIdentity::SegmentRead(
                language_core::descriptor_tables::SegmentRegister::Code,
            ),
        ] {
            assert!(
                SettledCompilerBuiltin::from_identity(non_catalog, boundary, None).is_none(),
                "non-catalog identity {non_catalog:?} must not settle"
            );
        }
        // Retired byte-read intrinsic has no supported target realization.
        assert!(
            !target_vocabulary::HostedReadByteRealization::supports_target(
                target::TargetProfile::LinuxX64.native_target()
            )
        );
        assert!(
            !target_vocabulary::HostedReadByteRealization::supports_target(
                target::TargetProfile::MacosArm64.native_target()
            )
        );
        assert!(
            !target_vocabulary::HostedReadByteRealization::supports_target(
                target::TargetProfile::WindowsX64.native_target()
            )
        );
    }
}
