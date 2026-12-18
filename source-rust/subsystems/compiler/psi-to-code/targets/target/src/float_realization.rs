/*
Each hosted target declares how it realizes every canonical `f32`/`f64`
operation, so float arithmetic no longer depends on a Build program choosing a
provider for 104 operator slots on every compile. The table is the target's
declaration under decision `target-realized-float-arithmetic`
(wiki/spec/language/numeric_values.md#target-realization-and-control-state).

An entry is one of three forms:
- a catalog intrinsic, naming the ISA feature it needs and the floating-control
  obligation it carries;
- a checked Omega machine satisfying the exact `FloatSemantics` contract,
  executed as an ordinary checked call with its real calling, storage and
  machine-state costs, plus its ISA and floating-control admissions;
- unsupported, naming the target constraint a rejecting program reports.

Contracts never vary: the operation keeps its `FloatSemantics` contract on
every target, and a target that cannot meet it declares the operation
unsupported rather than substituting another algorithm.
*/

use crate::TargetProfile;
use language_core::bundled_files::BundledFile;
pub use language_core::float_operations::{
    CANONICAL_FLOAT_OPERATIONS, CheckedFloatMachine, NumericOperationSupport,
    canonical_float_operation_name,
};

/// ISA feature required before emitting native code for a float operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatIsaAdmission {
    /// No floating-point hardware required (pure software implementation).
    None,
    /// Part of the target's baseline floating-point unit.
    Baseline,
    /// x86-64 scalar FMA: requires AVX and FMA3 support.
    X86AvxFma3,
}

impl FloatIsaAdmission {
    pub const fn report_name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Baseline => "baseline",
            Self::X86AvxFma3 => "avx+fma3",
        }
    }
}

/// Floating-point control state an implementation expects or restores.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatControlObligation {
    /// Does not rely on or modify floating-point control state.
    None,
    /// Runs under the canonical controls: nearest-even, gradual underflow,
    /// masked exceptions.
    CanonicalControls,
    /// Changes the rounding mode internally and restores canonical controls
    /// before the operation completes.
    DirectedRoundingRestored,
}

impl FloatControlObligation {
    pub const fn report_name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::CanonicalControls => "canonical-controls",
            Self::DirectedRoundingRestored => "directed-rounding-restored",
        }
    }
}

/// How one target implements a canonical float operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CanonicalFloatRealization {
    CatalogIntrinsic {
        isa: FloatIsaAdmission,
        controls: FloatControlObligation,
    },
    CheckedMachine {
        machine: CheckedFloatMachine,
        isa: FloatIsaAdmission,
        controls: FloatControlObligation,
    },
    Unsupported {
        constraint: &'static str,
    },
}

impl CanonicalFloatRealization {
    pub const fn isa_admission(self) -> Option<FloatIsaAdmission> {
        match self {
            Self::CatalogIntrinsic { isa, .. } | Self::CheckedMachine { isa, .. } => Some(isa),
            Self::Unsupported { .. } => None,
        }
    }

    /// Human-readable summary naming the implementation kind, ISA requirement,
    /// and floating-point control state.
    pub fn report_summary(self) -> String {
        match self {
            Self::CatalogIntrinsic { isa, controls } => format!(
                "catalog-intrinsic (isa: {}, controls: {})",
                isa.report_name(),
                controls.report_name(),
            ),
            Self::CheckedMachine {
                machine,
                isa,
                controls,
            } => format!(
                "checked-machine {} (isa: {}, controls: {})",
                machine.machine,
                isa.report_name(),
                controls.report_name(),
            ),
            Self::Unsupported { constraint } => format!("unsupported ({constraint})"),
        }
    }
}

impl TargetProfile {
    /// Target capability summary for source closure, without ABI details.
    pub fn numeric_source_capabilities(
        self,
    ) -> language_core::float_operations::NumericTargetCapabilities {
        let mut operations = Vec::with_capacity(CANONICAL_FLOAT_OPERATIONS.len());
        for declaration in language_core::float_operations::CANONICAL_FLOAT_DECLARATIONS {
            debug_assert_eq!(operations.len(), declaration.id.index());
            operations.push(match self.float_realization(declaration) {
                CanonicalFloatRealization::CatalogIntrinsic { .. } => {
                    NumericOperationSupport::CatalogIntrinsic
                }
                CanonicalFloatRealization::CheckedMachine { machine, .. } => {
                    NumericOperationSupport::CheckedMachine(machine)
                }
                CanonicalFloatRealization::Unsupported { constraint } => {
                    NumericOperationSupport::Unsupported(constraint)
                }
            });
        }
        language_core::float_operations::NumericTargetCapabilities {
            target: self.target_name(),
            operations,
        }
    }

    /// Returns how this target implements `requirement`, or `None` if not canonical.
    pub fn canonical_float_realization(
        self,
        requirement: &str,
    ) -> Option<CanonicalFloatRealization> {
        let declaration =
            language_core::float_operations::canonical_float_declaration(requirement)?;
        Some(self.float_realization(declaration))
    }

    pub const fn float_realization(
        self,
        declaration: language_core::float_operations::FloatDeclaration,
    ) -> CanonicalFloatRealization {
        let operation = declaration.kind;
        use language_core::float_operations::FloatOperationKind;
        let directed = matches!(
            operation,
            FloatOperationKind::Directed | FloatOperationKind::DirectedFused
        );
        let fused = matches!(
            operation,
            FloatOperationKind::Fused | FloatOperationKind::DirectedFused
        );
        let controls = if directed {
            FloatControlObligation::DirectedRoundingRestored
        } else {
            FloatControlObligation::CanonicalControls
        };
        let x86 = matches!(self, Self::LinuxX64 | Self::MacosX64 | Self::WindowsX64);
        let arm = matches!(
            self,
            Self::LinuxArm64 | Self::MacosArm64 | Self::WindowsArm64
        );
        let riscv = matches!(self, Self::LinuxRiscv64);
        let alpha = matches!(self, Self::AlphaBootstrap);
        let wasm = self.is_wasm();
        let controls = if alpha {
            FloatControlObligation::None
        } else {
            controls
        };
        let baseline_isa = if alpha {
            FloatIsaAdmission::None
        } else {
            FloatIsaAdmission::Baseline
        };
        let checked_controls = if alpha {
            FloatControlObligation::None
        } else {
            FloatControlObligation::CanonicalControls
        };
        if !(x86 || arm || riscv || alpha || wasm) {
            CanonicalFloatRealization::Unsupported {
                constraint: "the target declares no floating-point realization table",
            }
        } else if x86 && fused && directed {
            CanonicalFloatRealization::Unsupported {
                constraint: "the x86-64 scalar FMA provider admits nearest rounding only",
            }
        } else if wasm && directed {
            CanonicalFloatRealization::Unsupported {
                constraint: "the WebAssembly scalar float provider admits nearest rounding only",
            }
        } else if wasm && fused {
            CanonicalFloatRealization::Unsupported {
                constraint: "the WebAssembly scalar float provider does not admit fused multiply-add",
            }
        } else if matches!(operation, FloatOperationKind::MultiplyThenAddF32) {
            CanonicalFloatRealization::CheckedMachine {
                machine: CheckedFloatMachine {
                    file: BundledFile::CoreFloatOperations,
                    machine: "FloatSoftware::multiply_then_add_f32",
                },
                isa: baseline_isa,
                controls: checked_controls,
            }
        } else if matches!(operation, FloatOperationKind::MultiplyThenAddF64) {
            CanonicalFloatRealization::CheckedMachine {
                machine: CheckedFloatMachine {
                    file: BundledFile::CoreFloatOperations,
                    machine: "FloatSoftware::multiply_then_add_f64",
                },
                isa: baseline_isa,
                controls: checked_controls,
            }
        } else {
            CanonicalFloatRealization::CatalogIntrinsic {
                isa: if x86 && fused {
                    FloatIsaAdmission::X86AvxFma3
                } else {
                    baseline_isa
                },
                controls,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_hosted_target_classifies_every_canonical_operation() {
        for profile in [
            TargetProfile::LinuxArm64,
            TargetProfile::LinuxX64,
            TargetProfile::MacosArm64,
            TargetProfile::MacosX64,
            TargetProfile::WindowsX64,
            TargetProfile::WindowsArm64,
            TargetProfile::Wasm32Wasi,
            TargetProfile::Wasm32Freestanding,
            TargetProfile::Wasm32WasiP2,
            TargetProfile::Wasm64Wasi,
            TargetProfile::Wasm64Freestanding,
            TargetProfile::AlphaBootstrap,
        ] {
            for operation in CANONICAL_FLOAT_OPERATIONS {
                assert!(profile.canonical_float_realization(operation).is_some());
            }
        }
    }

    #[test]
    fn directed_fused_multiply_add_requires_a_supported_control_envelope() {
        let directed = "F64::fused_multiply_add_toward_zero(named(name(f64)))";
        assert!(matches!(
            TargetProfile::LinuxX64.canonical_float_realization(directed),
            Some(CanonicalFloatRealization::Unsupported { .. })
        ));
        assert_eq!(
            TargetProfile::LinuxArm64.canonical_float_realization(directed),
            Some(CanonicalFloatRealization::CatalogIntrinsic {
                isa: FloatIsaAdmission::Baseline,
                controls: FloatControlObligation::DirectedRoundingRestored,
            })
        );
        assert_eq!(
            TargetProfile::AlphaBootstrap.canonical_float_realization(directed),
            Some(CanonicalFloatRealization::CatalogIntrinsic {
                isa: FloatIsaAdmission::None,
                controls: FloatControlObligation::None,
            })
        );
        assert_eq!(
            TargetProfile::AlphaBootstrap.canonical_float_realization("F32::multiply_then_add"),
            Some(CanonicalFloatRealization::CheckedMachine {
                machine: CheckedFloatMachine {
                    file: BundledFile::CoreFloatOperations,
                    machine: "FloatSoftware::multiply_then_add_f32",
                },
                isa: FloatIsaAdmission::None,
                controls: FloatControlObligation::None,
            })
        );
        assert!(matches!(
            TargetProfile::LinuxArm64.canonical_float_realization("F64::divide_toward_zero"),
            Some(CanonicalFloatRealization::CatalogIntrinsic {
                controls: FloatControlObligation::DirectedRoundingRestored,
                ..
            })
        ));
    }

    #[test]
    fn multiply_then_add_uses_checked_omega_machine_realizations_distinct_from_fma() {
        for profile in [
            TargetProfile::LinuxX64,
            TargetProfile::WindowsX64,
            TargetProfile::LinuxArm64,
            TargetProfile::MacosArm64,
            TargetProfile::WindowsArm64,
            TargetProfile::Wasm32Wasi,
            TargetProfile::Wasm64Wasi,
            TargetProfile::Wasm32Freestanding,
            TargetProfile::Wasm64Freestanding,
        ] {
            let f32_entry = profile
                .canonical_float_realization("F32::multiply_then_add")
                .unwrap();
            assert_eq!(
                f32_entry,
                CanonicalFloatRealization::CheckedMachine {
                    machine: CheckedFloatMachine {
                        file: BundledFile::CoreFloatOperations,
                        machine: "FloatSoftware::multiply_then_add_f32",
                    },
                    isa: FloatIsaAdmission::Baseline,
                    controls: FloatControlObligation::CanonicalControls,
                }
            );
            assert_eq!(
                f32_entry.report_summary(),
                "checked-machine FloatSoftware::multiply_then_add_f32 (isa: baseline, controls: canonical-controls)"
            );
            let f64_entry = profile
                .canonical_float_realization("F64::multiply_then_add")
                .unwrap();
            assert_eq!(
                f64_entry,
                CanonicalFloatRealization::CheckedMachine {
                    machine: CheckedFloatMachine {
                        file: BundledFile::CoreFloatOperations,
                        machine: "FloatSoftware::multiply_then_add_f64",
                    },
                    isa: FloatIsaAdmission::Baseline,
                    controls: FloatControlObligation::CanonicalControls,
                }
            );
            if profile.is_wasm() {
                assert!(matches!(
                    profile.canonical_float_realization("F32::fused_multiply_add"),
                    Some(CanonicalFloatRealization::Unsupported { .. })
                ));
                assert!(matches!(
                    profile.canonical_float_realization("F64::divide_toward_zero"),
                    Some(CanonicalFloatRealization::Unsupported { .. })
                ));
                assert_eq!(
                    profile.canonical_float_realization("Float::add"),
                    Some(CanonicalFloatRealization::CatalogIntrinsic {
                        isa: FloatIsaAdmission::Baseline,
                        controls: FloatControlObligation::CanonicalControls,
                    })
                );
            } else {
                assert!(matches!(
                    profile.canonical_float_realization("F32::fused_multiply_add"),
                    Some(CanonicalFloatRealization::CatalogIntrinsic { .. })
                ));
            }
            let capabilities = profile.numeric_source_capabilities();
            assert_eq!(
                capabilities.support_for("F32::multiply_then_add"),
                Some(NumericOperationSupport::CheckedMachine(
                    CheckedFloatMachine {
                        file: BundledFile::CoreFloatOperations,
                        machine: "FloatSoftware::multiply_then_add_f32",
                    }
                ))
            );
        }
    }

    #[test]
    fn x86_fused_multiply_add_names_its_isa_admission() {
        let fma = TargetProfile::WindowsX64
            .canonical_float_realization("F32::fused_multiply_add")
            .unwrap();
        assert_eq!(
            fma,
            CanonicalFloatRealization::CatalogIntrinsic {
                isa: FloatIsaAdmission::X86AvxFma3,
                controls: FloatControlObligation::CanonicalControls,
            }
        );
        assert_eq!(
            fma.report_summary(),
            "catalog-intrinsic (isa: avx+fma3, controls: canonical-controls)"
        );
        assert_eq!(
            TargetProfile::LinuxX64.canonical_float_realization("FloatNativeOperations"),
            None
        );
        assert_eq!(
            canonical_float_operation_name(
                "named-callable(path(nominal\\(toolchain-owner\\,path\\(Float::less\\)\\)),parameters())"
            ),
            Some("Float::less")
        );
        assert_eq!(
            canonical_float_operation_name("operator::F32::negate_twice(named(name(f32)))"),
            None
        );
        assert_eq!(
            TargetProfile::LinuxX64.canonical_float_realization("toolchain::Float::add"),
            Some(CanonicalFloatRealization::CatalogIntrinsic {
                isa: FloatIsaAdmission::Baseline,
                controls: FloatControlObligation::CanonicalControls,
            })
        );
        assert_eq!(
            TargetProfile::LinuxRiscv64.canonical_float_realization("F64::divide_toward_zero"),
            Some(CanonicalFloatRealization::CatalogIntrinsic {
                isa: FloatIsaAdmission::Baseline,
                controls: FloatControlObligation::DirectedRoundingRestored,
            })
        );
        assert_eq!(
            TargetProfile::LinuxRiscv64.canonical_float_realization(
                "F64::fused_multiply_add_toward_zero(named(name(f64)))"
            ),
            Some(CanonicalFloatRealization::CatalogIntrinsic {
                isa: FloatIsaAdmission::Baseline,
                controls: FloatControlObligation::DirectedRoundingRestored,
            })
        );
        assert_eq!(
            TargetProfile::LinuxRiscv64.canonical_float_realization("F32::multiply_then_add"),
            Some(CanonicalFloatRealization::CheckedMachine {
                machine: CheckedFloatMachine {
                    file: BundledFile::CoreFloatOperations,
                    machine: "FloatSoftware::multiply_then_add_f32",
                },
                isa: FloatIsaAdmission::Baseline,
                controls: FloatControlObligation::CanonicalControls,
            })
        );
    }
}
