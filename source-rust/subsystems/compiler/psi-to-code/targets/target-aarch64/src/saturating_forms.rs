// Classifies AArch64 saturating integer realizations so the effect catalog,
// encoder, and structural decoder share one operand-count, flag, and size table.

use selected_instructions::{
    MachineSemanticKind, SaturatingCarrier, SaturatingOperation, SelectedInstructionKind,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SaturatingRealization {
    AddU64,
    SubtractUnsigned,
    DivideUnsigned,
    ClampNarrow {
        operation: SaturatingOperation, // Narrow 8/16/32-bit op whose wider result is clamped to `carrier`.
        carrier: SaturatingCarrier,
    },
    OverflowI64 {
        subtract: bool, // `false` for `adds`, `true` for `subs` with signed-overflow clamp.
    },
    DivideI64,
    Remainder {
        signed: bool, // `sdiv` + `msub` when signed, `udiv` + `msub` when unsigned.
    },
    MultiplyI64,
    MultiplyU64,
}

impl SaturatingRealization {
    pub fn of(operation: SaturatingOperation, carrier: SaturatingCarrier) -> Self {
        match (operation, carrier) {
            (SaturatingOperation::Add, SaturatingCarrier::U64) => Self::AddU64,
            (SaturatingOperation::Subtract, carrier) if !carrier.is_signed() => {
                Self::SubtractUnsigned
            }
            (SaturatingOperation::Divide, carrier) if !carrier.is_signed() => Self::DivideUnsigned,
            (SaturatingOperation::Add, SaturatingCarrier::I64) => {
                Self::OverflowI64 { subtract: false }
            }
            (SaturatingOperation::Subtract, SaturatingCarrier::I64) => {
                Self::OverflowI64 { subtract: true }
            }
            (SaturatingOperation::Divide, SaturatingCarrier::I64) => Self::DivideI64,
            (SaturatingOperation::Multiply, SaturatingCarrier::I64) => Self::MultiplyI64,
            (SaturatingOperation::Multiply, SaturatingCarrier::U64) => Self::MultiplyU64,
            (SaturatingOperation::Remainder, carrier) => Self::Remainder {
                signed: carrier.is_signed(),
            },
            (operation, carrier) => Self::ClampNarrow { operation, carrier },
        }
    }

    pub fn of_kind(kind: SelectedInstructionKind) -> Option<Self> {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Subset dispatch over 600+ variant ISA catalog enum.
        Some(match kind {
            SelectedInstructionKind::SaturatingAdd { carrier } => {
                Self::of(SaturatingOperation::Add, carrier)
            }
            SelectedInstructionKind::SaturatingSubtract { carrier } => {
                Self::of(SaturatingOperation::Subtract, carrier)
            }
            SelectedInstructionKind::SaturatingDivide { carrier, .. } => {
                Self::of(SaturatingOperation::Divide, carrier)
            }
            SelectedInstructionKind::SaturatingRemainder { carrier, .. } => {
                Self::of(SaturatingOperation::Remainder, carrier)
            }
            SelectedInstructionKind::SaturatingMultiply { carrier } => {
                Self::of(SaturatingOperation::Multiply, carrier)
            }
            _ => return None,
        })
    }

    pub fn of_semantic(semantic: MachineSemanticKind) -> Option<Self> {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Subset dispatch over 600+ variant ISA catalog enum.
        Some(match semantic {
            MachineSemanticKind::SaturatingAdd(carrier) => {
                Self::of(SaturatingOperation::Add, carrier)
            }
            MachineSemanticKind::SaturatingSubtract(carrier) => {
                Self::of(SaturatingOperation::Subtract, carrier)
            }
            MachineSemanticKind::SaturatingDivide(carrier) => {
                Self::of(SaturatingOperation::Divide, carrier)
            }
            MachineSemanticKind::SaturatingRemainder(carrier) => {
                Self::of(SaturatingOperation::Remainder, carrier)
            }
            MachineSemanticKind::SaturatingMultiply(carrier) => {
                Self::of(SaturatingOperation::Multiply, carrier)
            }
            _ => return None,
        })
    }

    pub const fn operand_count(self) -> usize {
        match self {
            Self::AddU64
            | Self::SubtractUnsigned
            | Self::DivideUnsigned
            | Self::Remainder { .. } => 3,
            Self::ClampNarrow { .. }
            | Self::OverflowI64 { .. }
            | Self::DivideI64
            | Self::MultiplyI64
            | Self::MultiplyU64 => 4,
        }
    }

    pub const fn defines_nzcv(self) -> bool {
        !matches!(self, Self::DivideUnsigned | Self::Remainder { .. })
    }

    // AArch64 condition code for clamping above the carrier maximum: `0x8` (`HI`,
    // unsigned higher) for unsigned narrow multiply, `0xc` (`GT`, signed greater)
    // for all other narrow clamped forms.
    pub fn upper_condition(self) -> u32 {
        match self {
            Self::ClampNarrow {
                operation: SaturatingOperation::Multiply,
                carrier,
            } if !carrier.is_signed() => 0x8,
            Self::AddU64
            | Self::SubtractUnsigned
            | Self::DivideUnsigned
            | Self::ClampNarrow { .. }
            | Self::OverflowI64 { .. }
            | Self::DivideI64
            | Self::Remainder { .. }
            | Self::MultiplyI64
            | Self::MultiplyU64 => 0xc,
        }
    }

    pub fn clamp_bounds(self) -> Vec<u64> {
        match self {
            Self::ClampNarrow { operation, carrier } => {
                let mut bounds = vec![carrier.maximum_bits()];
                if carrier.is_signed() && operation != SaturatingOperation::Divide {
                    bounds.push(carrier.minimum_bits());
                }
                bounds
            }
            Self::AddU64
            | Self::SubtractUnsigned
            | Self::DivideUnsigned
            | Self::OverflowI64 { .. }
            | Self::DivideI64
            | Self::Remainder { .. }
            | Self::MultiplyI64
            | Self::MultiplyU64 => Vec::new(),
        }
    }

    // Exact emitted byte length (4 bytes per AArch64 instruction word).
    // `ClampNarrow` emits one 4-byte arithmetic op plus 3 instructions (12 bytes)
    // per clamp bound (upper only for unsigned or signed division, upper+lower
    // otherwise).
    pub const fn byte_size(self) -> u16 {
        match self {
            Self::AddU64 | Self::SubtractUnsigned | Self::Remainder { .. } => 8,
            Self::DivideUnsigned => 4,
            Self::ClampNarrow { operation, carrier } => {
                let bound_count =
                    if carrier.is_signed() && !matches!(operation, SaturatingOperation::Divide) {
                        2
                    } else {
                        1
                    };
                4 + 12 * bound_count
            }
            Self::OverflowI64 { .. } => 16,
            Self::DivideI64 => 24,
            Self::MultiplyI64 => 24,
            Self::MultiplyU64 => 16,
        }
    }
}
