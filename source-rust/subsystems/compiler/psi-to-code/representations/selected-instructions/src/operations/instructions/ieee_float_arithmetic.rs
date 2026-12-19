// Closed form table for scalar IEEE-754 floating-point arithmetic and float/integer bit-transfer classification.

use crate::MachineAlternativeFamily;
use crate::SelectedInstructionKind;
pub use semantic_vocabulary::IeeeFloatFormat;
pub use target_vocabulary::{
    IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier,
    IeeeFloatRoundingDirection, IeeeFloatToIntegerDomain,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IeeeFloatArithmeticForm {
    pub operation: IeeeFloatArithmeticOperation,
    pub format: IeeeFloatFormat,
}

impl IeeeFloatArithmeticForm {
    pub const COUNT: usize = IeeeFloatArithmeticOperation::ALL.len() * 2;
    pub const ALL: [Self; Self::COUNT] = {
        let formats = [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64];
        let mut forms = [Self {
            operation: IeeeFloatArithmeticOperation::Add,
            format: IeeeFloatFormat::Binary32,
        }; Self::COUNT];
        let mut operation = 0;
        while operation < IeeeFloatArithmeticOperation::ALL.len() {
            let mut format = 0;
            while format < formats.len() {
                forms[operation * formats.len() + format] = Self {
                    operation: IeeeFloatArithmeticOperation::ALL[operation],
                    format: formats[format],
                };
                format += 1;
            }
            operation += 1;
        }
        forms
    };

    // @Volatile: dense payload numbering (`operation * 2 + format`); pre-extension payloads 0..88 must remain stable.
    pub const fn ordinal(self) -> u8 {
        let operation = self.operation.ordinal();
        let format = match self.format {
            IeeeFloatFormat::Binary32 => 0,
            IeeeFloatFormat::Binary64 => 1,
        };
        operation * 2 + format
    }

    // @Volatile: must remain unique across machine-effect family tags.
    pub const FAMILY_TAG: u8 = 230;

    pub const fn machine_tag(self) -> u8 {
        Self::FAMILY_TAG
    }

    pub const fn machine_payload(self) -> u8 {
        self.ordinal()
    }

    pub const fn from_machine_payload(payload: u8) -> Option<Self> {
        if (payload as usize) < Self::COUNT {
            Some(Self::ALL[payload as usize])
        } else {
            None
        }
    }

    pub const fn is_binary32(self) -> bool {
        matches!(self.format, IeeeFloatFormat::Binary32)
    }

    pub const fn operand_count(self) -> usize {
        self.operation.operand_count()
    }
}

pub const fn is_float_bit_transfer(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::Float32ToBits
            | SelectedInstructionKind::Float64ToBits
            | SelectedInstructionKind::BitsToFloat32
            | SelectedInstructionKind::BitsToFloat64
    )
}

pub const fn float_bit_transfer_properties(
    kind: SelectedInstructionKind,
) -> Option<(MachineAlternativeFamily, bool, bool)> {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for float/bit transfers.
    #[allow(clippy::wildcard_enum_match_arm)]
    let properties = match kind {
        SelectedInstructionKind::Float32ToBits => {
            (MachineAlternativeFamily::Float32ToBits, true, false)
        }
        SelectedInstructionKind::Float64ToBits => {
            (MachineAlternativeFamily::Float64ToBits, true, true)
        }
        SelectedInstructionKind::BitsToFloat32 => {
            (MachineAlternativeFamily::BitsToFloat32, false, false)
        }
        SelectedInstructionKind::BitsToFloat64 => {
            (MachineAlternativeFamily::BitsToFloat64, false, true)
        }
        _ => return None,
    };
    Some(properties)
}

pub const fn ieee_float_arithmetic_is_trapping(form: IeeeFloatArithmeticForm) -> bool {
    matches!(
        form.operation,
        IeeeFloatArithmeticOperation::TruncateToInteger {
            domain: IeeeFloatToIntegerDomain::Trapping,
            ..
        }
    )
}

#[cfg(test)]
mod tests;
