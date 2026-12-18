// Closed form table for floating-point result policies (trapping vs. saturating) across IEEE binary32 and binary64.

use semantic_vocabulary::IeeeFloatFormat;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatResultPolicyKind {
    Trapping,
    Saturating,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FloatResultPolicyForm {
    pub policy: FloatResultPolicyKind,
    pub format: IeeeFloatFormat,
}

impl FloatResultPolicyForm {
    pub const COUNT: usize = 4;
    pub const ALL: [Self; Self::COUNT] = {
        let policies = [
            FloatResultPolicyKind::Trapping,
            FloatResultPolicyKind::Saturating,
        ];
        let formats = [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64];
        let mut forms = [Self {
            policy: FloatResultPolicyKind::Trapping,
            format: IeeeFloatFormat::Binary32,
        }; Self::COUNT];
        let mut policy_index = 0;
        while policy_index < policies.len() {
            let mut format_index = 0;
            while format_index < formats.len() {
                forms[policy_index * formats.len() + format_index] = Self {
                    policy: policies[policy_index],
                    format: formats[format_index],
                };
                format_index += 1;
            }
            policy_index += 1;
        }
        forms
    };

    // @Volatile: must remain unique across machine-effect family tags.
    pub const FAMILY_TAG: u8 = 231;

    pub const fn machine_tag(self) -> u8 {
        Self::FAMILY_TAG
    }

    // @Volatile: saturating starts at policy index 3 (payloads 6, 7), leaving 2..=5
    // unassigned so existing catalog/wire payloads stay stable.
    pub const fn ordinal(self) -> u8 {
        let policy = match self.policy {
            FloatResultPolicyKind::Trapping => 0,
            FloatResultPolicyKind::Saturating => 3,
        };
        policy * 2
            + match self.format {
                IeeeFloatFormat::Binary32 => 0,
                IeeeFloatFormat::Binary64 => 1,
            }
    }

    pub const fn machine_payload(self) -> u8 {
        self.ordinal()
    }

    pub const fn from_machine_payload(payload: u8) -> Option<Self> {
        match payload {
            0 | 1 => Some(Self::ALL[payload as usize]),
            6 | 7 => Some(Self::ALL[payload as usize - 4]),
            _ => None,
        }
    }

    pub const fn is_binary32(self) -> bool {
        matches!(self.format, IeeeFloatFormat::Binary32)
    }

    pub const fn can_trap(self) -> bool {
        matches!(self.policy, FloatResultPolicyKind::Trapping)
    }

    pub const fn operand_count(self) -> usize {
        match self.policy {
            FloatResultPolicyKind::Trapping => 1,
            FloatResultPolicyKind::Saturating => 2,
        }
    }
}

#[cfg(test)]
mod tests;
