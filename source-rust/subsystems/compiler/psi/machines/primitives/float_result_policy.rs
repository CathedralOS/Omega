// Support module defining trapping and saturating IEEE float result policies.

use semantic_vocabulary::{IeeeFloatFormat, ScalarType, ValueId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatResultPolicy {
    Trapping {
        raw_result: ValueId, // Raw IEEE float checked for trap conditions before publication.
    },
    Saturating {
        raw_result: ValueId, // Raw IEEE float to clamp when `eligible` is true.
        eligible: ValueId, // Boolean guard (`ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)`) enabling saturation.
    },
}

impl FloatResultPolicy {
    pub const fn raw_result(self) -> ValueId {
        match self {
            Self::Trapping { raw_result } | Self::Saturating { raw_result, .. } => raw_result,
        }
    }
    pub const fn can_trap(self) -> bool {
        matches!(self, Self::Trapping { .. })
    }
    pub fn operands(self) -> impl Iterator<Item = ValueId> {
        let eligible = match self {
            Self::Trapping { .. } => None,
            Self::Saturating { eligible, .. } => Some(eligible),
        };
        eligible.into_iter().chain([self.raw_result()])
    }
    pub fn accepts_operand_types(
        self,
        format: IeeeFloatFormat,
        mut type_of: impl FnMut(ValueId) -> Option<ScalarType>,
    ) -> bool {
        type_of(self.raw_result()) == Some(ScalarType::IeeeFloat(format))
            && match self {
                Self::Trapping { .. } => true,
                Self::Saturating { eligible, .. } => {
                    type_of(eligible)
                        == Some(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ))
                }
            }
    }
    pub fn map_operands(&mut self, map: &mut impl FnMut(ValueId) -> ValueId) {
        match self {
            Self::Trapping { raw_result } => *raw_result = map(*raw_result),
            Self::Saturating {
                raw_result,
                eligible,
            } => {
                *eligible = map(*eligible);
                *raw_result = map(*raw_result);
            }
        }
    }
}
