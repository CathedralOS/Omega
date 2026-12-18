// Closed 8-element domain of scalar accessor read/write widths (1, 2, 4, 8 bytes) and their machine-effect payloads.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AccessorScalarForm {
    pub write: bool,
    pub bytes: u8, // Must be 1, 2, 4, or 8; other widths fail closed to ordinal 255 / `None`.
}
impl AccessorScalarForm {
    pub const COUNT: usize = 8;
    pub const ALL: [Self; Self::COUNT] = [
        Self {
            write: false,
            bytes: 1,
        },
        Self {
            write: false,
            bytes: 2,
        },
        Self {
            write: false,
            bytes: 4,
        },
        Self {
            write: false,
            bytes: 8,
        },
        Self {
            write: true,
            bytes: 1,
        },
        Self {
            write: true,
            bytes: 2,
        },
        Self {
            write: true,
            bytes: 4,
        },
        Self {
            write: true,
            bytes: 8,
        },
    ];
    // @Volatile: must remain unique across all machine-effect family tags in `selected-instructions`.
    pub const FAMILY_TAG: u8 = 246;
    pub const fn ordinal(self) -> u8 {
        let width = match self.bytes {
            1 => 0,
            2 => 1,
            4 => 2,
            8 => 3,
            _ => return 255,
        };
        (if self.write { 4 } else { 0 }) + width
    }
    pub const fn from_machine_payload(payload: u8) -> Option<Self> {
        if (payload as usize) < Self::COUNT {
            Some(Self::ALL[payload as usize])
        } else {
            None
        }
    }
    pub const fn machine_tag(self) -> u8 {
        Self::FAMILY_TAG
    }
    pub const fn machine_payload(self) -> u8 {
        self.ordinal()
    }
    pub const fn ordinary_semantic(self) -> Option<crate::MachineSemanticKind> {
        use crate::MachineSemanticKind as Kind;
        if self.write {
            if matches!(self.bytes, 1 | 2 | 4 | 8) {
                Some(Kind::Store)
            } else {
                None
            }
        } else {
            match self.bytes {
                1 => Some(Kind::Load8),
                2 => Some(Kind::Load16),
                4 => Some(Kind::Load32),
                8 => Some(Kind::Load64),
                _ => None,
            }
        }
    }
    pub const fn ordinary_kind(self, byte_offset: u32) -> Option<crate::SelectedInstructionKind> {
        use crate::SelectedInstructionKind as Kind;
        if self.write {
            if matches!(self.bytes, 1 | 2 | 4 | 8) {
                Some(Kind::Store {
                    byte_offset,
                    byte_size: self.bytes,
                })
            } else {
                None
            }
        } else {
            match self.bytes {
                1 => Some(Kind::Load8 { byte_offset }),
                2 => Some(Kind::Load16 { byte_offset }),
                4 => Some(Kind::Load32 { byte_offset }),
                8 => Some(Kind::Load64 { byte_offset }),
                _ => None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::AccessorScalarForm;
    use crate::{MachineSemanticKind, SelectedInstructionKind};

    #[test]
    fn accessor_scalar_forms_round_trip_and_fail_closed_on_invalid_widths() {
        for (index, form) in AccessorScalarForm::ALL.into_iter().enumerate() {
            assert_eq!(usize::from(form.ordinal()), index);
            assert_eq!(
                AccessorScalarForm::from_machine_payload(form.machine_payload()),
                Some(form)
            );
            assert!(form.ordinary_semantic().is_some());
            assert!(form.ordinary_kind(16).is_some());
        }
        assert_eq!(AccessorScalarForm::from_machine_payload(8), None);

        for invalid_bytes in [0, 3, 5, 16] {
            let read = AccessorScalarForm {
                write: false,
                bytes: invalid_bytes,
            };
            let write = AccessorScalarForm {
                write: true,
                bytes: invalid_bytes,
            };
            assert_eq!(read.ordinal(), 255);
            assert_eq!(write.ordinal(), 255);
            assert_eq!(read.ordinary_semantic(), None);
            assert_eq!(write.ordinary_semantic(), None);
            assert_eq!(read.ordinary_kind(0), None);
            assert_eq!(write.ordinary_kind(0), None);
        }

        assert_eq!(
            AccessorScalarForm {
                write: true,
                bytes: 4
            }
            .ordinary_semantic(),
            Some(MachineSemanticKind::Store)
        );
        assert_eq!(
            AccessorScalarForm {
                write: false,
                bytes: 4
            }
            .ordinary_kind(12),
            Some(SelectedInstructionKind::Load32 { byte_offset: 12 })
        );
    }
}
