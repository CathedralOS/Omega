// Indivisible native atomic access forms (`AtomicForm`), widths (`AtomicWidth`),
// operations (`AtomicOperation`), and operand-role counts.
//
// Width and operation determine the machine form: all 40 narrow combinations
// (`AtomicOperation::ALL x AtomicWidth::ALL`, 8..=64 bits) are indexed densely
// by `ordinal()`, followed by the single 128-bit `WIDE_COMPARE_EXCHANGE` form
// at ordinal 40 (`COUNT - 1`). Signedness is not part of `AtomicForm`; sign
// extension is handled as scalar transport after observing the raw low-width
// resident bits.

// Baseline native atomic forms provide sequentially consistent ordering; weaker
// legal source orderings may lower to that stronger realization while illegal
// source orderings are rejected up front by `AtomicForm::from_access`. This
// module defines the target-neutral form vocabulary and tag mapping; each
// target backend still has to admit the matching constraint and checked
// encoding before an `AtomicForm` can be selected.

use semantic_vocabulary::IntegerType;
use terminal_psi::{AtomicAccessEvent, AtomicReadModifyWrite};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AtomicWidth {
    Bits8,
    Bits16,
    Bits32,
    Bits64,
    Bits128,
}

impl AtomicWidth {
    // Excludes `Bits128`: only `CompareExchange` has a 128-bit wide form, which
    // `AtomicForm::ALL` appends as a single trailing entry (`WIDE_COMPARE_EXCHANGE`).
    pub const ALL: [Self; 4] = [Self::Bits8, Self::Bits16, Self::Bits32, Self::Bits64];

    pub const fn bytes(self) -> u8 {
        1u8 << self.ordinal()
    }

    pub const fn ordinal(self) -> u8 {
        match self {
            Self::Bits8 => 0,
            Self::Bits16 => 1,
            Self::Bits32 => 2,
            Self::Bits64 => 3,
            Self::Bits128 => 4,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AtomicOperation {
    Load,
    Store,
    FetchAdd,
    FetchSub,
    FetchAnd,
    FetchOr,
    FetchXor,
    Swap,
    CompareExchange,
    CompareExchangeOnce,
}

impl AtomicOperation {
    pub const ALL: [Self; 10] = [
        Self::Load,
        Self::Store,
        Self::FetchAdd,
        Self::FetchSub,
        Self::FetchAnd,
        Self::FetchOr,
        Self::FetchXor,
        Self::Swap,
        Self::CompareExchange,
        Self::CompareExchangeOnce,
    ];

    pub const fn ordinal(self) -> u8 {
        match self {
            Self::Load => 0,
            Self::Store => 1,
            Self::FetchAdd => 2,
            Self::FetchSub => 3,
            Self::FetchAnd => 4,
            Self::FetchOr => 5,
            Self::FetchXor => 6,
            Self::Swap => 7,
            Self::CompareExchange => 8,
            Self::CompareExchangeOnce => 9,
        }
    }

    pub const fn input_count(self) -> u16 {
        match self {
            Self::Load => 1,
            Self::CompareExchange | Self::CompareExchangeOnce => 3,
            Self::Store
            | Self::FetchAdd
            | Self::FetchSub
            | Self::FetchAnd
            | Self::FetchOr
            | Self::FetchXor
            | Self::Swap => 2,
        }
    }

    pub const fn observes_resident(self) -> bool {
        !matches!(self, Self::Store)
    }

    pub const fn is_bitwise_fetch(self) -> bool {
        matches!(self, Self::FetchAnd | Self::FetchOr | Self::FetchXor)
    }

    pub const fn retries_until_commit(self, architecture: target::Architecture) -> bool {
        self.is_bitwise_fetch()
            || matches!(architecture, target::Architecture::Aarch64)
                && matches!(
                    self,
                    Self::FetchAdd | Self::FetchSub | Self::Swap | Self::CompareExchange
                )
    }

    pub const fn modifies_resident(self) -> bool {
        !matches!(self, Self::Load)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AtomicForm {
    pub operation: AtomicOperation,
    pub width: AtomicWidth,
}

impl PartialOrd for AtomicForm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AtomicForm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.ordinal().cmp(&other.ordinal())
    }
}

impl AtomicForm {
    // @Volatile: Family tags are hashed into `MachineEffectCatalogIdentity` and
    // pinned by `effects/catalog/identity/tests.rs` (`atomic_family_tags_and_encoded_widths_are_pinned`).
    pub const ONCE_FAMILY_TAG: u8 = 240;
    pub const WIDE_COMPARE_EXCHANGE_TAG: u8 = 246;
    pub const WIDE_COMPARE_EXCHANGE: Self = Self {
        operation: AtomicOperation::CompareExchange,
        width: AtomicWidth::Bits128,
    };

    pub const COUNT: usize = AtomicOperation::ALL.len() * AtomicWidth::ALL.len() + 1;
    pub const ALL: [Self; Self::COUNT] = {
        let mut forms = [Self {
            operation: AtomicOperation::Load,
            width: AtomicWidth::Bits8,
        }; Self::COUNT];
        let mut operation = 0;
        while operation < AtomicOperation::ALL.len() {
            let mut width = 0;
            while width < AtomicWidth::ALL.len() {
                forms[operation * AtomicWidth::ALL.len() + width] = Self {
                    operation: AtomicOperation::ALL[operation],
                    width: AtomicWidth::ALL[width],
                };
                width += 1;
            }
            operation += 1;
        }
        forms[Self::COUNT - 1] = Self::WIDE_COMPARE_EXCHANGE;
        forms
    };

    pub const fn ordinal(self) -> u8 {
        if matches!(self.width, AtomicWidth::Bits128) {
            (Self::COUNT - 1) as u8
        } else {
            self.operation.ordinal() * AtomicWidth::ALL.len() as u8 + self.width.ordinal()
        }
    }

    pub const fn from_ordinal(ordinal: u8) -> Option<Self> {
        if (ordinal as usize) < Self::COUNT {
            Some(Self::ALL[ordinal as usize])
        } else {
            None
        }
    }

    pub const fn machine_tag(self) -> u8 {
        if matches!(self.width, AtomicWidth::Bits128) {
            Self::WIDE_COMPARE_EXCHANGE_TAG
        } else if matches!(self.operation, AtomicOperation::CompareExchangeOnce) {
            Self::ONCE_FAMILY_TAG
        } else {
            194 + self.ordinal()
        }
    }

    #[cfg(test)]
    pub const fn from_machine_tag(tag: u8) -> Option<Self> {
        if tag == Self::WIDE_COMPARE_EXCHANGE_TAG {
            Some(Self::WIDE_COMPARE_EXCHANGE)
        } else if tag >= 194 && tag < 230 {
            Self::from_ordinal(tag - 194)
        } else {
            None
        }
    }

    pub const fn machine_payload(self) -> Option<u8> {
        if matches!(self.operation, AtomicOperation::CompareExchangeOnce) {
            Some(self.width.ordinal())
        } else {
            None
        }
    }

    #[cfg(test)]
    pub const fn from_once_payload(payload: u8) -> Option<Self> {
        if (payload as usize) < AtomicWidth::ALL.len() {
            Some(Self {
                operation: AtomicOperation::CompareExchangeOnce,
                width: AtomicWidth::ALL[payload as usize],
            })
        } else {
            None
        }
    }

    pub fn from_access(integer: IntegerType, event: AtomicAccessEvent) -> Option<Self> {
        if integer.is_address() || !event.ordering_is_legal() {
            return None;
        }
        let width = match integer.bits()? {
            8 => AtomicWidth::Bits8,
            16 => AtomicWidth::Bits16,
            32 => AtomicWidth::Bits32,
            64 => AtomicWidth::Bits64,
            128 if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                && matches!(event, AtomicAccessEvent::CompareExchange { .. }) =>
            {
                return Some(Self::WIDE_COMPARE_EXCHANGE);
            }
            _ => return None,
        };
        let operation = match event {
            AtomicAccessEvent::Load { .. } => AtomicOperation::Load,
            AtomicAccessEvent::Store { .. } => AtomicOperation::Store,
            AtomicAccessEvent::Swap { .. } => AtomicOperation::Swap,
            AtomicAccessEvent::CompareExchange { .. } => AtomicOperation::CompareExchange,
            AtomicAccessEvent::CompareExchangeOnce { .. } => AtomicOperation::CompareExchangeOnce,
            AtomicAccessEvent::ReadModifyWrite { operation, .. } => match operation {
                AtomicReadModifyWrite::FetchAdd => AtomicOperation::FetchAdd,
                AtomicReadModifyWrite::FetchSub => AtomicOperation::FetchSub,
                AtomicReadModifyWrite::FetchAnd => AtomicOperation::FetchAnd,
                AtomicReadModifyWrite::FetchOr => AtomicOperation::FetchOr,
                AtomicReadModifyWrite::FetchXor => AtomicOperation::FetchXor,
            },
        };
        Some(Self { operation, width })
    }

    pub const fn input_count(self) -> u16 {
        if matches!(self.width, AtomicWidth::Bits128) {
            5
        } else {
            self.operation.input_count()
        }
    }

    #[cfg(test)]
    pub const fn observed_operand(self) -> Option<u16> {
        if self.operation.observes_resident() {
            Some(self.input_count())
        } else {
            None
        }
    }

    pub const fn operand_count(self) -> u16 {
        self.input_count()
            + self.operation.observes_resident() as u16
            + matches!(self.width, AtomicWidth::Bits128) as u16
            + matches!(self.operation, AtomicOperation::CompareExchangeOnce) as u16
    }

    pub const fn outcome_operand(self) -> Option<u16> {
        if matches!(self.operation, AtomicOperation::CompareExchangeOnce) {
            Some(self.operation.input_count() + 1)
        } else {
            None
        }
    }

    pub const fn output_operands(self) -> core::ops::Range<u16> {
        self.input_count()..self.operand_count()
    }
}

#[cfg(test)]
mod tests;
