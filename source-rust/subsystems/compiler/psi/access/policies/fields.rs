// Field observation models, stable/external/atomic permission sets, and their wire-compatible encodings.

use record_storage::{Record, RecordError, RecordReader, RecordWriter};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ObservationModel {
    Stable,
    External,
    Atomic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AccessExposure {
    Exported,
    BindingPrivate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ExternalRead {
    None,
    Read,
    Take,
}

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct AtomicPermissions {
    pub load: bool,
    pub store: bool,
    pub fetch_add: bool,
    pub fetch_sub: bool,
    pub fetch_xor: bool,
    pub fetch_or: bool,
    pub fetch_and: bool,
    pub swap: bool,
    pub compare_exchange: bool,
    pub compare_exchange_once: bool,
    pub try_exchange: bool,
    pub try_exchange_once: bool,
}

impl AtomicPermissions {
    /// Every permission in field order; access-plan fingerprints hash this order.
    pub const fn bits(self) -> [bool; 12] {
        [
            self.load,
            self.store,
            self.fetch_add,
            self.fetch_sub,
            self.fetch_xor,
            self.fetch_or,
            self.fetch_and,
            self.swap,
            self.compare_exchange,
            self.compare_exchange_once,
            self.try_exchange,
            self.try_exchange_once,
        ]
    }

    /// Packed 12-bit representation of all atomic permissions in field order.
    pub const fn bitmask(self) -> u16 {
        (self.load as u16)
            | ((self.store as u16) << 1)
            | ((self.fetch_add as u16) << 2)
            | ((self.fetch_sub as u16) << 3)
            | ((self.fetch_xor as u16) << 4)
            | ((self.fetch_or as u16) << 5)
            | ((self.fetch_and as u16) << 6)
            | ((self.swap as u16) << 7)
            | ((self.compare_exchange as u16) << 8)
            | ((self.compare_exchange_once as u16) << 9)
            | ((self.try_exchange as u16) << 10)
            | ((self.try_exchange_once as u16) << 11)
    }

    pub const fn any(self) -> bool {
        self.bitmask() != 0
    }

    pub const fn contains(self, required: Self) -> bool {
        (required.bitmask() & !self.bitmask()) == 0
    }
}

/// Independent ownership-aware operations offered by stable storage.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StablePermissions {
    pub read: bool,
    pub take: bool,
    pub write: bool,
    pub swap: bool,
}

impl StablePermissions {
    /// Displacing an old value needs mutable backing that can supply its contents.
    pub const fn supply_requirements(self) -> (bool, bool) {
        let transfer = self.take || self.swap;
        (self.read || transfer, self.write || transfer)
    }

    /// Keep the original read and write bytes for read/write-only fields.
    pub const fn stored_flags(self) -> [u8; 2] {
        [
            self.read as u8 | (self.take as u8) << 1,
            self.write as u8 | (self.swap as u8) << 1,
        ]
    }

    pub const fn from_stored_flags(reads: u8, writes: u8) -> Option<Self> {
        if reads > 3 || writes > 3 {
            return None;
        }
        Some(Self {
            read: reads & 1 != 0,
            take: reads & 2 != 0,
            write: writes & 1 != 0,
            swap: writes & 2 != 0,
        })
    }
}

impl Record for StablePermissions {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        let [reads, writes] = self.stored_flags();
        reads.write(output)?;
        writes.write(output)
    }
    fn read<C>(input: &mut RecordReader<'_, C>) -> Result<Self, RecordError> {
        Self::from_stored_flags(u8::read(input)?, u8::read(input)?)
            .ok_or_else(|| input.error("unknown stable field operation"))
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AccessPermissions {
    pub read: bool,
    pub take: bool,
    pub write: bool,
    pub swap: bool,
    pub atomic: AtomicPermissions,
}

impl AccessPermissions {
    pub const fn any(self) -> bool {
        self.read || self.take || self.write || self.swap || self.atomic.any()
    }

    pub const fn ordinary(self) -> StablePermissions {
        StablePermissions {
            read: self.read,
            take: self.take,
            write: self.write,
            swap: self.swap,
        }
    }

    /// Region and policy records already carry a separate take byte.
    pub fn from_region_flags(read: bool, take: bool, writes: u8) -> Option<Self> {
        StablePermissions::from_stored_flags(read as u8 | (take as u8) << 1, writes).map(Self::from)
    }
}

impl From<StablePermissions> for AccessPermissions {
    fn from(value: StablePermissions) -> Self {
        Self {
            read: value.read,
            take: value.take,
            write: value.write,
            swap: value.swap,
            ..Self::default()
        }
    }
}

impl Record for AccessPermissions {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        self.read.write(output)?;
        self.take.write(output)?;
        self.ordinary().stored_flags()[1].write(output)?;
        self.atomic.write(output)
    }
    fn read<C>(input: &mut RecordReader<'_, C>) -> Result<Self, RecordError> {
        let mut permissions =
            Self::from_region_flags(bool::read(input)?, bool::read(input)?, u8::read(input)?)
                .ok_or_else(|| input.error("unknown field operation"))?;
        permissions.atomic = AtomicPermissions::read(input)?;
        Ok(permissions)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
pub enum FieldAccess {
    Inaccessible,
    Region {
        byte_length: u64,
        byte_alignment: u64,
        transfer_width_bits: u16,
        observation: ObservationModel,
        permissions: AccessPermissions,
        exposure: AccessExposure,
    },
    Stable {
        transfer_width_bits: u16,
        operations: StablePermissions,
        exposure: AccessExposure,
    },
    External {
        transfer_width_bits: u16,
        read: ExternalRead,
        write: bool,
        exposure: AccessExposure,
    },
    Atomic {
        transfer_width_bits: u16,
        operations: AtomicPermissions,
        exposure: AccessExposure,
    },
}

impl FieldAccess {
    // Returns ordinary non-atomic operation names; `Atomic` and `Inaccessible` yield empty.
    pub fn operation_names(&self) -> Vec<&'static str> {
        match self {
            FieldAccess::Inaccessible | FieldAccess::Atomic { .. } => Vec::new(),
            FieldAccess::Region { permissions, .. } => permissions.ordinary().operation_names(),
            FieldAccess::Stable { operations, .. } => operations.operation_names(),
            FieldAccess::External { read, write, .. } => StablePermissions {
                read: *read == ExternalRead::Read,
                take: *read == ExternalRead::Take,
                write: *write,
                swap: false,
            }
            .operation_names(),
        }
    }
}

impl StablePermissions {
    fn operation_names(self) -> Vec<&'static str> {
        let count =
            self.read as usize + self.take as usize + self.write as usize + self.swap as usize;
        let mut names = Vec::with_capacity(count);
        if self.read {
            names.push("read");
        }
        if self.take {
            names.push("take");
        }
        if self.write {
            names.push("write");
        }
        if self.swap {
            names.push("swap");
        }
        names
    }
}
