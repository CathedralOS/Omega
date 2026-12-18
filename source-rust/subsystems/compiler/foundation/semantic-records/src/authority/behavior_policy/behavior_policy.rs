// We define the closed physical terminal-authority vocabulary (`TerminalAuthorityClass`)
// and crash-cause tags (`CrashCause`) shared between target policies and Psi records.
// `TerminalAuthorityClass` serializes as a single `u8` tag equal to its declaration
// ordinal and decodes by indexing `Self::ALL`, so declaration order is the canonical
// wire and bit-position order.

// `TerminalAuthorityDisposition` packs these 16 classes into a `u16` bitmask
// (`1u16 << class.canonical_tag()`), so this enum is capped at 16 variants unless
// the disposition mask width and target-policy codecs are migrated together.

// Wire-tag round-trip and invalid-tag rejection tests live in `tests.rs`.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum CrashCause {
    Trap,
    Abort,
}

macro_rules! tagged_vocabulary {
    ($documentation:literal, $name:ident, $tag_method:ident { $($variant:ident = $tag:literal),+ $(,)? }) => {
        #[doc = $documentation]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $name {
            $($variant,)+
        }

        impl $name {
            pub const ALL: [Self; [$(Self::$variant),+].len()] = [$(Self::$variant),+];

            pub const CASE_NAMES: [&'static str; Self::ALL.len()] = [$(stringify!($variant)),+];

            pub const fn $tag_method(self) -> u8 {
                match self {
                    $(Self::$variant => $tag,)+
                }
            }
        }
    };
}

// @Volatile: tags 0..=15 must stay contiguous and <= 15 because
// `TerminalAuthorityDisposition` shifts `1u16 << canonical_tag()` and `Record::read`
// indexes `Self::ALL[tag]`.
tagged_vocabulary!(
    "D45's closed physical terminal-authority vocabulary. Declaration order is the canonical encoded order; additions require a target-policy migration.",
    TerminalAuthorityClass,
    canonical_tag
    {
        FilesystemContentRead = 0,
        FilesystemContentWrite = 1,
        FilesystemMetadataQuery = 2,
        DirectoryEnumeration = 3,
        FilesystemNamespaceMutation = 4,
        FilesystemMetadataMutation = 5,
        ProcessOutput = 6,
        ProcessTermination = 7,
        MachineControl = 8,
        PortIo = 9,
        InterruptControl = 10,
        InterruptEntry = 11,
        RootMemoryAccess = 12,
        ProcessInput = 13,
        HostNetworkStack = 14,
        OffMachineNetworkTransmit = 15,
    }
);

impl record_storage::Record for TerminalAuthorityClass {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.canonical_tag(), output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let tag = <u8 as record_storage::Record>::read(input)?;
        Self::ALL
            .get(usize::from(tag))
            .copied()
            .ok_or_else(|| input.error("unknown retained terminal authority class"))
    }
}

#[cfg(test)]
mod tests;
