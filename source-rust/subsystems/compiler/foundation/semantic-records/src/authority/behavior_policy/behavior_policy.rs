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
            .into_iter()
            .find(|class| class.canonical_tag() == tag)
            .ok_or_else(|| input.error("unknown retained terminal authority class"))
    }
}

#[cfg(test)]
mod tests;
