#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgramEntrySchema {
    HostedApplication,
    LinuxCliApplication,
    ProgramStorageApplication,
    UefiPhysicalImage,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgramStorageEntryRootRole {
    Image,
    InitialStorage,
    EfiBootSession,
    EfiSystemTable,
    ProcessArguments,
}

/// One source-visible argument supplied by the installed entry. The
/// ordinal identifies its formal on the semantic arrival requirement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProgramEntryArgument {
    pub requirement_parameter: usize,
    pub role: ProgramStorageEntryRootRole,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProgramEntrySourceContract {
    pub owner: &'static str,
    pub slot_name: &'static str,
    pub schema: ProgramEntrySchema,
    pub semantic_arrival_requirement: &'static str,
    pub visible_parameters: &'static [ProgramEntryArgument],
}

pub trait ProgramEntrySourceCatalog: Sync {
    fn source_contract(&self, slot: &str) -> Result<ProgramEntrySourceContract, String>;
}
