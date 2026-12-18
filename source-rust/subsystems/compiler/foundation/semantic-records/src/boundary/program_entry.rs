// Defines program entry schemas, root storage roles, source contracts, and the two-component `owner::name` entry-slot parser.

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
    pub requirement_parameter: usize, // Zero-based formal ordinal on `semantic_arrival_requirement`.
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

/// The two components admitted by the Build grammar for a target root.
/// A nested declaration path cannot designate a root of its first component.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProgramEntrySlotName<'source> {
    pub owner: &'source str,
    pub name: &'source str,
}

impl<'source> ProgramEntrySlotName<'source> {
    pub fn parse(source: &'source str) -> Option<Self> {
        let (owner, name) = source.split_once("::")?;
        // Reject any stray `:` in either side so nested paths (`a::b::c`) and
        // triple colons (`a:::b`) cannot bypass the two-component Build grammar.
        if owner.is_empty() || name.is_empty() || owner.contains(':') || name.contains(':') {
            return None;
        }
        Some(Self { owner, name })
    }
}

pub trait ProgramEntrySourceCatalog: Sync {
    fn source_contract(&self, slot: &str) -> Result<ProgramEntrySourceContract, String>;
}

#[cfg(test)]
mod tests {
    use super::ProgramEntrySlotName;

    #[test]
    fn entry_slot_requires_exactly_one_owner_and_one_member() {
        let entry = ProgramEntrySlotName::parse("windows_x86_64::ProgramEntry").unwrap();
        assert_eq!(entry.owner, "windows_x86_64");
        assert_eq!(entry.name, "ProgramEntry");
        for invalid in [
            "windows_x86_64::nested::ProgramEntry",
            "windows_x86_64::",
            "::ProgramEntry",
            "target:::entry",
            "entry",
        ] {
            assert_eq!(ProgramEntrySlotName::parse(invalid), None);
        }
    }
}
