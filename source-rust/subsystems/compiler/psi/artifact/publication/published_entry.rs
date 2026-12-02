//! Declaration owners and machine names issued with a portable program.

use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

type DeclarationOwner = (
    terminal_psi::TerminalIdentityIndex,
    Result<DeclarationCustody, String>,
);

/// Portable source location of a `Calling<Policy>` relationship, independent of
/// host checkout paths and invocation-local `SourceId` numbering.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct CallingRelationshipLocation {
    pub path: String,
    pub line: u32,
    pub column: u32,
}

type CallingLocationRow = (
    terminal_psi::TerminalIdentityIndex,
    CallingRelationshipLocation,
);

/// Relocation filling a `PrivateCallbackSlot` pointer field inside an exported
/// immutable `CLayout`/`LayoutStorage` data object with a lowered machine address.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ExportedDataRelocation {
    pub offset: u64,
    pub target_machine: semantic_vocabulary::MachineId,
}

/// Target-scoped evaluated bytes and callback relocations for an exported
/// immutable `CLayout`/`LayoutStorage` constant declaration.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ExportedDataObject {
    pub target: String,
    pub declaration_path: String,
    pub bytes: Vec<u8>,
    pub align: u64,
    pub relocations: Vec<ExportedDataRelocation>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PublishedEntryMetadata {
    provenance: crate::TerminalMachineProvenance,
    has_bound_applications: bool,
    entry_custody: Vec<DeclarationOwner>,
    calling_custody: Result<Vec<DeclarationOwner>, String>,
    calling_locations: Vec<CallingLocationRow>,
    exported_data: Vec<ExportedDataObject>,
}

impl PublishedEntryMetadata {
    pub fn new(
        provenance: crate::TerminalMachineProvenance,
        has_bound_applications: bool,
        mut entry_custody: Vec<DeclarationOwner>,
        mut calling_custody: Result<Vec<DeclarationOwner>, String>,
        mut calling_locations: Vec<CallingLocationRow>,
    ) -> Self {
        entry_custody.sort_unstable_by_key(|row| row.0);
        if let Ok(rows) = &mut calling_custody {
            rows.sort_unstable_by_key(|row| row.0);
        }
        calling_locations.sort_unstable_by_key(|row| row.0);
        calling_locations.dedup_by_key(|row| row.0);
        Self {
            provenance,
            has_bound_applications,
            entry_custody,
            calling_custody,
            calling_locations,
            exported_data: Vec::new(),
        }
    }

    pub fn with_exported_data(mut self, exported_data: Vec<ExportedDataObject>) -> Self {
        self.exported_data = exported_data;
        self
    }

    pub fn exported_data(&self) -> &[ExportedDataObject] {
        &self.exported_data
    }

    pub fn validate_declarations(&self, module: &terminal_psi::TerminalModule) -> bool {
        fn matches(
            rows: &[DeclarationOwner],
            requested: impl Iterator<Item = terminal_psi::TerminalIdentityIndex>,
        ) -> bool {
            let mut expected: Vec<_> = requested.collect();
            expected.sort_unstable();
            expected.dedup();
            rows.iter().map(|row| row.0).eq(expected)
        }
        let mut calling_declarations: Vec<_> = module
            .interfaces
            .calling_policy_requests
            .iter()
            .filter_map(|request| request.declaration.as_ref().ok().copied())
            .collect();
        calling_declarations.sort_unstable();
        calling_declarations.dedup();
        let locations_valid = self
            .calling_locations
            .windows(2)
            .all(|pair| pair[0].0 < pair[1].0)
            && self
                .calling_locations
                .iter()
                .all(|row| calling_declarations.binary_search(&row.0).is_ok());
        matches(
            &self.entry_custody,
            module
                .interfaces
                .program_entry_contracts
                .iter()
                .map(|entry| entry.schema_declaration),
        ) && self
            .calling_custody
            .as_ref()
            .map_or(true, |rows| matches(rows, calling_declarations.into_iter()))
            && locations_valid
    }

    pub fn calling_relationship_location(
        &self,
        declaration: terminal_psi::TerminalIdentityIndex,
    ) -> Option<&CallingRelationshipLocation> {
        let index = self
            .calling_locations
            .binary_search_by_key(&declaration, |row| row.0)
            .ok()?;
        Some(&self.calling_locations[index].1)
    }

    pub fn require_calling_custody(&self) -> Result<(), String> {
        self.calling_custody
            .as_ref()
            .map(|_| ())
            .map_err(Clone::clone)
    }

    pub fn calling_schema_custody(
        &self,
        declaration: terminal_psi::TerminalIdentityIndex,
    ) -> Result<DeclarationCustody, String> {
        Self::owner(
            self.calling_custody.as_ref().map_err(Clone::clone)?,
            declaration,
        )
    }

    pub fn has_bound_applications(&self) -> bool {
        self.has_bound_applications
    }

    pub fn machine_provenance(&self) -> &crate::TerminalMachineProvenance {
        &self.provenance
    }
    pub fn entry_schema_custody(
        &self,
        declaration: terminal_psi::TerminalIdentityIndex,
    ) -> Result<DeclarationCustody, String> {
        Self::owner(&self.entry_custody, declaration)
    }

    fn owner(
        rows: &[DeclarationOwner],
        declaration: terminal_psi::TerminalIdentityIndex,
    ) -> Result<DeclarationCustody, String> {
        let index = rows
            .binary_search_by_key(&declaration, |row| row.0)
            .map_err(|_| "selected declaration has no authenticated source custody".to_owned())?;
        rows[index].1.clone()
    }
}
