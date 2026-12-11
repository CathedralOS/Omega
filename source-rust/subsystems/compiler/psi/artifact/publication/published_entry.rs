//! Declaration owners and machine names issued with a portable program.

use record_storage::{
    Record, RecordError, RecordLimits, RecordReader, RecordSizeAndTagEncoding, RecordWriter,
};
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
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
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

const EXPORTED_DATA_EXTENSION_TAG: u8 = 1;

#[derive(Debug, Clone, Eq)]
pub struct PublishedEntryMetadata {
    // A received publication must reproduce the manifest of its original v4 envelope.
    size_and_tag_encoding: RecordSizeAndTagEncoding,
    provenance: crate::TerminalMachineProvenance,
    has_bound_applications: bool,
    entry_custody: Vec<DeclarationOwner>,
    calling_custody: Result<Vec<DeclarationOwner>, String>,
    calling_locations: Vec<CallingLocationRow>,
    exported_data: Vec<ExportedDataObject>,
}

impl PartialEq for PublishedEntryMetadata {
    fn eq(&self, other: &Self) -> bool {
        self.provenance == other.provenance
            && self.has_bound_applications == other.has_bound_applications
            && self.entry_custody == other.entry_custody
            && self.calling_custody == other.calling_custody
            && self.calling_locations == other.calling_locations
            && self.exported_data == other.exported_data
    }
}

impl record_storage::Record for PublishedEntryMetadata {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.provenance, output)?;
        record_storage::Record::write(&self.has_bound_applications, output)?;
        record_storage::Record::write(&self.entry_custody, output)?;
        record_storage::Record::write(&self.calling_custody, output)?;
        record_storage::Record::write(&self.calling_locations, output)?;
        // Omit the trailing extension when empty so saved Psi artifacts without
        // shared-library data exports keep byte-identical canonical encoding.
        if !self.exported_data.is_empty() {
            record_storage::Record::write(&EXPORTED_DATA_EXTENSION_TAG, output)?;
            record_storage::Record::write(&self.exported_data, output)?;
        }
        Ok(())
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        reader.record(|reader| {
            let provenance = record_storage::Record::read(reader)?;
            let has_bound_applications = record_storage::Record::read(reader)?;
            let entry_custody = record_storage::Record::read(reader)?;
            let calling_custody = record_storage::Record::read(reader)?;
            let calling_locations = record_storage::Record::read(reader)?;
            let exported_data = match reader.take(1) {
                Err(_) => Vec::new(),
                Ok([EXPORTED_DATA_EXTENSION_TAG]) => {
                    let exports: Vec<ExportedDataObject> = record_storage::Record::read(reader)?;
                    if exports.is_empty() {
                        return Err(reader.error("non-canonical empty exported_data extension"));
                    }
                    exports
                }
                Ok(_) => {
                    return Err(reader.error("unknown PublishedEntryMetadata extension tag"));
                }
            };
            Ok(Self {
                size_and_tag_encoding: reader.size_and_tag_encoding(),
                provenance,
                has_bound_applications,
                entry_custody,
                calling_custody,
                calling_locations,
                exported_data,
            })
        })
    }
}

impl PublishedEntryMetadata {
    pub fn encode_portable(&self, limits: RecordLimits) -> Result<Vec<u8>, RecordError> {
        self.encode_as(limits, self.size_and_tag_encoding)
    }

    fn encode_as(
        &self,
        limits: RecordLimits,
        encoding: RecordSizeAndTagEncoding,
    ) -> Result<Vec<u8>, RecordError> {
        let mut writer = RecordWriter::new(limits).with_size_and_tag_encoding(encoding);
        self.write(&mut writer)?;
        Ok(writer.finish())
    }

    fn read_canonical(
        bytes: &[u8],
        limits: RecordLimits,
        encoding: RecordSizeAndTagEncoding,
    ) -> Result<Self, RecordError> {
        let mut reader =
            RecordReader::<()>::new(bytes, limits)?.with_size_and_tag_encoding(encoding);
        let metadata = Self::read(&mut reader)?;
        reader.finish()?;
        if metadata.encode_portable(limits)? != bytes {
            return Err(RecordError::invalid(0, "noncanonical publication metadata"));
        }
        Ok(metadata)
    }

    /// Both v4 representations were published without a discriminator. Accept
    /// only complete canonical records with one interpretation.
    pub fn decode_portable(bytes: &[u8], limits: RecordLimits) -> Result<Self, RecordError> {
        use RecordSizeAndTagEncoding::{Compact, FixedWidth};
        let compact = Self::read_canonical(bytes, limits, Compact);
        // A fixed-width machine row needs an eight-byte id, an eight-byte
        // string length, and a span presence byte, even for an empty name.
        let fits_fixed_roster = bytes
            .first_chunk::<8>()
            .is_some_and(|count| u64::from_le_bytes(*count) <= ((bytes.len() - 8) / 17) as u64);
        if !fits_fixed_roster {
            return compact;
        }
        match compact {
            Err(error) if error.is_resource_limit() => Err(error),
            Err(_) => Self::read_canonical(bytes, limits, FixedWidth),
            Ok(compact) => {
                // Keep only one decoded allocation tree live during the probe.
                drop(compact);
                match Self::read_canonical(bytes, limits, FixedWidth) {
                    Ok(mut fixed) => {
                        if fixed.encode_as(limits, Compact)? != bytes {
                            return Err(RecordError::invalid(0, "ambiguous publication metadata"));
                        }
                        fixed.size_and_tag_encoding = Compact;
                        Ok(fixed)
                    }
                    Err(error) if error.is_resource_limit() => Err(error),
                    Err(_) => Self::read_canonical(bytes, limits, Compact),
                }
            }
        }
    }

    pub fn new(
        provenance: crate::TerminalMachineProvenance,
        has_bound_applications: bool,
        mut entry_custody: Vec<DeclarationOwner>,
        mut calling_custody: Result<Vec<DeclarationOwner>, String>,
        mut calling_locations: Vec<CallingLocationRow>,
    ) -> Self {
        if entry_custody.len() > 1 {
            entry_custody.sort_unstable_by_key(|row| row.0);
        }
        if let Ok(rows) = &mut calling_custody
            && rows.len() > 1
        {
            rows.sort_unstable_by_key(|row| row.0);
        }
        if calling_locations.len() > 1 {
            calling_locations.sort_unstable_by_key(|row| row.0);
            calling_locations.dedup_by_key(|row| row.0);
        }
        Self {
            size_and_tag_encoding: RecordSizeAndTagEncoding::Compact,
            provenance,
            has_bound_applications,
            entry_custody,
            calling_custody,
            calling_locations,
            exported_data: Vec::new(),
        }
    }

    pub fn with_exported_data(mut self, mut exported_data: Vec<ExportedDataObject>) -> Self {
        for object in &mut exported_data {
            if object.relocations.len() > 1 {
                object.relocations.sort_unstable();
            }
        }
        if exported_data.len() > 1 {
            exported_data.sort_by(|left, right| {
                left.target
                    .cmp(&right.target)
                    .then_with(|| left.declaration_path.cmp(&right.declaration_path))
            });
        }
        self.exported_data = exported_data;
        self
    }

    pub fn exported_data(&self) -> &[ExportedDataObject] {
        &self.exported_data
    }

    pub fn validate_declarations(&self, module: &terminal_psi::TerminalModule) -> bool {
        let mut calling_declarations =
            Vec::with_capacity(module.interfaces.calling_policy_requests.len());
        for request in &module.interfaces.calling_policy_requests {
            if let Ok(declaration) = request.declaration {
                calling_declarations.push(declaration);
            }
        }
        if calling_declarations.len() > 1 {
            calling_declarations.sort_unstable();
            calling_declarations.dedup();
        }
        let locations_valid = self
            .calling_locations
            .windows(2)
            .all(|pair| pair[0].0 < pair[1].0)
            && self
                .calling_locations
                .iter()
                .all(|row| calling_declarations.binary_search(&row.0).is_ok());
        let exported_data_valid = self.exported_data.windows(2).all(|pair| {
            (&pair[0].target, &pair[0].declaration_path)
                < (&pair[1].target, &pair[1].declaration_path)
        }) && self.exported_data.iter().all(|object| {
            if object.target.is_empty()
                || object.declaration_path.is_empty()
                || object.bytes.is_empty()
                || !object.align.is_power_of_two()
            {
                return false;
            }
            let byte_len = object.bytes.len() as u64;
            let mut prev_end = 0u64;
            for relocation in &object.relocations {
                let Some(end) = relocation.offset.checked_add(8) else {
                    return false;
                };
                if relocation.offset < prev_end || end > byte_len {
                    return false;
                }
                let Ok(start) = usize::try_from(relocation.offset) else {
                    return false;
                };
                if object.bytes[start..start + 8] != [0u8; 8] {
                    return false;
                }
                if module.machine(relocation.target_machine).is_none() {
                    return false;
                }
                prev_end = end;
            }
            true
        });
        let entry_contracts = &module.interfaces.program_entry_contracts;
        let entry_valid = if entry_contracts.is_empty() {
            self.entry_custody.is_empty()
        } else {
            let mut expected = Vec::with_capacity(entry_contracts.len());
            for entry in entry_contracts {
                expected.push(entry.schema_declaration);
            }
            if expected.len() > 1 {
                expected.sort_unstable();
                expected.dedup();
            }
            self.entry_custody
                .iter()
                .map(|row| row.0)
                .eq(expected.iter().copied())
        };
        entry_valid
            && self.calling_custody.as_ref().map_or(true, |rows| {
                rows.iter()
                    .map(|row| row.0)
                    .eq(calling_declarations.iter().copied())
            })
            && locations_valid
            && exported_data_valid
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::MachineId;

    #[test]
    fn both_record_encodings_recover_source_spans_custody_and_exports() {
        use record_storage::RecordSizeAndTagEncoding::{Compact, FixedWidth};
        use semantic_vocabulary::PackageKeyIdentity;
        use source_text::{SourceId, SourceSpan, Span};
        use terminal_psi::TerminalIdentityIndex;

        let machine = MachineId::new(1).unwrap();
        let declaration = TerminalIdentityIndex(311);
        let mut provenance = crate::TerminalMachineProvenance::default();
        provenance.name(
            machine,
            "public_entry".into(),
            Some(SourceSpan::new(SourceId(300), Span::new(200, 401))),
        );
        let metadata = PublishedEntryMetadata::new(
            provenance,
            true,
            vec![(
                declaration,
                Ok(DeclarationCustody::Package(
                    PackageKeyIdentity::from_digest([9; 32]).unwrap(),
                )),
            )],
            Ok(vec![(
                declaration,
                Ok(DeclarationCustody::ToolchainContract),
            )]),
            vec![(
                declaration,
                CallingRelationshipLocation {
                    path: "main.omg".into(),
                    line: 17,
                    column: 10,
                },
            )],
        )
        .with_exported_data(vec![ExportedDataObject {
            target: "linux_x86_64".into(),
            declaration_path: "ENTRY".into(),
            bytes: vec![0; 8],
            align: 8,
            relocations: vec![ExportedDataRelocation {
                offset: 0,
                target_machine: machine,
            }],
        }]);
        let current = metadata.encode_portable(Default::default()).unwrap();
        for encoding in [Compact, FixedWidth] {
            let bytes = metadata.encode_as(Default::default(), encoding).unwrap();
            let restored =
                PublishedEntryMetadata::decode_portable(&bytes, Default::default()).unwrap();
            assert_eq!(restored, metadata);
            assert_eq!(restored.encode_portable(Default::default()).unwrap(), bytes);
            assert_eq!(
                restored.encode_as(Default::default(), Compact).unwrap(),
                current
            );
        }
    }

    #[test]
    fn package_custody_uses_the_counted_digest_in_both_layouts() {
        use record_storage::RecordSizeAndTagEncoding::{Compact, FixedWidth};

        let mut digest = [0; 32];
        digest[0] = 9;
        let metadata = PublishedEntryMetadata::new(
            Default::default(),
            false,
            vec![(
                terminal_psi::TerminalIdentityIndex(311),
                Ok(DeclarationCustody::Package(
                    semantic_vocabulary::PackageKeyIdentity::from_digest(digest).unwrap(),
                )),
            )],
            Ok(vec![]),
            vec![],
        );
        // The Omega publication suite reads these same complete records.
        let mut compact = [0; 46];
        compact[3] = 1;
        compact[4..6].copy_from_slice(&311u16.to_le_bytes());
        compact[10] = 32;
        compact[11] = 9;
        let mut fixed = [0; 91];
        fixed[17] = 1;
        fixed[25..27].copy_from_slice(&311u16.to_le_bytes());
        fixed[34] = 32;
        fixed[42] = 9;
        assert_eq!(
            metadata.encode_as(Default::default(), Compact).unwrap(),
            compact
        );
        assert_eq!(
            metadata.encode_as(Default::default(), FixedWidth).unwrap(),
            fixed
        );
    }

    #[test]
    fn unmarked_canonical_encodings_must_identify_the_same_publication() {
        use record_storage::RecordSizeAndTagEncoding::{Compact, FixedWidth};

        // The fixed-width length of a four-byte name puts seven empty footer
        // bytes after a possible 46-byte compact name. Both are valid UTF-8.
        let mut provenance = crate::TerminalMachineProvenance::default();
        let machine = semantic_vocabulary::MachineId::new((46 << 8) + 1).unwrap();
        provenance.name(machine, "main".into(), None);
        let metadata = PublishedEntryMetadata::new(provenance, false, vec![], Ok(vec![]), vec![]);
        let bytes = metadata.encode_as(Default::default(), FixedWidth).unwrap();
        let previous =
            PublishedEntryMetadata::read_canonical(&bytes, Default::default(), FixedWidth).unwrap();
        let compact =
            PublishedEntryMetadata::read_canonical(&bytes, Default::default(), Compact).unwrap();
        assert_eq!(
            previous.machine_provenance().exact_name(machine),
            Some("main")
        );
        assert_eq!(compact.machine_provenance().exact_name(machine), None);
        let error =
            PublishedEntryMetadata::decode_portable(&bytes, Default::default()).unwrap_err();
        assert_eq!(error.reason, "ambiguous publication metadata");
        // The compact interpretation needs more elements for its longer name.
        // A tight budget cannot establish that the fixed interpretation is unique.
        let small = RecordLimits {
            elements: 20,
            ..RecordLimits::default()
        };
        assert!(PublishedEntryMetadata::read_canonical(&bytes, small, FixedWidth).is_ok());
        assert!(
            PublishedEntryMetadata::decode_portable(&bytes, small)
                .unwrap_err()
                .is_resource_limit()
        );
    }

    #[test]
    fn exported_data_roundtrips_and_preserves_empty_wire_compatibility() {
        let empty = PublishedEntryMetadata::new(
            crate::TerminalMachineProvenance::default(),
            false,
            Vec::new(),
            Ok(Vec::new()),
            Vec::new(),
        );
        let empty_bytes = record_storage::encode(&empty, Default::default()).unwrap();
        let decoded_empty: PublishedEntryMetadata =
            record_storage::decode(&empty_bytes, Default::default()).unwrap();
        assert_eq!(decoded_empty, empty);
        assert!(decoded_empty.exported_data().is_empty());

        // A non-canonical empty extension (tag 1 + length 0) must be rejected.
        let mut non_canonical = empty_bytes.clone();
        non_canonical.push(EXPORTED_DATA_EXTENSION_TAG);
        non_canonical.extend_from_slice(&0u64.to_le_bytes());
        assert!(
            record_storage::decode::<PublishedEntryMetadata>(&non_canonical, Default::default())
                .is_err(),
            "empty trailing extension must be rejected as non-canonical"
        );

        let with_data = empty.with_exported_data(vec![ExportedDataObject {
            target: "linux_x86_64".into(),
            declaration_path: "CLAP_ENTRY".into(),
            bytes: vec![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            align: 8,
            relocations: vec![ExportedDataRelocation {
                offset: 8,
                target_machine: MachineId::new(1).unwrap(),
            }],
        }]);
        let populated_bytes = record_storage::encode(&with_data, Default::default()).unwrap();
        assert!(populated_bytes.starts_with(&empty_bytes));
        assert_eq!(
            populated_bytes[empty_bytes.len()],
            EXPORTED_DATA_EXTENSION_TAG
        );
        let decoded_populated: PublishedEntryMetadata =
            record_storage::decode(&populated_bytes, Default::default()).unwrap();
        assert_eq!(decoded_populated, with_data);
        assert_eq!(decoded_populated.exported_data().len(), 1);
    }
}
