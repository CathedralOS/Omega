//! Declaration owners and machine names issued with a portable program.

// Support record for serialized entry/calling custody, calling-relationship
// source locations, and target-scoped exported data and machine tables.

use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

type DeclarationOwner = (
    terminal_psi::TerminalIdentityIndex,
    Result<DeclarationCustody, Box<str>>,
);

/// Portable source location of a `Calling<Policy>` relationship, independent of
/// host checkout paths and invocation-local `SourceId` numbering.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct CallingRelationshipLocation {
    pub path: Box<str>,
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
    pub target: Box<str>,
    pub declaration_path: Box<str>,
    pub bytes: Vec<u8>,
    pub align: u64,
    pub relocations: Vec<ExportedDataRelocation>,
}

/// Target-specific Product selection, already resolved to a checked machine.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ExportedMachine {
    pub target: Box<str>,
    pub declaration_path: Box<str>,
    pub machine: semantic_vocabulary::MachineId,
}

/// Target-scoped Build CPU feature policy snapshot preserved in saved `.psi`
/// publication metadata (`arch_tag`: `1` = x86-64, `2` = AArch64).
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PublishedTargetCpuFeatures {
    pub target: Box<str>,
    pub arch_tag: u8,
    pub guaranteed_bits: u32,
    pub disabled_bits: u32,
}

pub const TARGET_CPU_FEATURES_ARCH_X86_64: u8 = 1;
pub const TARGET_CPU_FEATURES_ARCH_AARCH64: u8 = 2;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedEntryMetadata {
    provenance: crate::TerminalMachineProvenance,
    has_bound_applications: bool,
    entry_custody: Vec<DeclarationOwner>, // Sorted ascending by `TerminalIdentityIndex`.
    calling_custody: Result<Vec<DeclarationOwner>, Box<str>>, // `Ok` rows sorted ascending by `TerminalIdentityIndex`.
    calling_locations: Vec<CallingLocationRow>, // Strictly ascending and deduplicated by `TerminalIdentityIndex`.
    exported_data: Vec<ExportedDataObject>, // Strictly ascending by `(target, declaration_path)`.
    exported_machines: Vec<ExportedMachine>, // Strictly ascending by `(target, declaration_path)`, disjoint from `exported_data`.
    target_cpu_features: Vec<PublishedTargetCpuFeatures>, // Optional trailing canonical table sorted strictly ascending by `target`.
}

impl record_storage::Record for PublishedEntryMetadata {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            record_storage::Record::write(&self.provenance, output)?;
            record_storage::Record::write(&self.has_bound_applications, output)?;
            record_storage::Record::write(&self.entry_custody, output)?;
            record_storage::Record::write(&self.calling_custody, output)?;
            record_storage::Record::write(&self.calling_locations, output)?;
            record_storage::Record::write(&self.exported_data, output)?;
            record_storage::Record::write(&self.exported_machines, output)?;
            if !self.target_cpu_features.is_empty() {
                record_storage::Record::write(&self.target_cpu_features, output)?;
            }
            Ok(())
        })
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        reader.record(|reader| {
            let provenance = record_storage::Record::read(reader)?;
            let has_bound_applications = record_storage::Record::read(reader)?;
            let entry_custody: Vec<DeclarationOwner> = record_storage::Record::read(reader)?;
            if !entry_custody.windows(2).all(|pair| pair[0].0 < pair[1].0) {
                return Err(reader.error("entry_custody rows are not strictly ascending"));
            }
            let calling_custody: Result<Vec<DeclarationOwner>, Box<str>> =
                record_storage::Record::read(reader)?;
            if let Ok(rows) = &calling_custody
                && !rows.windows(2).all(|pair| pair[0].0 < pair[1].0)
            {
                return Err(reader.error("calling_custody rows are not strictly ascending"));
            }
            let calling_locations: Vec<CallingLocationRow> = record_storage::Record::read(reader)?;
            if !calling_locations
                .windows(2)
                .all(|pair| pair[0].0 < pair[1].0)
            {
                return Err(reader.error("calling_locations rows are not strictly ascending"));
            }
            let exported_data: Vec<ExportedDataObject> = record_storage::Record::read(reader)?;
            let exported_machines: Vec<ExportedMachine> = record_storage::Record::read(reader)?;
            let target_cpu_features: Vec<PublishedTargetCpuFeatures> = if reader.remaining_bytes()
                > 0
            {
                let rows: Vec<PublishedTargetCpuFeatures> = record_storage::Record::read(reader)?;
                if rows.is_empty() {
                    return Err(reader.error(
                        "empty target_cpu_features table must be omitted for canonical encoding",
                    ));
                }
                rows
            } else {
                Vec::new()
            };
            let metadata = Self {
                provenance,
                has_bound_applications,
                entry_custody,
                calling_custody,
                calling_locations,
                exported_data,
                exported_machines,
                target_cpu_features,
            };
            metadata
                .validate_exported_tables_structure()
                .map_err(|reason| reader.error(reason))?;
            metadata
                .validate_target_cpu_features_structure()
                .map_err(|reason| reader.error(reason))?;
            Ok(metadata)
        })
    }
}

fn validate_exported_data_structure(object: &ExportedDataObject) -> Result<(), &'static str> {
    if object.target.is_empty()
        || object.declaration_path.is_empty()
        || object.bytes.is_empty()
        || !object.align.is_power_of_two()
    {
        return Err("exported data object has invalid header or alignment");
    }
    let byte_len = object.bytes.len() as u64;
    let mut prev_end = 0u64;
    for relocation in &object.relocations {
        let Some(end) = relocation.offset.checked_add(8) else {
            return Err("exported data relocation offset overflowed");
        };
        // Relocation slots must be non-overlapping, in-bounds, and
        // zero-filled in the raw object bytes before native patching.
        if relocation.offset < prev_end || end > byte_len {
            return Err("exported data relocation is out of order or out of bounds");
        }
        let Ok(start) = usize::try_from(relocation.offset) else {
            return Err("exported data relocation offset exceeds addressable size");
        };
        if object.bytes[start..start + 8] != [0u8; 8] {
            return Err("exported data relocation slot is not zero-filled");
        }
        prev_end = end;
    }
    Ok(())
}

impl PublishedEntryMetadata {
    pub fn new(
        provenance: crate::TerminalMachineProvenance,
        has_bound_applications: bool,
        mut entry_custody: Vec<DeclarationOwner>,
        mut calling_custody: Result<Vec<DeclarationOwner>, Box<str>>,
        mut calling_locations: Vec<CallingLocationRow>,
    ) -> Self {
        if entry_custody.len() > 1 && !entry_custody.is_sorted_by_key(|row| row.0) {
            entry_custody.sort_unstable_by_key(|row| row.0);
        }
        if let Ok(rows) = &mut calling_custody
            && rows.len() > 1
            && !rows.is_sorted_by_key(|row| row.0)
        {
            rows.sort_unstable_by_key(|row| row.0);
        }
        if calling_locations.len() > 1
            && !calling_locations
                .windows(2)
                .all(|pair| pair[0].0 < pair[1].0)
        {
            if !calling_locations.is_sorted_by_key(|row| row.0) {
                calling_locations.sort_unstable_by_key(|row| row.0);
            }
            if calling_locations
                .windows(2)
                .any(|pair| pair[0].0 == pair[1].0)
            {
                calling_locations.dedup_by_key(|row| row.0);
            }
        }
        Self {
            provenance,
            has_bound_applications,
            entry_custody,
            calling_custody,
            calling_locations,
            exported_data: Vec::new(),
            exported_machines: Vec::new(),
            target_cpu_features: Vec::new(),
        }
    }

    pub fn with_exported_data(mut self, mut exported_data: Vec<ExportedDataObject>) -> Self {
        for object in &mut exported_data {
            if object.relocations.len() > 1 && !object.relocations.is_sorted() {
                object.relocations.sort_unstable();
            }
        }
        if exported_data.len() > 1
            && !exported_data.is_sorted_by(|left, right| {
                (&left.target, &left.declaration_path) <= (&right.target, &right.declaration_path)
            })
        {
            exported_data.sort_by(|left, right| {
                left.target
                    .cmp(&right.target)
                    .then_with(|| left.declaration_path.cmp(&right.declaration_path))
            });
        }
        self.exported_data = exported_data;
        self
    }

    pub fn with_exported_machines(mut self, mut machines: Vec<ExportedMachine>) -> Self {
        machines.sort_unstable_by(|left, right| {
            (&left.target, &left.declaration_path).cmp(&(&right.target, &right.declaration_path))
        });
        self.exported_machines = machines;
        self
    }

    pub fn with_target_cpu_features(mut self, mut rows: Vec<PublishedTargetCpuFeatures>) -> Self {
        rows.sort_unstable_by(|left, right| left.target.cmp(&right.target));
        rows.dedup_by(|left, right| left.target == right.target);
        self.target_cpu_features = rows;
        self
    }

    pub fn target_cpu_features_rows(&self) -> &[PublishedTargetCpuFeatures] {
        &self.target_cpu_features
    }

    pub fn target_cpu_features(&self, target: &str) -> Option<&PublishedTargetCpuFeatures> {
        let index = self
            .target_cpu_features
            .binary_search_by(|row| row.target.as_ref().cmp(target))
            .ok()?;
        Some(&self.target_cpu_features[index])
    }

    fn validate_target_cpu_features_structure(&self) -> Result<(), &'static str> {
        if !self
            .target_cpu_features
            .windows(2)
            .all(|pair| pair[0].target < pair[1].target)
        {
            return Err("target_cpu_features rows are not strictly ascending by target");
        }
        for row in &self.target_cpu_features {
            if row.target.is_empty() {
                return Err("target_cpu_features row has empty target name");
            }
            if row.arch_tag != TARGET_CPU_FEATURES_ARCH_X86_64
                && row.arch_tag != TARGET_CPU_FEATURES_ARCH_AARCH64
            {
                return Err("target_cpu_features row has unknown architecture tag");
            }
            if (row.guaranteed_bits & row.disabled_bits) != 0 {
                return Err("target_cpu_features row both guarantees and disables a CPU feature");
            }
        }
        Ok(())
    }

    pub fn exported_machines(&self) -> &[ExportedMachine] {
        &self.exported_machines
    }

    /// The Build key is exact. A different alias or target is a different export.
    pub fn exported_machine(
        &self,
        target: &str,
        path: &str,
    ) -> Option<semantic_vocabulary::MachineId> {
        let index = self
            .exported_machines
            .binary_search_by(|row| {
                (row.target.as_ref(), row.declaration_path.as_ref()).cmp(&(target, path))
            })
            .ok()?;
        Some(self.exported_machines[index].machine)
    }

    pub fn exported_object(&self, target: &str, path: &str) -> Option<&ExportedDataObject> {
        let index = self
            .exported_data
            .binary_search_by(|row| {
                (row.target.as_ref(), row.declaration_path.as_ref()).cmp(&(target, path))
            })
            .ok()?;
        self.exported_data.get(index)
    }

    pub fn exported_data(&self) -> &[ExportedDataObject] {
        &self.exported_data
    }

    fn validate_exported_tables_structure(&self) -> Result<(), &'static str> {
        if !self.exported_data.windows(2).all(|pair| {
            (&pair[0].target, &pair[0].declaration_path)
                < (&pair[1].target, &pair[1].declaration_path)
        }) {
            return Err("exported_data rows are not strictly ascending");
        }
        for object in &self.exported_data {
            validate_exported_data_structure(object)?;
        }
        if !self.exported_machines.windows(2).all(|pair| {
            (&pair[0].target, &pair[0].declaration_path)
                < (&pair[1].target, &pair[1].declaration_path)
        }) {
            return Err("exported_machines rows are not strictly ascending");
        }
        for export in &self.exported_machines {
            if export.target.is_empty() || export.declaration_path.is_empty() {
                return Err("exported machine has empty target or declaration path");
            }
            if self
                .exported_object(&export.target, &export.declaration_path)
                .is_some()
            {
                return Err("exported machine collides with exported data object");
            }
        }
        Ok(())
    }

    pub fn validate_declarations(&self, module: &terminal_psi::TerminalModule) -> bool {
        if !self.provenance.references_known_machines(module) {
            return false;
        }
        if !self
            .calling_locations
            .windows(2)
            .all(|pair| pair[0].0 < pair[1].0)
        {
            return false;
        }
        if self.validate_exported_tables_structure().is_err() {
            return false;
        }
        let foreign_export_uses_unsized_bool = |machine_id: semantic_vocabulary::MachineId| {
            let Some(machine) = module.machine(machine_id) else {
                return true;
            };
            let param_unsized = machine.parameters.iter().any(|parameter| {
                parameter.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean
            });
            let result_unsized = matches!(
                machine.result,
                terminal_psi::TerminalMachineResult::Scalar(ref result)
                    if result.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean
            );
            param_unsized || result_unsized
        };
        if self.exported_data.iter().any(|object| {
            object
                .relocations
                .iter()
                .any(|relocation| foreign_export_uses_unsized_bool(relocation.target_machine))
        }) {
            return false;
        }
        if self
            .exported_machines
            .iter()
            .any(|export| foreign_export_uses_unsized_bool(export.machine))
        {
            return false;
        }

        let entry_contracts = &module.interfaces.program_entry_contracts;
        let entry_valid = if entry_contracts.is_empty() {
            self.entry_custody.is_empty()
        } else if entry_contracts
            .windows(2)
            .all(|pair| pair[0].schema_declaration < pair[1].schema_declaration)
        {
            self.entry_custody.len() == entry_contracts.len()
                && self
                    .entry_custody
                    .iter()
                    .zip(entry_contracts)
                    .all(|(row, entry)| row.0 == entry.schema_declaration)
        } else {
            let mut expected = Vec::with_capacity(entry_contracts.len());
            for entry in entry_contracts {
                expected.push(entry.schema_declaration);
            }
            expected.sort_unstable();
            expected.dedup();
            self.entry_custody
                .iter()
                .map(|row| row.0)
                .eq(expected.iter().copied())
        };
        if !entry_valid {
            return false;
        }

        let calling_requests = &module.interfaces.calling_policy_requests;
        let mut previous_declaration = None;
        let mut requests_strictly_ascending = true;
        for request in calling_requests {
            if let Ok(declaration) = request.declaration {
                if previous_declaration.is_some_and(|prior| prior >= declaration) {
                    requests_strictly_ascending = false;
                    break;
                }
                previous_declaration = Some(declaration);
            }
        }
        if requests_strictly_ascending {
            let calling_custody_valid = self.calling_custody.as_ref().map_or(true, |rows| {
                rows.iter().map(|row| row.0).eq(calling_requests
                    .iter()
                    .filter_map(|request| request.declaration.as_ref().ok().copied()))
            });
            if !calling_custody_valid {
                return false;
            }
            // Both `self.calling_locations` and the `Ok` request declarations are strictly ascending.
            let mut location_index = 0usize;
            for request in calling_requests {
                let Ok(declaration) = request.declaration else {
                    continue;
                };
                if location_index == self.calling_locations.len() {
                    break;
                }
                let expected = self.calling_locations[location_index].0;
                if declaration == expected {
                    location_index += 1;
                } else if declaration > expected {
                    return false;
                }
            }
            return location_index == self.calling_locations.len();
        }

        let mut calling_declarations = Vec::with_capacity(calling_requests.len());
        for request in calling_requests {
            if let Ok(declaration) = request.declaration {
                calling_declarations.push(declaration);
            }
        }
        if calling_declarations.len() > 1
            && !calling_declarations
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !calling_declarations.is_sorted() {
                calling_declarations.sort_unstable();
            }
            calling_declarations.dedup();
        }
        let calling_custody_valid = self.calling_custody.as_ref().map_or(true, |rows| {
            rows.iter()
                .map(|row| row.0)
                .eq(calling_declarations.iter().copied())
        });
        if !calling_custody_valid {
            return false;
        }
        let mut location_index = 0usize;
        for &declaration in &calling_declarations {
            if location_index == self.calling_locations.len() {
                break;
            }
            let expected = self.calling_locations[location_index].0;
            if declaration == expected {
                location_index += 1;
            } else if declaration > expected {
                return false;
            }
        }
        location_index == self.calling_locations.len()
    }

    /// Validates this publication metadata against pre-extracted module header
    /// tables without rehydrating a wire-compacted `TerminalModule`.
    pub fn validate_declarations_against_facts(
        &self,
        machine_ids: &[semantic_vocabulary::MachineId],
        unoptimized_machine_ids: &[semantic_vocabulary::MachineId],
        entry_declarations: &[terminal_psi::TerminalIdentityIndex],
        calling_requests: &[Option<terminal_psi::TerminalIdentityIndex>],
    ) -> bool {
        if !self
            .provenance
            .references_known_machine_ids(machine_ids, unoptimized_machine_ids)
        {
            return false;
        }
        if !self
            .calling_locations
            .windows(2)
            .all(|pair| pair[0].0 < pair[1].0)
        {
            return false;
        }
        if self.validate_exported_tables_structure().is_err() {
            return false;
        }
        if self.exported_data.iter().any(|object| {
            object.relocations.iter().any(|relocation| {
                machine_ids
                    .binary_search(&relocation.target_machine)
                    .is_err()
            })
        }) {
            return false;
        }
        if self
            .exported_machines
            .iter()
            .any(|export| machine_ids.binary_search(&export.machine).is_err())
        {
            return false;
        }

        let entry_valid = if entry_declarations.is_empty() {
            self.entry_custody.is_empty()
        } else if entry_declarations.windows(2).all(|pair| pair[0] < pair[1]) {
            self.entry_custody.len() == entry_declarations.len()
                && self
                    .entry_custody
                    .iter()
                    .zip(entry_declarations)
                    .all(|(row, &decl)| row.0 == decl)
        } else {
            let mut expected = entry_declarations.to_vec();
            expected.sort_unstable();
            expected.dedup();
            self.entry_custody
                .iter()
                .map(|row| row.0)
                .eq(expected.iter().copied())
        };
        if !entry_valid {
            return false;
        }

        let mut previous_declaration = None;
        let mut requests_strictly_ascending = true;
        for declaration in calling_requests.iter().flatten().copied() {
            if previous_declaration.is_some_and(|prior| prior >= declaration) {
                requests_strictly_ascending = false;
                break;
            }
            previous_declaration = Some(declaration);
        }
        if requests_strictly_ascending {
            let calling_custody_valid = self.calling_custody.as_ref().map_or(true, |rows| {
                rows.iter()
                    .map(|row| row.0)
                    .eq(calling_requests.iter().flatten().copied())
            });
            if !calling_custody_valid {
                return false;
            }
            let mut location_index = 0usize;
            for declaration in calling_requests.iter().flatten().copied() {
                if location_index == self.calling_locations.len() {
                    break;
                }
                let expected = self.calling_locations[location_index].0;
                if declaration == expected {
                    location_index += 1;
                } else if declaration > expected {
                    return false;
                }
            }
            return location_index == self.calling_locations.len();
        }

        let mut calling_declarations: Vec<terminal_psi::TerminalIdentityIndex> =
            calling_requests.iter().flatten().copied().collect();
        if calling_declarations.len() > 1
            && !calling_declarations
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !calling_declarations.is_sorted() {
                calling_declarations.sort_unstable();
            }
            calling_declarations.dedup();
        }
        let calling_custody_valid = self.calling_custody.as_ref().map_or(true, |rows| {
            rows.iter()
                .map(|row| row.0)
                .eq(calling_declarations.iter().copied())
        });
        if !calling_custody_valid {
            return false;
        }
        let mut location_index = 0usize;
        for &declaration in &calling_declarations {
            if location_index == self.calling_locations.len() {
                break;
            }
            let expected = self.calling_locations[location_index].0;
            if declaration == expected {
                location_index += 1;
            } else if declaration > expected {
                return false;
            }
        }
        location_index == self.calling_locations.len()
    }

    pub fn calling_relationship_location(
        &self,
        declaration: terminal_psi::TerminalIdentityIndex,
    ) -> Option<&CallingRelationshipLocation> {
        let first = self.calling_locations.first()?;
        if declaration <= first.0 {
            return (declaration == first.0).then_some(&first.1);
        }
        let last_index = self.calling_locations.len() - 1;
        let last = &self.calling_locations[last_index];
        if declaration >= last.0 {
            return (declaration == last.0).then_some(&last.1);
        }
        if last_index <= 1 {
            return None;
        }
        if let Ok(offset) = usize::try_from(declaration.0 - first.0.0)
            && let Some(candidate) = self.calling_locations.get(offset)
            && candidate.0 == declaration
        {
            return Some(&candidate.1);
        }
        let offset = self.calling_locations[1..last_index]
            .binary_search_by_key(&declaration, |row| row.0)
            .ok()?;
        Some(&self.calling_locations[1 + offset].1)
    }

    pub fn require_calling_custody(&self) -> Result<(), String> {
        self.calling_custody
            .as_ref()
            .map(|_| ())
            .map_err(|reason| reason.to_string())
    }

    pub fn calling_schema_custody(
        &self,
        declaration: terminal_psi::TerminalIdentityIndex,
    ) -> Result<DeclarationCustody, String> {
        Self::owner(
            self.calling_custody
                .as_ref()
                .map_err(|reason| reason.to_string())?,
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
        let missing = || "selected declaration has no authenticated source custody".to_owned();
        let convert = |entry: &Result<DeclarationCustody, Box<str>>| match entry {
            Ok(custody) => Ok(*custody),
            Err(reason) => Err(reason.to_string()),
        };
        let first = rows.first().ok_or_else(missing)?;
        if declaration <= first.0 {
            return if declaration == first.0 {
                convert(&first.1)
            } else {
                Err(missing())
            };
        }
        let last_index = rows.len() - 1;
        let last = &rows[last_index];
        if declaration >= last.0 {
            return if declaration == last.0 {
                convert(&last.1)
            } else {
                Err(missing())
            };
        }
        if last_index <= 1 {
            return Err(missing());
        }
        if let Ok(offset) = usize::try_from(declaration.0 - first.0.0)
            && let Some(candidate) = rows.get(offset)
            && candidate.0 == declaration
        {
            return convert(&candidate.1);
        }
        let offset = rows[1..last_index]
            .binary_search_by_key(&declaration, |row| row.0)
            .map_err(|_| missing())?;
        convert(&rows[1 + offset].1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::MachineId;

    #[test]
    fn exported_data_and_machines_roundtrip_unconditionally() {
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
        assert!(decoded_empty.exported_machines().is_empty());

        // Trailing bytes after the unconditional exported tables must reject.
        let mut with_trailing = empty_bytes.clone();
        with_trailing.push(1);
        assert!(
            record_storage::decode::<PublishedEntryMetadata>(&with_trailing, Default::default())
                .is_err(),
            "trailing bytes after exported tables must be rejected"
        );
        // Truncating the trailing empty exported_machines length must reject.
        assert!(
            record_storage::decode::<PublishedEntryMetadata>(
                &empty_bytes[..empty_bytes.len() - 1],
                Default::default()
            )
            .is_err(),
            "truncated exported tables must be rejected"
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
        let decoded_populated: PublishedEntryMetadata =
            record_storage::decode(&populated_bytes, Default::default()).unwrap();
        assert_eq!(decoded_populated, with_data);
        assert_eq!(decoded_populated.exported_data().len(), 1);
        let machine = MachineId::new(1).unwrap();
        for base in [decoded_empty, decoded_populated] {
            let publication = base.with_exported_machines(vec![ExportedMachine {
                target: "linux_x86_64".into(),
                declaration_path: "|math|::add".into(),
                machine,
            }]);
            let bytes = record_storage::encode(&publication, Default::default()).unwrap();
            let decoded: PublishedEntryMetadata =
                record_storage::decode(&bytes, Default::default()).unwrap();
            assert_eq!(decoded, publication);
            assert_eq!(
                decoded.exported_machine("linux_x86_64", "|math|::add"),
                Some(machine)
            );
            for path in ["add", "|other|::add", "other::add", "|unclosed"] {
                assert_eq!(decoded.exported_machine("linux_x86_64", path), None);
            }
            assert_eq!(
                decoded.exported_machine("windows_x86_64", "|math|::add"),
                None
            );
        }
    }

    #[test]
    fn validate_declarations_checks_sorted_and_unsorted_calling_and_entry_sets() {
        use terminal_psi::{
            CallingPolicyRequest, TerminalIdentityIndex, TerminalProgramEntryContract,
        };

        let decl_a = TerminalIdentityIndex(1);
        let decl_b = TerminalIdentityIndex(3);
        let decl_c = TerminalIdentityIndex(5);
        let declaration_unknown = TerminalIdentityIndex(9);
        let mut module = terminal_psi::TerminalModule::declarations();
        module.interfaces.program_entry_contracts = vec![
            TerminalProgramEntryContract {
                target: "linux_x86_64".into(),
                entry: MachineId::new(1).unwrap(),
                schema_declaration: decl_a,
                schema_application: decl_a,
                physical_source_digest: [0u8; 32],
            },
            TerminalProgramEntryContract {
                target: "linux_x86_64".into(),
                entry: MachineId::new(2).unwrap(),
                schema_declaration: decl_b,
                schema_application: decl_b,
                physical_source_digest: [0u8; 32],
            },
        ];
        let make_calling = |declaration| CallingPolicyRequest {
            declaration: Ok(declaration),
            display_name: "calling".into(),
            instances: Ok(Vec::new()),
        };
        module.interfaces.calling_policy_requests =
            vec![make_calling(decl_a), make_calling(decl_c)];

        let metadata = PublishedEntryMetadata::new(
            crate::TerminalMachineProvenance::default(),
            false,
            vec![
                (decl_a, Ok(DeclarationCustody::Toolchain)),
                (decl_b, Ok(DeclarationCustody::Toolchain)),
            ],
            Ok(vec![
                (decl_a, Ok(DeclarationCustody::Toolchain)),
                (decl_c, Ok(DeclarationCustody::Toolchain)),
            ]),
            vec![(
                decl_c,
                CallingRelationshipLocation {
                    path: "app.omg".into(),
                    line: 10,
                    column: 4,
                },
            )],
        );
        assert!(metadata.validate_declarations(&module));

        // Unsorted + duplicated requests and entry contracts take the fallback path.
        module.interfaces.program_entry_contracts.reverse();
        module.interfaces.calling_policy_requests = vec![
            make_calling(decl_c),
            make_calling(decl_a),
            make_calling(decl_c),
        ];
        assert!(metadata.validate_declarations(&module));

        // Location naming an unknown calling declaration is rejected on both paths.
        let bad_location = PublishedEntryMetadata::new(
            crate::TerminalMachineProvenance::default(),
            false,
            vec![
                (decl_a, Ok(DeclarationCustody::Toolchain)),
                (decl_b, Ok(DeclarationCustody::Toolchain)),
            ],
            Ok(vec![
                (decl_a, Ok(DeclarationCustody::Toolchain)),
                (decl_c, Ok(DeclarationCustody::Toolchain)),
            ]),
            vec![(
                declaration_unknown,
                CallingRelationshipLocation {
                    path: "app.omg".into(),
                    line: 1,
                    column: 1,
                },
            )],
        );
        assert!(!bad_location.validate_declarations(&module));
        module.interfaces.calling_policy_requests =
            vec![make_calling(decl_a), make_calling(decl_c)];
        assert!(!bad_location.validate_declarations(&module));
    }

    #[test]
    fn published_entry_metadata_decode_rejects_malformed_tables_and_relocations() {
        use terminal_psi::TerminalIdentityIndex;

        let machine = MachineId::new(1).unwrap();
        let decl_a = TerminalIdentityIndex(1);
        let decl_b = TerminalIdentityIndex(2);
        let location = |path: &str| CallingRelationshipLocation {
            path: path.into(),
            line: 1,
            column: 1,
        };
        let valid_object = |path: &str| ExportedDataObject {
            target: "linux_x86_64".into(),
            declaration_path: path.into(),
            bytes: vec![0u8; 16],
            align: 8,
            relocations: vec![ExportedDataRelocation {
                offset: 8,
                target_machine: machine,
            }],
        };

        let encode_raw = |entry_custody: Vec<DeclarationOwner>,
                          calling_custody: Result<Vec<DeclarationOwner>, Box<str>>,
                          calling_locations: Vec<CallingLocationRow>,
                          exported_data: Vec<ExportedDataObject>,
                          exported_machines: Vec<ExportedMachine>| {
            let raw = PublishedEntryMetadata {
                provenance: crate::TerminalMachineProvenance::default(),
                has_bound_applications: false,
                entry_custody,
                calling_custody,
                calling_locations,
                exported_data,
                exported_machines,
                target_cpu_features: Vec::new(),
            };
            record_storage::encode(&raw, Default::default()).unwrap()
        };

        let forged_cases: &[(&str, Vec<u8>)] = &[
            (
                "unsorted entry_custody",
                encode_raw(
                    vec![
                        (decl_b, Ok(DeclarationCustody::Toolchain)),
                        (decl_a, Ok(DeclarationCustody::Toolchain)),
                    ],
                    Ok(Vec::new()),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                ),
            ),
            (
                "duplicate entry_custody",
                encode_raw(
                    vec![
                        (decl_a, Ok(DeclarationCustody::Toolchain)),
                        (decl_a, Ok(DeclarationCustody::Toolchain)),
                    ],
                    Ok(Vec::new()),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                ),
            ),
            (
                "unsorted calling_custody",
                encode_raw(
                    Vec::new(),
                    Ok(vec![
                        (decl_b, Ok(DeclarationCustody::Toolchain)),
                        (decl_a, Ok(DeclarationCustody::Toolchain)),
                    ]),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                ),
            ),
            (
                "unsorted calling_locations",
                encode_raw(
                    Vec::new(),
                    Ok(Vec::new()),
                    vec![(decl_b, location("b.omg")), (decl_a, location("a.omg"))],
                    Vec::new(),
                    Vec::new(),
                ),
            ),
            (
                "unsorted exported_data",
                encode_raw(
                    Vec::new(),
                    Ok(Vec::new()),
                    Vec::new(),
                    vec![valid_object("B"), valid_object("A")],
                    Vec::new(),
                ),
            ),
            (
                "non-power-of-two exported_data alignment",
                encode_raw(
                    Vec::new(),
                    Ok(Vec::new()),
                    Vec::new(),
                    vec![ExportedDataObject {
                        align: 3,
                        ..valid_object("A")
                    }],
                    Vec::new(),
                ),
            ),
            (
                "non-zeroed relocation slot",
                encode_raw(
                    Vec::new(),
                    Ok(Vec::new()),
                    Vec::new(),
                    vec![ExportedDataObject {
                        bytes: vec![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
                        ..valid_object("A")
                    }],
                    Vec::new(),
                ),
            ),
            (
                "overlapping relocations",
                encode_raw(
                    Vec::new(),
                    Ok(Vec::new()),
                    Vec::new(),
                    vec![ExportedDataObject {
                        relocations: vec![
                            ExportedDataRelocation {
                                offset: 4,
                                target_machine: machine,
                            },
                            ExportedDataRelocation {
                                offset: 8,
                                target_machine: machine,
                            },
                        ],
                        ..valid_object("A")
                    }],
                    Vec::new(),
                ),
            ),
            (
                "exported_machine colliding with exported_data",
                encode_raw(
                    Vec::new(),
                    Ok(Vec::new()),
                    Vec::new(),
                    vec![valid_object("SHARED")],
                    vec![ExportedMachine {
                        target: "linux_x86_64".into(),
                        declaration_path: "SHARED".into(),
                        machine,
                    }],
                ),
            ),
            (
                "duplicate exported_machines",
                encode_raw(
                    Vec::new(),
                    Ok(Vec::new()),
                    Vec::new(),
                    Vec::new(),
                    vec![
                        ExportedMachine {
                            target: "linux_x86_64".into(),
                            declaration_path: "FN".into(),
                            machine,
                        },
                        ExportedMachine {
                            target: "linux_x86_64".into(),
                            declaration_path: "FN".into(),
                            machine,
                        },
                    ],
                ),
            ),
        ];

        for (label, bytes) in forged_cases {
            assert!(
                record_storage::decode::<PublishedEntryMetadata>(bytes, Default::default())
                    .is_err(),
                "forged PublishedEntryMetadata must be rejected on decode: {label}"
            );
        }
    }
}
