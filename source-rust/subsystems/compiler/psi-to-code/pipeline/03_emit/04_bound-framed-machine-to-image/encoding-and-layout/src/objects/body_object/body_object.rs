// We assemble the object-relative sections, symbols, unwind plans, and
// relocations (`FunctionObjectSections`) for one placed function body
// (`assemble`). We declare function symbols in `.text` (naming the semantic
// entry via `entry_symbol_name` and private machines
// `omega_terminal_machine_<ordinal>`), derive per-function unwind plans from
// stage-11 protocol steps and stage-13 frame applications (`function_unwinds`),
// resolve fixed-activation calls, declare private addresses, place byte-literal,
// code-descriptor, and native-code-layout pools, declare image-residence
// storage, emit import/CPU-probe/pool/address relocations, and check object
// bindings (including the Windows internet companion).

// All offsets in `FunctionObjectSections` are object-relative; image
// composition rebases them as a unit. Frameless functions whose prologue steps
// are all `Unchanged` emit no unwind row because they move neither the stack
// pointer nor any preserved register.

// Per-section helpers live in sibling submodules (`byte_literals`,
// `code_descriptors`, `fixed_activations`, `image_addresses`, `image_residence`,
// `imports`, `native_code_layouts`, `private_addresses`); unit tests for unwind
// indexing, `ObjectFunctionLookup`, and the Windows companion check live below.
use crate::{
    ObjectPlan, ObjectPublication, SectionKind, SectionPlan, SymbolKind, SymbolPlan, SymbolSection,
    entry_symbol_name,
};
pub use published_object::sections::{
    BodyObjectError as Error, FunctionObjectSections, ObjectFunctionLocation,
};
use semantic_vocabulary::MachineId;
pub mod byte_literals;
pub mod code_descriptors;
pub mod fixed_activations;
mod image_addresses;
pub mod image_residence;
pub mod imports;
pub mod native_code_layouts;
pub mod private_addresses;

const LINEAR_FUNCTION_LOOKUP_LIMIT: usize = 8;

enum ObjectFunctionFallback {
    DirectSorted,
    SmallLinear,
    SortedIndex(Vec<(MachineId, usize)>),
}

pub(super) struct ObjectFunctionLookup<'a, F> {
    functions: &'a [F], // Placed function locations; probed directly at `machine - 1` first.
    fallback: Option<ObjectFunctionFallback>, // Lazily built only when a query misses the 1-based dense probe.
}

impl<'a, F: AsRef<ObjectFunctionLocation>> ObjectFunctionLookup<'a, F> {
    pub(super) fn new(functions: &'a [F]) -> Self {
        Self {
            functions,
            fallback: None,
        }
    }

    pub(super) fn find(&mut self, machine: MachineId) -> Option<&'a ObjectFunctionLocation> {
        let probe = machine.get().saturating_sub(1) as usize;
        if let Some(row) = self.functions.get(probe).map(AsRef::as_ref)
            && row.machine == machine
        {
            return Some(row);
        }
        let fallback = self.fallback.get_or_insert_with(|| {
            if self.functions.is_sorted_by_key(|row| row.as_ref().machine) {
                ObjectFunctionFallback::DirectSorted
            } else if self.functions.len() <= LINEAR_FUNCTION_LOOKUP_LIMIT {
                ObjectFunctionFallback::SmallLinear
            } else {
                let mut index: Vec<(MachineId, usize)> = self
                    .functions
                    .iter()
                    .enumerate()
                    .map(|(row_index, row)| (row.as_ref().machine, row_index))
                    .collect();
                index.sort_unstable_by_key(|&(id, row_index)| (id, row_index));
                ObjectFunctionFallback::SortedIndex(index)
            }
        });
        match fallback {
            ObjectFunctionFallback::DirectSorted => {
                let start = self
                    .functions
                    .partition_point(|row| row.as_ref().machine < machine);
                self.functions
                    .get(start)
                    .map(AsRef::as_ref)
                    .filter(|row| row.machine == machine)
            }
            ObjectFunctionFallback::SmallLinear => self
                .functions
                .iter()
                .map(AsRef::as_ref)
                .find(|row| row.machine == machine),
            ObjectFunctionFallback::SortedIndex(index) => {
                let start = index.partition_point(|&(candidate, _)| candidate < machine);
                let &(found_machine, row_index) = index.get(start)?;
                (found_machine == machine).then(|| self.functions[row_index].as_ref())
            }
        }
    }
}

fn host(value: u64) -> Result<usize, Error> {
    usize::try_from(value).map_err(|_| Error::Overflow)
}

pub(crate) fn refuse_symbol_collision(
    object: &crate::ObjectPlan,
    name: &str,
    reason: &'static str,
) -> Result<(), Error> {
    if object
        .layout
        .symbols
        .iter()
        .any(|(_, symbol)| symbol.name.as_ref() == name)
    {
        return Err(Error::Mismatch(reason));
    }
    Ok(())
}

pub(crate) fn assemble(source: &ObjectPublication) -> Result<FunctionObjectSections, Error> {
    let text = source.text();
    let mut object = ObjectPlan::with_capacity(text.target, 1, text.functions.len());
    let mut functions = Vec::with_capacity(text.functions.len());
    use std::fmt::Write;
    let mut name = String::with_capacity(48);
    // Machine IDs include roots from other deployments. Only the local
    // placement order belongs in this object's private symbol names.
    for (position, placed) in text.functions.iter().enumerate() {
        let offset = host(placed.section_offset)?;
        let length = host(placed.byte_count)?;
        let symbol = object.layout.symbols.insert(SymbolPlan {
            name: if placed.machine == text.semantic_entry {
                entry_symbol_name(text.target).into()
            } else {
                name.clear();
                write!(name, "omega_terminal_machine_{}", position + 1).expect("writing to String");
                name.as_str().into()
            },
            section: SymbolSection::Section(SectionKind::Text),
            offset,
            size: length,
            kind: SymbolKind::Function,
        });
        if placed.machine == text.semantic_entry {
            object.layout.entry_symbol = symbol;
        }
        functions.push(ObjectFunctionLocation {
            machine: placed.machine,
            symbol,
            text_offset: offset,
            byte_count: length,
        });
    }
    object.layout.function_unwinds = function_unwinds(source, &functions)?;
    let profile = source.emission_facts().physical.contracts.profile();
    let catalogs = source
        .emission_facts()
        .physical
        .contracts
        .publication()
        .code_catalogs();
    let foreign_calls = crate::derive_normalized_foreign_call_custody(
        source
            .emission_facts()
            .physical
            .foreign_calls
            .as_ref()
            .map_err(|error| Error::ForeignCalls(error.clone().into()))?,
        source.text(),
    )
    .map_err(Error::ForeignCalls)?;
    let mut text_bytes = fixed_activations::resolved_text(source, &foreign_calls)?;
    let private_identities =
        private_addresses::identities(&foreign_calls, &text.unresolved_image_addresses, text.psi)?;
    private_addresses::declare(&private_identities, &mut object)?;
    let byte_literal_pool = byte_literals::place(source, &mut object, &mut text_bytes)?;
    let (code_descriptor_pool, mut data_bytes) = code_descriptors::place(
        catalogs,
        &source.text().unresolved_image_addresses,
        &mut object,
    )?;
    let native_code_layout_pool = native_code_layouts::place(
        source
            .native_code_layouts()
            .map_err(Error::NativeCodeLayout)?
            .as_ref(),
        &source.text().unresolved_image_addresses,
        &mut object,
        &mut data_bytes,
    )?;
    let retained_entry_storage = image_residence::declare(
        &source.text().unresolved_image_addresses,
        &mut object,
        profile,
    )?;
    object.layout.sections.insert(SectionPlan {
        kind: SectionKind::Text,
        size: text_bytes.len(),
        alignment: host(text.section_alignment)?,
    });
    let calls = imports::placed_calls(source, &functions, &foreign_calls)?;
    let (mut object, mut relocations) =
        object
            .with_import_relocations(&calls)
            .map_err(|error| match error {
                crate::ImportRelocationError::Mismatch(reason) => Error::Mismatch(reason),
                crate::ImportRelocationError::Overflow => Error::Overflow,
            })?;
    imports::cpu_probes(source, &functions, &mut object, &mut relocations)?;
    if let Some(pool) = &byte_literal_pool {
        relocations.extend(byte_literals::records(pool, &functions)?);
    }
    if let Some(pool) = &code_descriptor_pool {
        relocations.extend(code_descriptors::records(pool, &functions)?);
    }
    if let Some(pool) = &native_code_layout_pool {
        relocations.extend(native_code_layouts::records(pool, &functions)?);
    }
    relocations.extend(image_residence::records(
        &source.text().unresolved_image_addresses,
        retained_entry_storage,
        &functions,
    )?);
    relocations.extend(private_addresses::records(
        &text.unresolved_image_addresses,
        &object,
        &functions,
        text.psi,
    )?);
    let bindings = source.bindings();
    object.check_bindings(bindings).map_err(Error::Mismatch)?;
    check_windows_internet_companion(
        object
            .layout
            .normalized_imports
            .iter()
            .map(|symbol| symbol.locator.as_ref()),
        bindings.windows_internet.is_some(),
    )?;
    Ok(FunctionObjectSections {
        object: std::sync::Arc::new(object),
        relocations: std::sync::Arc::new(relocations),
        // Published sections own an Arc<Vec<u8>> independently of the placement.
        text_bytes: std::sync::Arc::new(text_bytes.into_owned()),
        data_bytes: std::sync::Arc::new(data_bytes),
        functions: functions.into(),
        foreign_calls: foreign_calls.into(),
        retained_entry_storage,
        byte_literal_pool: byte_literal_pool.map(std::sync::Arc::new),
        code_descriptor_pool: code_descriptor_pool.map(std::sync::Arc::new),
        native_code_layout_pool: native_code_layout_pool.map(std::sync::Arc::new),
    })
}

fn check_windows_internet_companion<'a>(
    imports: impl IntoIterator<Item = target::NormalizedImportLocatorRef<'a>>,
    supplied: bool,
) -> Result<(), Error> {
    if runtime_abi::needs_windows_internet_companion(imports) == supplied {
        Ok(())
    } else {
        Err(Error::Mismatch(
            "Windows helper code differs from the object's import symbols",
        ))
    }
}

#[cfg(test)]
#[path = "../../../../../../../tests/fixtures/windows-internet-provider/import_rosters.rs"]
mod windows_import_rosters;

#[test]
fn checks_windows_companion_against_the_objects_imports() {
    windows_import_rosters::check(|label, imports, expected| {
        assert!(
            check_windows_internet_companion(imports.iter().copied(), expected).is_ok(),
            "{label}"
        );
        assert!(
            check_windows_internet_companion(imports.iter().copied(), !expected).is_err(),
            "{label}"
        );
    });
}

/// Carry each framed function's prologue and epilogue steps, as encoded in
/// stage 11 and positioned by frame application in stage 13, onto its symbol.
/// A frameless function gets no row: it moves neither the stack pointer nor a
/// preserved register, so an unwinder needs nothing to undo.
fn function_unwinds(
    source: &ObjectPublication,
    functions: &[ObjectFunctionLocation],
) -> Result<Vec<crate::FunctionUnwindPlan>, Error> {
    let code = source.body().code();
    derive_function_unwinds(
        &code.protocol.functions,
        &code.protocol.steps,
        &code.frame_application.functions,
        functions,
    )
}

enum ProtocolRowLookup {
    StrictlySorted,
    SmallLinear,
    SortedIndex(Vec<(MachineId, usize)>),
}

impl ProtocolRowLookup {
    fn build(
        protocol_functions: &[machine_code::FunctionTargetFrameProtocolEncoding],
        query_count: usize,
    ) -> Self {
        if protocol_functions
            .windows(2)
            .all(|pair| pair[0].machine < pair[1].machine)
        {
            return Self::StrictlySorted;
        }
        if query_count <= 1 || protocol_functions.len() <= 8 {
            return Self::SmallLinear;
        }
        let mut sorted_rows: Vec<(MachineId, usize)> = protocol_functions
            .iter()
            .enumerate()
            .map(|(row_index, row)| (row.machine, row_index))
            .collect();
        sorted_rows.sort_unstable_by_key(|&(machine, row_index)| (machine, row_index));
        Self::SortedIndex(sorted_rows)
    }

    fn find_unique<'a>(
        &self,
        protocol_functions: &'a [machine_code::FunctionTargetFrameProtocolEncoding],
        machine: MachineId,
    ) -> Option<&'a machine_code::FunctionTargetFrameProtocolEncoding> {
        match self {
            Self::StrictlySorted => {
                let probe_index = machine.get().saturating_sub(1) as usize;
                if let Some(row) = protocol_functions.get(probe_index)
                    && row.machine == machine
                {
                    return Some(row);
                }
                protocol_functions
                    .binary_search_by_key(&machine, |row| row.machine)
                    .ok()
                    .map(|row_index| &protocol_functions[row_index])
            }
            Self::SmallLinear => {
                let mut rows = protocol_functions
                    .iter()
                    .filter(|row| row.machine == machine);
                match (rows.next(), rows.next()) {
                    (Some(row), None) => Some(row),
                    _ => None,
                }
            }
            Self::SortedIndex(sorted_rows) => {
                let start_index =
                    sorted_rows.partition_point(|&(candidate, _)| candidate < machine);
                let &(found_machine, row_index) = sorted_rows.get(start_index)?;
                if found_machine != machine {
                    return None;
                }
                if sorted_rows
                    .get(start_index + 1)
                    .is_some_and(|&(next_machine, _)| next_machine == machine)
                {
                    return None;
                }
                Some(&protocol_functions[row_index])
            }
        }
    }
}

enum ApplicationRowLookup {
    StrictlySorted,
    SmallLinear,
    SortedIndex(Vec<(MachineId, usize)>),
}

impl ApplicationRowLookup {
    fn build(
        application_functions: &[machine_code::FunctionAppliedFrameProtocol],
        query_count: usize,
    ) -> Self {
        if application_functions
            .windows(2)
            .all(|pair| pair[0].machine < pair[1].machine)
        {
            return Self::StrictlySorted;
        }
        if query_count <= 1 || application_functions.len() <= 8 {
            return Self::SmallLinear;
        }
        let mut sorted_rows: Vec<(MachineId, usize)> = application_functions
            .iter()
            .enumerate()
            .map(|(row_index, row)| (row.machine, row_index))
            .collect();
        sorted_rows.sort_unstable_by_key(|&(machine, row_index)| (machine, row_index));
        Self::SortedIndex(sorted_rows)
    }

    fn find_first<'a>(
        &self,
        application_functions: &'a [machine_code::FunctionAppliedFrameProtocol],
        machine: MachineId,
    ) -> Option<&'a machine_code::FunctionAppliedFrameProtocol> {
        match self {
            Self::StrictlySorted => {
                let probe_index = machine.get().saturating_sub(1) as usize;
                if let Some(row) = application_functions.get(probe_index)
                    && row.machine == machine
                {
                    return Some(row);
                }
                application_functions
                    .binary_search_by_key(&machine, |row| row.machine)
                    .ok()
                    .map(|row_index| &application_functions[row_index])
            }
            Self::SmallLinear => application_functions
                .iter()
                .find(|applied| applied.machine == machine),
            Self::SortedIndex(sorted_rows) => {
                let start_index =
                    sorted_rows.partition_point(|&(candidate, _)| candidate < machine);
                let &(found_machine, row_index) = sorted_rows.get(start_index)?;
                (found_machine == machine).then_some(&application_functions[row_index])
            }
        }
    }
}

fn derive_function_unwinds(
    protocol_functions: &[machine_code::FunctionTargetFrameProtocolEncoding],
    protocol_steps: &[calling_conventions::frame_unwind::FrameProtocolStep],
    application_functions: &[machine_code::FunctionAppliedFrameProtocol],
    functions: &[ObjectFunctionLocation],
) -> Result<Vec<crate::FunctionUnwindPlan>, Error> {
    let protocol_lookup = ProtocolRowLookup::build(protocol_functions, functions.len());
    let mut application_lookup: Option<ApplicationRowLookup> = None;
    let mut unwinds = Vec::new();
    for function in functions {
        let Some(row) = protocol_lookup.find_unique(protocol_functions, function.machine) else {
            return Err(Error::Mismatch(
                "placed function has no single frame protocol row",
            ));
        };
        let prologue = row
            .prologue_steps
            .steps(protocol_steps)
            .ok_or(Error::Mismatch("frame protocol step span is out of range"))?;
        let epilogue = row
            .epilogue_steps
            .steps(protocol_steps)
            .ok_or(Error::Mismatch("frame protocol step span is out of range"))?;
        if prologue.iter().all(|step| {
            step.effect == calling_conventions::frame_unwind::FrameProtocolEffect::Unchanged
        }) {
            continue;
        }
        let mut frame = calling_conventions::frame_unwind::FunctionFrameUnwind {
            prologue: prologue.to_vec(),
            epilogue: epilogue.to_vec(),
            epilogue_offsets: Vec::new(),
        };
        let applied = application_lookup
            .get_or_insert_with(|| {
                ApplicationRowLookup::build(application_functions, functions.len())
            })
            .find_first(application_functions, function.machine)
            .ok_or(Error::Mismatch("framed function has no frame application"))?;
        let byte_count = u64::try_from(function.byte_count).map_err(|_| Error::Overflow)?;
        if applied.prologue_function_offset != 0
            || applied.prologue_byte_count != u64::from(frame.prologue_byte_count())
            || applied.prologue_byte_count > byte_count
        {
            return Err(Error::Mismatch(
                "frame application moved the prologue away from the function start",
            ));
        }
        frame.epilogue_offsets.reserve(applied.epilogues.len());
        for epilogue in &applied.epilogues {
            let end = epilogue
                .function_offset
                .checked_add(epilogue.byte_count)
                .ok_or(Error::Overflow)?;
            if epilogue.byte_count != u64::from(frame.epilogue_byte_count()) || end > byte_count {
                return Err(Error::Mismatch(
                    "frame application placed an epilogue outside its function",
                ));
            }
            frame
                .epilogue_offsets
                .push(u32::try_from(epilogue.function_offset).map_err(|_| Error::Overflow)?);
        }
        if !frame.epilogue_offsets.is_sorted() {
            frame.epilogue_offsets.sort_unstable();
        }
        unwinds.push(crate::FunctionUnwindPlan {
            symbol: function.symbol,
            frame,
        });
    }
    Ok(unwinds)
}

#[cfg(test)]
mod function_unwind_tests {
    use super::*;
    use calling_conventions::frame_unwind::{FrameProtocolEffect, FrameProtocolStep};
    use machine_code::{
        FrameProtocolByteSpan, FrameProtocolStepSpan, FunctionAppliedFrameEpilogue,
        FunctionAppliedFrameProtocol, FunctionTargetFrameProtocolEncoding,
    };
    use selected_instructions::{SelectedBlockId, SelectedInstructionId};
    use semantic_vocabulary::EdgeId;

    fn make_protocol_row(machine_number: u64, framed: bool) -> FunctionTargetFrameProtocolEncoding {
        let span = if framed {
            FrameProtocolStepSpan {
                offset: 0,
                length: 1,
            }
        } else {
            FrameProtocolStepSpan {
                offset: 0,
                length: 0,
            }
        };
        FunctionTargetFrameProtocolEncoding {
            machine: MachineId::new(machine_number).unwrap(),
            prologue: FrameProtocolByteSpan {
                offset: 0,
                length: if framed { 4 } else { 0 },
            },
            epilogue: FrameProtocolByteSpan {
                offset: 0,
                length: if framed { 4 } else { 0 },
            },
            prologue_steps: span,
            epilogue_steps: span,
        }
    }

    fn make_application_row(
        machine_number: u64,
        epilogue_offset: u64,
    ) -> FunctionAppliedFrameProtocol {
        FunctionAppliedFrameProtocol {
            machine: MachineId::new(machine_number).unwrap(),
            prologue_function_offset: 0,
            prologue_byte_count: 4,
            epilogues: vec![FunctionAppliedFrameEpilogue {
                block: SelectedBlockId(0),
                return_instruction: SelectedInstructionId(0),
                psi_return_edge: EdgeId::new(1).unwrap(),
                function_offset: epilogue_offset,
                byte_count: 4,
            }],
        }
    }

    fn make_function_locations(machine_numbers: &[u64]) -> Vec<ObjectFunctionLocation> {
        let mut object =
            ObjectPlan::with_capacity(target::NativeTarget::linux_x64(), 1, machine_numbers.len());
        machine_numbers
            .iter()
            .enumerate()
            .map(|(slot_index, &machine_number)| {
                let symbol = object.layout.symbols.insert(SymbolPlan {
                    name: format!("omega_terminal_machine_{machine_number}").into(),
                    section: SymbolSection::Section(SectionKind::Text),
                    offset: slot_index * 64,
                    size: 32,
                    kind: SymbolKind::Function,
                });
                ObjectFunctionLocation {
                    machine: MachineId::new(machine_number).unwrap(),
                    symbol,
                    text_offset: slot_index * 64,
                    byte_count: 32,
                }
            })
            .collect()
    }

    #[test]
    fn indexed_function_unwinds_handle_sorted_unsorted_duplicates_and_first_match() {
        let steps = vec![FrameProtocolStep {
            end_offset: 4,
            effect: FrameProtocolEffect::AdjustStack { bytes: 16 },
        }];
        let machine_numbers: Vec<u64> = (1..=12).collect();
        let functions = make_function_locations(&machine_numbers);

        // 1. Strictly sorted dense fast path.
        let sorted_protocol: Vec<_> = (1..=12)
            .map(|number| make_protocol_row(number, number % 2 == 1))
            .collect();
        let sorted_application: Vec<_> = (1..=12)
            .filter(|number| number % 2 == 1)
            .map(|number| make_application_row(number, 16))
            .collect();
        let sorted_unwinds =
            derive_function_unwinds(&sorted_protocol, &steps, &sorted_application, &functions)
                .unwrap();
        assert_eq!(sorted_unwinds.len(), 6);
        assert!(
            sorted_unwinds
                .iter()
                .all(|plan| plan.frame.epilogue_offsets == [16])
        );

        // 2. Unsorted (>8 rows) fallback with duplicate application row keeps first-match semantics.
        let mut unsorted_protocol = sorted_protocol.clone();
        unsorted_protocol.reverse();
        let mut unsorted_application: Vec<_> = (1..=12)
            .rev()
            .map(|number| make_application_row(number, 20))
            .collect();
        // Append a second row for machine 3 with a distinct epilogue offset; first match (20) must win.
        unsorted_application.push(make_application_row(3, 24));
        let unsorted_unwinds = derive_function_unwinds(
            &unsorted_protocol,
            &steps,
            &unsorted_application,
            &functions,
        )
        .unwrap();
        assert_eq!(unsorted_unwinds.len(), 6);
        assert!(
            unsorted_unwinds
                .iter()
                .all(|plan| plan.frame.epilogue_offsets == [20])
        );

        // 3. Duplicate protocol row for a queried function rejects.
        let mut dup_protocol = unsorted_protocol;
        dup_protocol.push(make_protocol_row(5, true));
        assert!(
            derive_function_unwinds(&dup_protocol, &steps, &unsorted_application, &functions)
                .is_err()
        );

        // 4. Frameless function with Unchanged steps skips unwind row while still validating epilogue span.
        let unchanged_steps = vec![FrameProtocolStep {
            end_offset: 4,
            effect: FrameProtocolEffect::Unchanged,
        }];
        let unchanged_functions = make_function_locations(&[1]);
        let unchanged_protocol = vec![make_protocol_row(1, true)];
        let unchanged_unwinds = derive_function_unwinds(
            &unchanged_protocol,
            &unchanged_steps,
            &[],
            &unchanged_functions,
        )
        .unwrap();
        assert!(unchanged_unwinds.is_empty());

        let mut bad_epilogue_protocol = unchanged_protocol;
        bad_epilogue_protocol[0].epilogue_steps = FrameProtocolStepSpan {
            offset: 4,
            length: 1,
        };
        assert!(
            derive_function_unwinds(
                &bad_epilogue_protocol,
                &unchanged_steps,
                &[],
                &unchanged_functions,
            )
            .is_err()
        );
    }

    #[test]
    fn object_function_lookup_covers_dense_sorted_small_and_indexed_paths() {
        // 1. Dense 1..=N hits the O(1) probe without materializing any fallback.
        let dense = make_function_locations(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);
        let mut dense_lookup = ObjectFunctionLookup::new(&dense);
        for machine in 1..=10 {
            let found = dense_lookup.find(MachineId::new(machine).unwrap()).unwrap();
            assert_eq!(found.machine.get(), machine);
            assert_eq!(found.text_offset, (machine as usize - 1) * 64);
        }
        assert!(dense_lookup.fallback.is_none());

        // 2. Sparse sorted (> 8 rows) selects zero-alloc DirectSorted.
        let sparse_ids: Vec<u64> = (1..=12).map(|machine_index| machine_index * 10).collect();
        let sparse = make_function_locations(&sparse_ids);
        let mut sparse_lookup = ObjectFunctionLookup::new(&sparse);
        for (idx, &id) in sparse_ids.iter().enumerate() {
            let found = sparse_lookup.find(MachineId::new(id).unwrap()).unwrap();
            assert_eq!(found.machine.get(), id);
            assert_eq!(found.text_offset, idx * 64);
        }
        assert!(matches!(
            sparse_lookup.fallback,
            Some(ObjectFunctionFallback::DirectSorted)
        ));
        assert!(sparse_lookup.find(MachineId::new(15).unwrap()).is_none());
        assert!(sparse_lookup.find(MachineId::new(999).unwrap()).is_none());

        // 3. Small unsorted (<= 8 rows) selects SmallLinear and preserves first-match order.
        let mut small = make_function_locations(&[30, 10, 20, 10]);
        small[3].text_offset = 777;
        let mut small_lookup = ObjectFunctionLookup::new(&small);
        let first_machine_10 = small_lookup.find(MachineId::new(10).unwrap()).unwrap();
        assert_eq!(first_machine_10.text_offset, 64);
        assert!(matches!(
            small_lookup.fallback,
            Some(ObjectFunctionFallback::SmallLinear)
        ));
        assert!(small_lookup.find(MachineId::new(25).unwrap()).is_none());

        // 4. Large unsorted (> 8 rows) selects SortedIndex and preserves first-match order.
        let mut large_ids: Vec<u64> = (1..=12)
            .map(|machine_index| machine_index * 13)
            .rev()
            .collect();
        large_ids.push(39);
        let mut large = make_function_locations(&large_ids);
        large[12].text_offset = 999;
        let mut large_lookup = ObjectFunctionLookup::new(&large);
        for (idx, &id) in large_ids[..12].iter().enumerate() {
            let found = large_lookup.find(MachineId::new(id).unwrap()).unwrap();
            assert_eq!(found.machine.get(), id);
            assert_eq!(found.text_offset, idx * 64);
        }
        assert!(matches!(
            large_lookup.fallback,
            Some(ObjectFunctionFallback::SortedIndex(_))
        ));
        assert!(large_lookup.find(MachineId::new(14).unwrap()).is_none());
    }
}
