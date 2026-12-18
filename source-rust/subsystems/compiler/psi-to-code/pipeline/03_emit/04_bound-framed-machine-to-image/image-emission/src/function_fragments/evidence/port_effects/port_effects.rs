// Pair carried `PhysicalPortWrite` origins with emitted `PortWrite`
// instruction spans in each placed function, producing `ObjectPortEffect` rows
// with section-relative text offsets and authored `operation_ordinal` order.
//
// `PortOriginIndex` avoids allocating an indirection table when `origins` is
// already sorted by `MachineId`; otherwise it sorts `(MachineId, origin_index)`
// pairs once so each function slices its own origins via binary search.
//
// Inside `append_function_effects_with_spans`, we enforce a strict 1-to-1
// bijection between carried `PhysicalPortWrite` origins and emitted `PortWrite`
// instruction spans: every origin must match a unique span with identical
// operation provenance, and the count check at the end refuses any unowned
// emitted `PortWrite` span. We then sort each function's effects by
// `operation_ordinal` so authored order survives native block layout changes.
//
// Provenance: end-to-end span tests with real x86-64 encodings live in
// `current_event_tests.rs`; `port_origin_index_tests` at the bottom of this
// file covers both `DirectSorted` and `SortedIndex` slicing.

use super::{Error, attribution, host, source, structural::placed_text_offset};
use crate::ObjectPortEffect;
use crate::object_input::ObjectEmissionInput;
use machine_code::{PortEffectRecord, SemanticCodeSite};
use selected_instructions::{MachineAlternativeFamily, MachineAlternativeKey};

enum PortOriginIndex<'a, T> {
    DirectSorted(&'a [T]), // Zero-allocation path when input rows are already sorted by `MachineId`.
    SortedIndex {
        rows: &'a [T],
        order: Vec<(semantic_vocabulary::MachineId, usize)>, // Sorted `(machine, original_index)` indirection table.
    },
}

impl<'a, T> PortOriginIndex<'a, T> {
    fn new(rows: &'a [T], key: fn(&T) -> semantic_vocabulary::MachineId) -> Self {
        if rows.is_sorted_by_key(key) {
            Self::DirectSorted(rows)
        } else {
            let mut order: Vec<(semantic_vocabulary::MachineId, usize)> = rows
                .iter()
                .enumerate()
                .map(|(origin_index, row)| (key(row), origin_index))
                .collect();
            order.sort_unstable();
            Self::SortedIndex { rows, order }
        }
    }

    fn machine_slice(
        &self,
        machine: semantic_vocabulary::MachineId,
        key: fn(&T) -> semantic_vocabulary::MachineId,
    ) -> PortOriginSlice<'_, 'a, T> {
        match self {
            Self::DirectSorted(rows) => {
                let first = rows.partition_point(|row| key(row) < machine);
                let count = rows[first..].partition_point(|row| key(row) == machine);
                PortOriginSlice::Direct(&rows[first..first + count])
            }
            Self::SortedIndex { rows, order } => {
                let first = order.partition_point(|&(row_machine, _)| row_machine < machine);
                let count =
                    order[first..].partition_point(|&(row_machine, _)| row_machine == machine);
                PortOriginSlice::Indexed {
                    rows,
                    order: &order[first..first + count],
                }
            }
        }
    }
}

enum PortOriginSlice<'idx, 'a, T> {
    Direct(&'a [T]),
    Indexed {
        rows: &'a [T],
        order: &'idx [(semantic_vocabulary::MachineId, usize)],
    },
}

fn port_write_machine(
    row: &machine_code::function_metadata::PhysicalPortWrite,
) -> semantic_vocabulary::MachineId {
    row.machine
}

pub(super) fn produce(container: &ObjectEmissionInput) -> Result<Vec<ObjectPortEffect>, Error> {
    let origins = container
        .emission_facts()
        .physical
        .port_writes
        .as_ref()
        .map_err(|reason| Error::Mismatch(reason))?;
    let mut effects = Vec::with_capacity(origins.len());
    let mut spans = Vec::new();
    // Even when `origins` is empty we must still verify that no function
    // emitted an unowned `PortWrite` span.
    if origins.is_empty() {
        for placed in &container.text_section().functions {
            let fragment = source::fragments(container)
                .function(placed.machine)
                .ok_or(Error::Mismatch(
                    "port event lost its current function fragment",
                ))?;
            let publication = source::publication_function(container, placed.machine)?;
            if fragment.machine != publication.machine {
                return Err(Error::Mismatch("port event has another function owner"));
            }
            if fragment
                .instructions()
                .any(|span| span.alternative.family == MachineAlternativeFamily::PortWrite)
            {
                append_function_effects_with_spans(
                    std::iter::empty(),
                    fragment,
                    publication,
                    placed.section_offset,
                    &mut spans,
                    &mut effects,
                )?;
            }
        }
        return Ok(effects);
    }
    let origin_index = PortOriginIndex::new(origins.as_slice(), port_write_machine);
    for placed in &container.text_section().functions {
        let fragment = source::fragments(container)
            .function(placed.machine)
            .ok_or(Error::Mismatch(
                "port event lost its current function fragment",
            ))?;
        let publication = source::publication_function(container, placed.machine)?;
        match origin_index.machine_slice(placed.machine, port_write_machine) {
            PortOriginSlice::Direct(slice) => append_function_effects_with_spans(
                slice.iter(),
                fragment,
                publication,
                placed.section_offset,
                &mut spans,
                &mut effects,
            )?,
            PortOriginSlice::Indexed { rows, order } => append_function_effects_with_spans(
                order.iter().map(|&(_, origin_index)| &rows[origin_index]),
                fragment,
                publication,
                placed.section_offset,
                &mut spans,
                &mut effects,
            )?,
        }
    }
    Ok(effects)
}

#[cfg(test)]
fn append_function_effects<'input>(
    instructions: impl IntoIterator<Item = &'input machine_code::function_metadata::PhysicalPortWrite>,
    fragment: &machine_code::FunctionFragment,
    publication: &target_vocabulary::NativeFunctionPublication,
    section_offset: u64,
    effects: &mut Vec<ObjectPortEffect>,
) -> Result<(), Error> {
    let mut spans = Vec::new();
    append_function_effects_with_spans(
        instructions,
        fragment,
        publication,
        section_offset,
        &mut spans,
        effects,
    )
}

fn append_function_effects_with_spans<'input, 'frag>(
    instructions: impl IntoIterator<Item = &'input machine_code::function_metadata::PhysicalPortWrite>,
    fragment: &'frag machine_code::FunctionFragment,
    publication: &target_vocabulary::NativeFunctionPublication,
    section_offset: u64,
    spans: &mut Vec<&'frag machine_code::FunctionFragmentInstructionSpan>,
    effects: &mut Vec<ObjectPortEffect>,
) -> Result<(), Error> {
    if fragment.machine != publication.machine {
        return Err(Error::Mismatch("port event has another function owner"));
    }
    spans.clear();
    spans.extend(
        fragment
            .instructions()
            .filter(|span| span.alternative.family == MachineAlternativeFamily::PortWrite),
    );
    if !spans.is_sorted_by_key(|span| span.instruction) {
        spans.sort_unstable_by_key(|span| span.instruction);
    }
    if spans
        .windows(2)
        .any(|rows| rows[0].instruction == rows[1].instruction)
    {
        return Err(Error::Mismatch("port event has two selected spans"));
    }
    let start = effects.len();
    for instruction in instructions {
        if instruction.machine != publication.machine {
            return Err(Error::Mismatch("port event has another function owner"));
        }
        let psi_operation = instruction.operation;
        let index = spans
            .binary_search_by_key(&instruction.instruction, |span| span.instruction)
            .map_err(|_| Error::Mismatch("port event has no exact selected span"))?;
        let span = spans[index];
        if span.alternative
            != (MachineAlternativeKey {
                family: MachineAlternativeFamily::PortWrite,
                variant: 0,
            })
            || span.provenance.operations.as_slice() != [psi_operation]
        {
            return Err(Error::Mismatch(
                "port event differs from its current instruction",
            ));
        }
        let code_offset = host(span.offset)?;
        effects.push(ObjectPortEffect {
            machine: publication.machine,
            text_offset: placed_text_offset(section_offset, code_offset)?,
            effect: PortEffectRecord {
                psi_operation,
                service: instruction.service,
                port: instruction.port,
                value: instruction.value,
                operation_ordinal: attribution::ordinal(
                    publication,
                    SemanticCodeSite::Operation(psi_operation),
                )?,
                code_offset,
                byte_count: span.bytes.len(),
            },
        });
    }
    // Every emitted `PortWrite` span must be accounted for by a carried origin;
    // since each origin matched a distinct span above, unequal counts mean an
    // unowned span slipped into the fragment.
    if effects.len() - start != spans.len() {
        return Err(Error::Mismatch("port event has an unowned selected span"));
    }
    // Preserve authored order even when native block placement changes.
    if !effects[start..].is_sorted_by_key(|row| row.effect.operation_ordinal) {
        effects[start..].sort_unstable_by_key(|row| row.effect.operation_ordinal);
    }
    if effects[start..]
        .windows(2)
        .any(|rows| rows[0].effect.operation_ordinal == rows[1].effect.operation_ordinal)
    {
        return Err(Error::Mismatch("port event repeats its source occurrence"));
    }
    Ok(())
}

#[cfg(test)]
mod current_event_tests;

#[cfg(test)]
mod port_origin_index_tests {
    use super::*;
    use semantic_vocabulary::MachineId;

    fn m(id: u64) -> MachineId {
        MachineId::new(id).expect("nonzero machine id")
    }

    fn row_machine(row: &(MachineId, u32)) -> MachineId {
        row.0
    }

    fn collect_values(slice: PortOriginSlice<'_, '_, (MachineId, u32)>) -> Vec<u32> {
        match slice {
            PortOriginSlice::Direct(rows) => rows.iter().map(|row| row.1).collect(),
            PortOriginSlice::Indexed { rows, order } => {
                order.iter().map(|&(_, idx)| rows[idx].1).collect()
            }
        }
    }

    #[test]
    fn direct_sorted_and_indexed_modes_preserve_machine_slices_and_order() {
        let sorted = vec![(m(2), 20), (m(5), 50), (m(5), 51), (m(5), 52), (m(9), 90)];
        let direct = PortOriginIndex::new(&sorted, row_machine);
        assert!(matches!(direct, PortOriginIndex::DirectSorted(_)));
        assert_eq!(
            collect_values(direct.machine_slice(m(1), row_machine)),
            Vec::<u32>::new()
        );
        assert_eq!(
            collect_values(direct.machine_slice(m(2), row_machine)),
            vec![20]
        );
        assert_eq!(
            collect_values(direct.machine_slice(m(5), row_machine)),
            vec![50, 51, 52]
        );
        assert_eq!(
            collect_values(direct.machine_slice(m(9), row_machine)),
            vec![90]
        );
        assert_eq!(
            collect_values(direct.machine_slice(m(12), row_machine)),
            Vec::<u32>::new()
        );

        let unsorted = vec![(m(5), 50), (m(9), 90), (m(5), 51), (m(2), 20), (m(5), 52)];
        let indexed = PortOriginIndex::new(&unsorted, row_machine);
        assert!(matches!(indexed, PortOriginIndex::SortedIndex { .. }));
        assert_eq!(
            collect_values(indexed.machine_slice(m(1), row_machine)),
            Vec::<u32>::new()
        );
        assert_eq!(
            collect_values(indexed.machine_slice(m(2), row_machine)),
            vec![20]
        );
        assert_eq!(
            collect_values(indexed.machine_slice(m(5), row_machine)),
            vec![50, 51, 52]
        );
        assert_eq!(
            collect_values(indexed.machine_slice(m(9), row_machine)),
            vec![90]
        );
    }
}
