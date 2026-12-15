use super::{Error, attribution, host, source, structural::placed_text_offset};
use crate::ObjectPortEffect;
use crate::object_input::ObjectEmissionInput;
use machine_code::{PortEffectRecord, SemanticCodeSite};
use selected_instructions::{MachineAlternativeFamily, MachineAlternativeKey};

pub(super) fn produce(container: &ObjectEmissionInput) -> Result<Vec<ObjectPortEffect>, Error> {
    let origins = container
        .emission_facts()
        .physical
        .port_writes
        .as_ref()
        .map_err(|reason| Error::Mismatch(reason))?;
    let mut effects = Vec::with_capacity(origins.len());
    let mut spans = Vec::new();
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
    let mut origin_order: Vec<(semantic_vocabulary::MachineId, usize)> = origins
        .iter()
        .enumerate()
        .map(|(origin_index, row)| (row.machine, origin_index))
        .collect();
    if !origin_order.is_sorted() {
        origin_order.sort_unstable();
    }
    for placed in &container.text_section().functions {
        let fragment = source::fragments(container)
            .function(placed.machine)
            .ok_or(Error::Mismatch(
                "port event lost its current function fragment",
            ))?;
        let first = origin_order.partition_point(|&(machine, _)| machine < placed.machine);
        let count =
            origin_order[first..].partition_point(|&(machine, _)| machine == placed.machine);
        append_function_effects_with_spans(
            origin_order[first..first + count]
                .iter()
                .map(|&(_, origin_index)| &origins[origin_index]),
            fragment,
            source::publication_function(container, placed.machine)?,
            placed.section_offset,
            &mut spans,
            &mut effects,
        )?;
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
