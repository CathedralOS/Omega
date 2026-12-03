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
    let mut effects = Vec::new();
    for placed in &container.text_section().functions {
        let fragment = source::fragments(container)
            .function(placed.machine)
            .ok_or(Error::Mismatch(
                "port event lost its current function fragment",
            ))?;
        append_function_effects(
            origins.iter().filter(|row| row.machine == placed.machine),
            fragment,
            source::publication_function(container, placed.machine)?,
            placed.section_offset,
            &mut effects,
        )?;
    }
    Ok(effects)
}

fn append_function_effects<'input>(
    instructions: impl IntoIterator<Item = &'input machine_code::function_metadata::PhysicalPortWrite>,
    fragment: &machine_code::FunctionFragment,
    publication: &target_vocabulary::NativeFunctionPublication,
    section_offset: u64,
    effects: &mut Vec<ObjectPortEffect>,
) -> Result<(), Error> {
    if fragment.machine != publication.machine {
        return Err(Error::Mismatch("port event has another function owner"));
    }
    let mut spans: Vec<_> = fragment
        .instructions()
        .filter(|span| span.alternative.family == MachineAlternativeFamily::PortWrite)
        .collect();
    spans.sort_unstable_by_key(|span| span.instruction);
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
    effects[start..].sort_unstable_by_key(|row| row.effect.operation_ordinal);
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
