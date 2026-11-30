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
mod current_event_tests {
    use super::*;
    use machine_code::{
        FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentControlProvenance,
        FunctionFragmentInstructionSpan,
    };
    use selected_instructions::{
        SelectedBlockId, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance,
    };
    use semantic_vocabulary::{MachineId, OperationId, ServiceId};

    fn instruction(
        id: u32,
        operation: u64,
        service: u64,
        port: u16,
        value: u8,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::PortWrite {
                service: ServiceId::new(service).unwrap(),
                port,
                value,
            },
            constraint: register_model::RegisterConstraintKey::instruction(0),
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance {
                operations: vec![OperationId::new(operation).unwrap()],
                ..Default::default()
            },
        }
    }

    fn span(instruction: &SelectedInstruction, offset: u64) -> FunctionFragmentInstructionSpan {
        let physical = target_x86_64::validated_x86_64_physical_register_model();
        let alternative = MachineAlternativeKey {
            family: MachineAlternativeFamily::PortWrite,
            variant: 0,
        };
        let encoded =
            isa_x86_64::encode_x86_64_selected_form(physical, instruction.kind, alternative, &[])
                .unwrap();
        FunctionFragmentInstructionSpan {
            instruction: instruction.id,
            alternative,
            offset,
            bytes: encoded.bytes().to_vec(),
            branch: None,
            internal_machine_fixup: None,
            normalized_foreign_call_fixup: None,
            image_address_fixup: None,
            provenance: instruction.provenance.clone(),
            control: FunctionFragmentControlProvenance::None,
        }
    }

    #[test]
    fn current_port_events_keep_service_authored_order_and_exact_native_owners() {
        // Model only these current columns; the actual x86 encoder supplies
        // span bytes. This does not execute privileged port instructions.
        let later = instruction(0, 2, 12, 0x2f8, 0x42);
        let earlier = instruction(1, 1, 11, 0x3f8, 0x41);
        let first = span(&later, 0);
        let offset = first.bytes.len() as u64;
        let second = span(&earlier, offset);
        let bytes = [first.bytes.as_slice(), second.bytes.as_slice()].concat();
        let machine = MachineId::new(1).unwrap();
        let fragment = FunctionFragment {
            machine,
            attachment: None,
            provenance: Default::default(),
            byte_count: bytes.len() as u64,
            bytes,
            blocks: vec![FunctionFragmentBlockSpan {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: offset + second.bytes.len() as u64,
                instructions: vec![first, second],
            }],
        };
        let publication = target_vocabulary::NativeFunctionPublication {
            machine,
            operation_count: 2,
            sites: vec![
                (
                    target_vocabulary::publication::PsiProvenance::Operation(
                        OperationId::new(1).unwrap(),
                    ),
                    0,
                ),
                (
                    target_vocabulary::publication::PsiProvenance::Operation(
                        OperationId::new(2).unwrap(),
                    ),
                    1,
                ),
            ],
            byte_literals: Vec::new(),
            call_targets: Vec::new(),
        };
        let instructions = [later, earlier];
        let run = |fragment: &_, publication: &_| {
            let mut rows = Vec::new();
            let origins =
                frame_planning::physical_facts::port_writes_for_function(machine, &instructions)
                    .map_err(Error::Mismatch)?;
            append_function_effects(&origins, fragment, publication, 32, &mut rows)?;
            Ok::<_, Error>(rows)
        };
        let rows = run(&fragment, &publication).unwrap();
        assert_eq!(
            rows.iter()
                .map(|row| (
                    row.effect.psi_operation.get(),
                    row.effect.service.get(),
                    row.effect.port,
                    row.effect.value,
                    row.effect.operation_ordinal
                ))
                .collect::<Vec<_>>(),
            [(1, 11, 0x3f8, 0x41, 0), (2, 12, 0x2f8, 0x42, 1)]
        );
        assert_eq!(rows[0].text_offset, 32 + offset as usize);
        assert_eq!(rows[1].text_offset, 32);
        let mut missing = fragment.clone();
        missing.blocks[0].instructions.pop();
        assert!(run(&missing, &publication).is_err());
        let mut repeated = fragment.clone();
        let duplicate = repeated.blocks[0].instructions[0].clone();
        repeated.blocks[0].instructions.push(duplicate);
        assert!(run(&repeated, &publication).is_err());
        let mut foreign = fragment.clone();
        foreign.blocks[0].instructions[0].provenance.operations[0] = OperationId::new(3).unwrap();
        assert!(run(&foreign, &publication).is_err());
        let mut orphan = fragment.clone();
        let mut extra = orphan.blocks[0].instructions[0].clone();
        extra.instruction = SelectedInstructionId(9);
        orphan.blocks[0].instructions.push(extra);
        assert!(run(&orphan, &publication).is_err());
        let mut unbound = publication;
        unbound.sites.clear();
        assert!(run(&fragment, &unbound).is_err());
    }
}
