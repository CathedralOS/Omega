// Project a stage-14 `PublishedFunctionObject` into an `ObjectArtifact`,
// computing per-function stack envelopes, semantic code attributions,
// structural call/parameter records, image-data selections, port effects, and
// boundary settlements.

use super::{Error, attribution, host, source};
use crate::{
    ObjectArtifact, ObjectCodeAttribution, ObjectFunction, ObjectScalarCallStack,
    ObjectScalarStack, ObjectUnitCallStack, ObjectUnitStack,
};
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ProjectedObject(());

/// Carry the issued sections and relocations into image composition. The
/// function and stack evidence describes the object-relative coordinates.
/// Explicit audits retain their original stage inputs alongside this view.
pub fn prepare_object_for_image(
    object: published_object::PublishedFunctionObject,
) -> Result<ObjectArtifact, Error> {
    let (publication, shared_sections, replay) = object.into_shared_parts();
    let published_object::FunctionObjectSections {
        object,
        relocations,
        text_bytes,
        data_bytes,
        functions: locations,
        foreign_calls,
        retained_entry_storage,
        byte_literal_pool,
        code_descriptor_pool,
        native_code_layout_pool,
    } = shared_sections.as_ref().clone();
    let emission_input = Arc::new(crate::object_input::ObjectEmissionInput::from_issued(
        publication,
        shared_sections,
    ));
    let source = emission_input.as_ref();
    let callable_invocations = source::callable_invocations(source)?;
    let profile = super::source::profile(source);
    let text = source.text_section();
    let temporary_stack_bytes = if locations.is_empty() {
        std::borrow::Cow::Borrowed(&[][..])
    } else {
        source::temporary_stack_bytes_by_function(source)?
    };
    let facts_index = source::function_facts_index(source);
    let frame_index = source::frame_index(source);
    let internal_calls = source::InternalCallIndex::build(source);
    let rosters = source::FunctionRosters::build(source);
    // Each function reads only the shared rosters, so workers project them
    // independently. Collection keeps placed order and the first error in it.
    let project = |location: published_object::ObjectFunctionLocation| {
        let machine = location.machine;
        let fragment = rosters
            .fragment(machine)
            .ok_or(Error::Mismatch("missing placed fragment"))?;
        let attachment = fragment.attachment;
        let provenance = &fragment.provenance;
        let original_machine = source
            .emission_facts()
            .physical
            .contracts
            .original_machine(machine);
        let abstracted = facts_index.unique(
            original_machine,
            "shared function has no unique current source",
        )?;
        let abi = source::function_abi(source, machine)?;
        let offset = location.text_offset;
        let frame =
            Some(frame_index.unique(machine, "shared frame has no unique function geometry")?);
        let frame_bytes = u32::try_from(frame.map_or(0, |frame| frame.frame_size_bytes))
            .map_err(|_| Error::Overflow)?;
        let alignment = frame.map_or(16, |frame| u32::from(frame.abi_stack_alignment_bytes));
        // :ReturnAddressLinkageBytes
        // On x86-64, a non-tail `call` pushes an 8-byte return address onto the
        // stack before entering the callee, adding 8 transient bytes to caller
        // live stack demand. Link-register and Wasm targets do not push a
        // return address at the call instruction itself.
        let linkage = match text.target.architecture {
            target::Architecture::X86_64 => 8,
            target::Architecture::Aarch64
            | target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => 0,
        };
        let unit = matches!(
            abstracted.result,
            operation_operands::values::AbstractFunctionResult::Unit
        );
        let mut unit_call_stacks = Vec::new();
        let mut scalar_call_stacks = Vec::new();
        let stack_index = source::temporary_stack_index(&temporary_stack_bytes, machine)?;
        let function_temporary_stack = temporary_stack_bytes[stack_index].byte_count;
        let mut local_peak = frame_bytes
            .checked_add(function_temporary_stack)
            .ok_or(Error::Overflow)?;
        for call in source::stack_calls_indexed(
            source,
            &rosters,
            machine,
            callable_invocations,
            &internal_calls,
        )? {
            // A sibling tail call tears down the caller's frame and branches
            // without pushing a return address, so zero caller bytes stay live.
            let (active_frame_bytes, transient_bytes, caller_live_bytes) = if call.tail_call {
                (0, 0, 0)
            } else {
                (
                    frame_bytes,
                    linkage,
                    frame_bytes.checked_add(linkage).ok_or(Error::Overflow)?,
                )
            };
            local_peak = local_peak.max(caller_live_bytes);
            let owner = call.owner;
            let text_offset = host(call.section_offset)?;
            if unit {
                unit_call_stacks.push(ObjectUnitCallStack {
                    owner,
                    target: call.callee,
                    text_offset,
                    active_frame_bytes,
                    transient_bytes,
                    caller_live_bytes,
                });
            } else {
                scalar_call_stacks.push(ObjectScalarCallStack {
                    owner,
                    target: call.callee,
                    text_offset,
                    caller_live_bytes,
                });
            }
        }
        let mut function = ObjectFunction {
            location,
            attachment,
            scalar_abi: abi.scalar.clone(),
            mixed_structural_scalar_abi: abi.mixed_structural_scalar.clone(),
            parameter_abi: abi.parameter_abi().map(|(call_plan, parameters, _)| {
                machine_code::ParameterFunctionAbiRecord {
                    call_plan: call_plan.clone(),
                    parameters: parameters.to_vec(),
                }
            }),
            provenance: provenance.clone(),
            unit_stack: unit.then_some(ObjectUnitStack {
                frame_bytes,
                local_peak_bytes: local_peak,
                stack_alignment: alignment,
            }),
            scalar_stack: (!unit).then_some(ObjectScalarStack {
                local_peak_bytes: local_peak,
                stack_alignment: alignment,
            }),
            unit_call_stacks,
            scalar_call_stacks,
            internal_unit_calls: Vec::new(),
            unit_parameters: Vec::new(),
            unit_parameter_homes: Vec::new(),
            scalar_structural_parameters: Vec::new(),
            scalar_structural_parameter_homes: Vec::new(),
        };
        let mut rows =
            attribution::produce_current(fragment, source::publication_function(source, machine)?)?;
        rows.extend(super::structural::settlement_attributions(
            source, &rosters, machine,
        )?);
        if !rows.is_sorted_by_key(|row| (row.operation_ordinal, row.code_offset, row.byte_count)) {
            rows.sort_unstable_by_key(|row| {
                (row.operation_ordinal, row.code_offset, row.byte_count)
            });
        }
        super::structural::populate(&rosters, &mut function, &rows)?;
        let mut attributions = Vec::with_capacity(rows.len());
        for attribution in rows {
            attributions.push(ObjectCodeAttribution {
                machine,
                text_offset: offset
                    .checked_add(attribution.code_offset)
                    .ok_or(Error::Overflow)?,
                attribution,
            });
        }
        Ok((function, attributions))
    };
    let (projected, (image_data, (port_effects, boundary_settlements))) = worker_budget::join(
        || {
            use worker_budget::prelude::*;
            locations
                .into_par_iter()
                .map(project)
                .collect::<Result<Vec<_>, Error>>()
        },
        || {
            worker_budget::join(
                || super::image_data::ObjectImageData::prepare(source),
                || {
                    worker_budget::join(
                        || super::port_effects::produce(source, &rosters),
                        || super::structural::settlements(source, &rosters),
                    )
                },
            )
        },
    );
    let projected = projected?;
    let mut functions = Vec::with_capacity(projected.len());
    let mut machine_attribution_ranges = Vec::with_capacity(projected.len());
    let mut semantic_code_attribution = Vec::with_capacity(
        projected
            .iter()
            .map(|(_, attributions)| attributions.len())
            .sum(),
    );
    for (function, attributions) in projected {
        functions.push(function);
        let attribution_start = semantic_code_attribution.len();
        semantic_code_attribution.extend(attributions);
        machine_attribution_ranges.push(attribution_start..semantic_code_attribution.len());
    }
    let text_relocation_spans = ObjectArtifact::build_text_relocation_spans(&relocations);
    let image_data = image_data?;
    let bindings = source.publication().bindings();
    let imports = Arc::clone(&bindings.imports);
    let windows_internet = bindings.windows_internet.clone();
    let mut artifact = ObjectArtifact {
        emission_input: Arc::clone(&emission_input),
        image_data,
        foreign_call_plans: source
            .emission_facts()
            .physical
            .foreign_calls
            .clone()
            .map_err(|error| Error::ForeignCalls(error.into()))?,
        imports,
        windows_internet,
        projected: ProjectedObject(()),
        hosted_entry: None,
        cohort_dispatch: None,
        physical_entry: None,
        retained_entry_storage,
        fragment_replay: None,
        composition_source: None,
        psi: text.psi,
        target: text.target,
        profile,
        entry: text.semantic_entry,
        cohort_primary_entry: None,
        object,
        relocations,
        text_bytes,
        data_bytes,
        functions,
        private_functions: Vec::new(),
        semantic_code_attribution,
        machine_attribution_ranges,
        text_relocation_spans,
        port_effects: port_effects?,
        boundary_settlements: boundary_settlements?,
        foreign_calls,
        byte_literal_pool,
        code_descriptor_pool,
        native_code_layout_pool,
    };
    if let Some(replay) = replay {
        artifact
            .attach_issued_replay(replay)
            .map_err(Error::PhysicalEntry)?;
    }
    Ok(artifact)
}
