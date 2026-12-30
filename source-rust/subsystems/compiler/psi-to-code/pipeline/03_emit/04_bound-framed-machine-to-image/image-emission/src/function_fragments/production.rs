// Project a stage-14 `PublishedFunctionObject` into an `ObjectArtifact`,
// computing per-function stack envelopes, semantic code attributions,
// structural call/parameter records, image-data selections, port effects, and
// boundary settlements.

use super::{Error, attribution, host, source};
use crate::{
    ObjectArtifact, ObjectCodeAttribution, ObjectFunction, ObjectScalarCallStack,
    ObjectScalarStack, ObjectUnitCallStack, ObjectUnitStack,
};
use machine_code::PlacedFunctionFragment;
use published_object::ObjectFunctionLocation;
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
    // Object assembly emits one location per placed function in text order.
    // Check that pairing before projecting caller spans from the placed row.
    if locations.len() != text.functions.len() {
        return Err(Error::Mismatch(
            "object location count differs from placed functions",
        ));
    }
    let project = |(location, placed): (ObjectFunctionLocation, &PlacedFunctionFragment)| {
        let machine = location.machine;
        if machine != placed.machine {
            return Err(Error::Mismatch(
                "object location order differs from placed functions",
            ));
        }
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
            placed,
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
            assembly_verbatim: abi.assembly_verbatim,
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
    let projected = locations
        .iter()
        .cloned()
        .zip(&text.functions)
        .map(project)
        .collect::<Result<Vec<_>, Error>>();
    let image_data = super::image_data::ObjectImageData::prepare(source);
    let port_effects = super::port_effects::produce(source, &rosters);
    let boundary_settlements = super::structural::settlements(source, &rosters);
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
        functions: functions.into(),
        private_functions: std::sync::Arc::from([]),
        semantic_code_attribution: semantic_code_attribution.into(),
        machine_attribution_ranges,
        text_relocation_spans,
        port_effects: port_effects?.into(),
        boundary_settlements: boundary_settlements?.into(),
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

/// Compact per-function object projection computed during streaming Stage 08
/// while `FunctionFragment` is still live, before dropping all working IR.
pub struct StreamedFunctionProjection {
    pub machine: semantic_vocabulary::MachineId,
    attachment: Option<semantic_vocabulary::StructuralTypeId>,
    provenance: target_vocabulary::TerminalPsiProvenance,
    attribution_rows: Vec<machine_code::SemanticCodeAttribution>,
    internal_unit_calls: Vec<machine_code::InternalUnitCallRecord>,
    parameters: Vec<machine_code::UnitParameterRecord>,
    parameter_homes: Vec<machine_code::UnitParameterHomeRecord>,
    port_effects: Vec<machine_code::PortEffectRecord>,
    boundary_settlements: Vec<machine_code::BoundarySettlementRecord>,
}

/// Project one function's semantic attribution, structural calls/parameters,
/// port effects, and boundary settlements from its live `FunctionFragment`
/// before that fragment is dropped.
pub fn project_streamed_function(
    target: target::NativeTarget,
    fragment: &machine_code::FunctionFragment,
    frame: &machine_code::FunctionTargetFrameLayout,
    publication: &target_vocabulary::NativeFunctionPublication,
    internal_calls: &machine_code::internal_call_plans::PhysicalFunctionInternalCalls,
    boundary_settlements: &machine_code::boundary_settlements::PhysicalBoundarySettlementFunction,
    port_writes: Result<&[machine_code::function_metadata::PhysicalPortWrite], &'static str>,
) -> Result<StreamedFunctionProjection, Error> {
    let mut attribution_rows = attribution::produce_current(fragment, publication)?;
    attribution_rows.extend(super::structural::streamed_settlement_attributions(
        fragment,
        publication,
        boundary_settlements,
    )?);
    if !attribution_rows
        .is_sorted_by_key(|row| (row.operation_ordinal, row.code_offset, row.byte_count))
    {
        attribution_rows
            .sort_unstable_by_key(|row| (row.operation_ordinal, row.code_offset, row.byte_count));
    }
    let call_plan = internal_calls
        .publication
        .as_ref()
        .map_err(|reason| super::internal_calls::error(*reason))?;
    let internal_unit_calls =
        super::internal_calls::place_calls(call_plan, fragment, &attribution_rows)?;
    let port_writes = port_writes.map_err(Error::Mismatch)?;
    let port_effects =
        super::port_effects::produce_streamed_function(port_writes, fragment, publication)?;
    let boundary_settlements = super::structural::streamed_function_settlements(
        target,
        fragment,
        frame,
        publication,
        boundary_settlements,
    )?;
    Ok(StreamedFunctionProjection {
        machine: fragment.machine,
        attachment: fragment.attachment,
        provenance: fragment.provenance.clone(),
        attribution_rows,
        internal_unit_calls,
        parameters: call_plan.parameters.clone(),
        parameter_homes: call_plan.homes.clone(),
        port_effects,
        boundary_settlements,
    })
}

/// Assemble an `ObjectArtifact` from an issued `PublishedFunctionObject` and
/// its pre-projected `StreamedFunctionProjection`s without reading retained
/// `FunctionFragment`s.
pub fn prepare_streamed_object_for_image(
    object: published_object::PublishedFunctionObject,
    projections: Vec<StreamedFunctionProjection>,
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
    if projections.len() != locations.len() || locations.len() != text.functions.len() {
        return Err(Error::Mismatch(
            "streamed projection count differs from placed functions",
        ));
    }

    let linkage = match text.target.architecture {
        target::Architecture::X86_64 => 8,
        target::Architecture::Aarch64
        | target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => 0,
    };

    let (
        functions,
        machine_attribution_ranges,
        semantic_code_attribution,
        port_effects,
        boundary_settlements,
    ) = prepare_streamed_rows(projections, |index, projection| {
        let location = locations[index].clone();
        let placed = &text.functions[index];
        let machine = location.machine;
        if projection.machine != machine || machine != placed.machine {
            return Err(Error::Mismatch(
                "streamed projection order differs from placed functions",
            ));
        }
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

        let frame =
            Some(frame_index.unique(machine, "shared frame has no unique function geometry")?);
        let frame_bytes = u32::try_from(frame.map_or(0, |frame| frame.frame_size_bytes))
            .map_err(|_| Error::Overflow)?;
        let alignment = frame.map_or(16, |frame| u32::from(frame.abi_stack_alignment_bytes));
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
            placed,
            callable_invocations,
            &internal_calls,
        )? {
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
        let mixed = abi.mixed_structural_scalar.is_some();
        let (
            unit_parameters,
            unit_parameter_homes,
            scalar_structural_parameters,
            scalar_structural_parameter_homes,
        ) = if mixed {
            (
                Vec::new(),
                Vec::new(),
                std::mem::take(&mut projection.parameters),
                std::mem::take(&mut projection.parameter_homes),
            )
        } else {
            (
                std::mem::take(&mut projection.parameters),
                std::mem::take(&mut projection.parameter_homes),
                Vec::new(),
                Vec::new(),
            )
        };
        Ok((
            location.text_offset,
            ObjectFunction {
                location,
                assembly_verbatim: abi.assembly_verbatim,
                attachment: projection.attachment,
                scalar_abi: abi.scalar.clone(),
                mixed_structural_scalar_abi: abi.mixed_structural_scalar.clone(),
                parameter_abi: abi.parameter_abi().map(|(call_plan, parameters, _)| {
                    machine_code::ParameterFunctionAbiRecord {
                        call_plan: call_plan.clone(),
                        parameters: parameters.to_vec(),
                    }
                }),
                provenance: std::mem::take(&mut projection.provenance),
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
                internal_unit_calls: std::mem::take(&mut projection.internal_unit_calls),
                unit_parameters,
                unit_parameter_homes,
                scalar_structural_parameters,
                scalar_structural_parameter_homes,
            },
        ))
    })?;
    let image_data = super::image_data::ObjectImageData::prepare(source)?;
    let text_relocation_spans = ObjectArtifact::build_text_relocation_spans(&relocations);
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
        functions: functions.into(),
        private_functions: std::sync::Arc::from([]),
        semantic_code_attribution: semantic_code_attribution.into(),
        machine_attribution_ranges,
        text_relocation_spans,
        port_effects: port_effects.into(),
        boundary_settlements: boundary_settlements.into(),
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

type PreparedRows<Function> = (
    Vec<Function>,
    Vec<std::ops::Range<usize>>,
    Vec<ObjectCodeAttribution>,
    Vec<crate::ObjectPortEffect>,
    Vec<crate::ObjectBoundarySettlement>,
);

fn prepare_streamed_rows<Function: Send>(
    mut projections: Vec<StreamedFunctionProjection>,
    prepare_function: impl Fn(
        usize,
        &mut StreamedFunctionProjection,
    ) -> Result<(usize, Function), Error>
    + Sync,
) -> Result<PreparedRows<Function>, Error> {
    use image::worker_budget::prelude::*;
    let count = projections.len();
    let width = count
        .div_ceil(image::worker_budget::current_workers())
        .max(1);
    let prepare = |start: usize, projections: &mut [StreamedFunctionProjection]| {
        let total_attributions: usize = projections
            .iter()
            .map(|projection| projection.attribution_rows.len())
            .sum();
        let mut functions = Vec::with_capacity(projections.len());
        let mut machine_attribution_ranges = Vec::with_capacity(projections.len());
        let mut semantic_code_attribution = Vec::with_capacity(total_attributions);
        let mut port_effects = Vec::new();
        let mut boundary_settlements = Vec::new();

        for (index, projection) in projections.iter_mut().enumerate() {
            let machine = projection.machine;
            let (offset, function) = prepare_function(start + index, projection)?;
            functions.push(function);
            let attribution_start = semantic_code_attribution.len();
            for attribution in std::mem::take(&mut projection.attribution_rows) {
                semantic_code_attribution.push(ObjectCodeAttribution {
                    machine,
                    text_offset: offset
                        .checked_add(attribution.code_offset)
                        .ok_or(Error::Overflow)?,
                    attribution,
                });
            }
            machine_attribution_ranges.push(attribution_start..semantic_code_attribution.len());

            for effect in std::mem::take(&mut projection.port_effects) {
                let text_offset = offset
                    .checked_add(effect.code_offset)
                    .ok_or(Error::Overflow)?;
                port_effects.push(crate::ObjectPortEffect {
                    machine,
                    text_offset,
                    effect,
                });
            }
            for settlement in std::mem::take(&mut projection.boundary_settlements) {
                let text_offset = offset
                    .checked_add(settlement.code_offset)
                    .ok_or(Error::Overflow)?;
                boundary_settlements.push(crate::ObjectBoundarySettlement {
                    machine,
                    text_offset,
                    settlement,
                });
            }
        }

        Ok::<_, Error>((
            functions,
            machine_attribution_ranges,
            semantic_code_attribution,
            port_effects,
            boundary_settlements,
        ))
    };

    if count <= width {
        return prepare(0, &mut projections);
    }
    // Indexed collection preserves both the first refusal and function order.
    let results: Vec<_> = projections
        .par_chunks_mut(width)
        .enumerate()
        .map(|(index, chunk)| prepare(index * width, chunk))
        .collect();
    let chunks = results.into_iter().collect::<Result<Vec<_>, _>>()?;
    let mut functions = Vec::with_capacity(count);
    let mut ranges = Vec::with_capacity(count);
    let mut rows = Vec::with_capacity(chunks.iter().map(|chunk| chunk.2.len()).sum());
    let mut effects = Vec::new();
    let mut settlements = Vec::new();
    for (local_functions, local_ranges, local_rows, local_effects, local_settlements) in chunks {
        let prefix = rows.len();
        ranges.extend(
            local_ranges
                .into_iter()
                .map(|range| prefix + range.start..prefix + range.end),
        );
        functions.extend(local_functions);
        rows.extend(local_rows);
        effects.extend(local_effects);
        settlements.extend(local_settlements);
    }
    Ok((functions, ranges, rows, effects, settlements))
}

#[test]
fn streamed_rows_preserve_empty_ranges_offsets_and_first_error() {
    use semantic_vocabulary::{MachineId, OperationId};
    let run = |workers, invalid| {
        image::worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let projections = (0..97usize)
                    .map(|index| StreamedFunctionProjection {
                        machine: MachineId::new(index as u64 + 1).unwrap(),
                        attachment: None,
                        provenance: Default::default(),
                        attribution_rows: (0..index % 5)
                            .map(|code_offset| machine_code::SemanticCodeAttribution {
                                site: machine_code::SemanticCodeSite::Operation(
                                    OperationId::new(1).unwrap(),
                                ),
                                operation_ordinal: 0,
                                code_offset,
                                byte_count: 1,
                            })
                            .collect(),
                        internal_unit_calls: vec![],
                        parameters: vec![],
                        parameter_homes: vec![],
                        port_effects: vec![],
                        boundary_settlements: vec![],
                    })
                    .collect();
                prepare_streamed_rows(projections, |index, projection| {
                    if invalid && index == 72 {
                        return Err(Error::Mismatch("later function"));
                    }
                    let offset = if invalid && index == 17 {
                        usize::MAX
                    } else {
                        index * 16
                    };
                    Ok((offset, projection.machine))
                })
            })
    };
    let serial = run(1, false).unwrap();
    assert_eq!(serial, run(16, false).unwrap());
    assert_eq!(serial.1[0], 0..0);
    assert_eq!(serial.2[serial.1[93].start].text_offset, 93 * 16);
    for workers in [1, 16] {
        assert!(matches!(run(workers, true), Err(Error::Overflow)));
    }
}
