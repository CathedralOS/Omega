// Derives physical evidence for normalized foreign calls by rejoining semantic boundary custody, ABI placements, callback materializations, floating-control envelopes, and import relocations.

use crate::BoundaryTraitSettlementRole;
use crate::NativeByteSpan;
use crate::NativePhysicalChild;
use crate::NativePhysicalOccurrence;
use crate::NativeProviderExecution;
use crate::NativeSelectedProviderPlan;
use crate::NormalizedForeignCallbackRelocation;
use crate::NormalizedForeignCallbackRelocations;
use crate::OptimizedBoundaryOccurrence;
use crate::PhysicalChildParent;
use crate::PhysicalRelocationDisposition;
use crate::native_artifact::provider_execution::{
    NativeForeignLookupIndex, rejoin_native_foreign_execution_indexed,
};
use crate::physical::derivation::evidence::{PhysicalChildPlacement, ranges_overlap, span};
use crate::physical::derivation::fragment_custody::fragment_normalized_foreign_rejoin;
use crate::physical::derivation::settlement_identity::admitted_provider_boundary_trait_settlement_identity;
use crate::physical::fragment_publication::FragmentPublicationBinding;
use crate::physical::native_byte_span;
use crate::physical::normalized_foreign_call_import_field;
use crate::physical::normalized_foreign_call_relocation;
use crate::physical::normalized_foreign_callback_relocation;
use crate::physical::sole_terminal_operation;
use calling_conventions::NativePlace;
use calling_conventions::validate_boundary_entry_plan;
use image_emission::{ObjectCodeAttribution, ObjectForeignCall, ObjectFunction};
use machine_code::CallbackAddressDestination;
use native_object::RelocationKind;
use native_object::SectionKind;
use native_object::invocation_relocation_origin;
use target::Architecture;
use target::NativeTarget;
use target_vocabulary::TargetBoundaryResult;
use terminal_psi::BoundaryMachineResult;
use terminal_psi::OperationKind;
use terminal_psi::OperationResult;

pub(super) fn derive_normalized_foreign_child(
    result_geometry: &calling_conventions::terminal_layout::StructuralLayoutResolver<'_>,
    occurrence: &OptimizedBoundaryOccurrence,
    placement: PhysicalChildPlacement,
    requirement_identity: &str,
    selected_plan: Option<&NativeSelectedProviderPlan>,
    native_index: &NativeForeignLookupIndex<'_>,
    provider_executions: &[NativeProviderExecution],
    target: NativeTarget,
    module: &terminal_psi::TerminalModule,
    object: &image_emission::ObjectArtifact,
    object_foreign_calls: &[(
        (
            semantic_vocabulary::MachineId,
            semantic_vocabulary::InvocationSite,
        ),
        &ObjectForeignCall,
    )],
    linked_object: &image_emission::ObjectArtifact,
    image: &[u8],
    final_image_symbol_digest: [u8; 32],
    foreign: &image_emission::ObjectForeignCall,
    publication: Option<&FragmentPublicationBinding>,
) -> Result<Option<NativePhysicalChild>, &'static str> {
    let invocation_site = occurrence.invocation_site();
    let source_operation = invocation_site.operation();
    let (boundary, arguments, structural_arguments, source_result, completion) =
        match invocation_site {
            semantic_vocabulary::InvocationSite::InvokeNoNormal(_) => {
                return Err("ordinary no-normal invocation cannot acquire foreign-call authority");
            }
            semantic_vocabulary::InvocationSite::Cleanup { .. } => {
                return Err("owned module cleanup cannot acquire foreign-call authority");
            }
            semantic_vocabulary::InvocationSite::Operation(operation_id) => {
                let Some(operation) =
                    sole_terminal_operation(module, occurrence.machine(), operation_id)
                else {
                    return Err(
                        "normalized foreign occurrence does not rejoin one Terminal operation",
                    );
                };
                let OperationKind::BoundaryCall {
                    boundary,
                    arguments,
                    structural_arguments,
                    completion_receipts,
                    ..
                } = &operation.kind
                else {
                    return Err("normalized foreign occurrence is not a Terminal boundary call");
                };
                if !completion_receipts.is_empty() {
                    return Ok(None);
                }
                (
                    boundary,
                    arguments,
                    structural_arguments,
                    Some(&operation.result),
                    semantic_vocabulary::BoundaryCompletion::NormalReturn,
                )
            }
            semantic_vocabulary::InvocationSite::ExternalCompletion(edge_id) => {
                let mut completions = module
                    .machine(occurrence.machine())
                    .into_iter()
                    .flat_map(|machine| &machine.blocks)
                    .filter_map(|block| {
                        if let terminal_psi::Terminator::ExternalCompletion {
                            edge,
                            boundary,
                            arguments,
                            structural_arguments,
                            kind,
                            ..
                        } = &block.terminator
                            && *edge == edge_id
                        {
                            Some((boundary, arguments, structural_arguments, kind))
                        } else {
                            None
                        }
                    });
                let (Some((boundary, arguments, structural_arguments, kind)), None) =
                    (completions.next(), completions.next())
                else {
                    return Err(
                        "normalized foreign occurrence does not rejoin one Terminal completion",
                    );
                };
                if foreign.scalar_result.is_some()
                    || !foreign.callback_addresses.is_empty()
                    || foreign.x86_floating_control.is_some()
                    || foreign.aarch64_floating_control.is_some()
                    || foreign.binding.boundary_entry_plan.call.result.is_some()
                {
                    return Err("normalized foreign completion retained returning-call custody");
                }
                (
                    boundary,
                    arguments,
                    structural_arguments,
                    None,
                    semantic_vocabulary::BoundaryCompletion::External(*kind),
                )
            }
        };
    let declaration =
        terminal_psi::find_boundary_machine(&module.interfaces.boundary_machines, *boundary)
            .ok_or("normalized foreign D41 occurrence names an absent boundary")?;
    if declaration.completion != completion {
        return Err("normalized foreign invocation changed its completion contract");
    }
    if *boundary != occurrence.boundary()
        || module.identities.text(declaration.identity) != Some(requirement_identity)
    {
        return Ok(None);
    }

    if foreign.operation_ordinal != occurrence.operation_ordinal()
        || !declaration.has_valid_parameter_order()
        || arguments.len() != declaration.scalar_parameters.len()
        || foreign.scalar_arguments.len() != arguments.len()
    {
        return Err("normalized foreign D41 child changed its scalar call occurrence");
    }
    let Some(parameter_shapes) = declaration
        .scalar_parameters
        .iter()
        .copied()
        .map(calling_conventions::ValueShape::for_scalar)
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    for ((argument, scalar_type), physical) in arguments
        .iter()
        .zip(&declaration.scalar_parameters)
        .zip(&foreign.scalar_arguments)
    {
        if physical.source.source_value() != *argument
            || physical.source.scalar_type() != *scalar_type
        {
            return Err("normalized foreign D41 child changed a scalar argument source");
        }
    }
    let pointer_shape = calling_conventions::ValueShape::integer(
        u32::try_from(target.pointer_size)
            .map_err(|_| "normalized foreign D41 pointer size does not fit its ABI")?,
        u16::try_from(target.pointer_alignment)
            .map_err(|_| "normalized foreign D41 pointer alignment does not fit its ABI")?,
    );
    let fragment_rejoin = publication
        .map(|publication| {
            fragment_normalized_foreign_rejoin(
                publication,
                occurrence,
                foreign,
                structural_arguments,
            )
        })
        .transpose()?;
    let structural_parameter_shapes = if foreign.binding.fixed_activation().is_some() {
        let selected = fragment_rejoin.ok_or("fixed activation needs its selected instruction")?;
        let operands = foreign.binding.operand_placements();
        let physical = &selected.record.call.structural_arguments;
        if structural_arguments.len() != declaration.structural_parameters.len()
            || physical.len() != structural_arguments.len()
        {
            return Err("fixed activation has a different structural argument roster");
        }
        let mut shapes = Vec::with_capacity(physical.len());
        for (((source, parameter), placed), position) in structural_arguments
            .iter()
            .zip(&declaration.structural_parameters)
            .zip(physical)
            .zip(declaration.parameter_positions(terminal_psi::BoundaryParameterKind::Structural))
        {
            if source.place != placed.place
                || source.path != placed.path
                || source.access != placed.access
                || placed.access != parameter.access
                || placed.structural_type != parameter.structural_type
                || operands.get(position) != Some(&placed.destination)
            {
                return Err("fixed activation changed a checked argument or its ABI assignment");
            }
            shapes.push(placed.destination.shape);
        }
        Some(shapes)
    } else if !structural_arguments.is_empty() || !declaration.structural_parameters.is_empty() {
        let caller = module
            .machine(occurrence.machine())
            .ok_or("normalized foreign D41 child names an absent caller machine")?;
        let Some(shapes) = normalized_foreign_structural_parameter_shapes(
            structural_arguments,
            &declaration.structural_parameters,
            &caller.structural_parameters,
            &declaration.parameter_order,
            foreign
                .callback_addresses
                .iter()
                .any(|callback| matches!(callback.target.destination, NativePlace::Parameter(_))),
            &foreign.binding.operand_placements(),
            pointer_shape,
        )?
        else {
            return Ok(None);
        };
        Some(shapes)
    } else {
        None
    };
    let result_shape = match (source_result, &declaration.result, &foreign.scalar_result) {
        (Some(OperationResult::Unit), BoundaryMachineResult::Unit, None) => None,
        (None, declared, None) => {
            // The terminal event keeps its logical Never result, while the
            // exact proved-empty type has no physical result to receive.
            if !terminal_semantics::inhabitation::external_result_is_erased(
                completion,
                declared.structural(),
                &module.types.structural_types,
            )
            .map_err(|_| "normalized foreign completion result is not proved uninhabited")?
            {
                return Err("normalized foreign completion still has a normal result");
            }
            None
        }
        (
            Some(OperationResult::Scalar(value)),
            BoundaryMachineResult::Scalar(declared),
            Some(physical),
        ) if value.value_type() == *declared
            && physical.home.source_value == value.id
            && physical.home.scalar_type == declared.scalar_type =>
        {
            let Some(shape) = calling_conventions::ValueShape::for_scalar(declared.scalar_type)
            else {
                return Ok(None);
            };
            Some(shape)
        }
        (Some(OperationResult::Scalar(value)), BoundaryMachineResult::Scalar(declared), None) => {
            let Some(home) =
                fragment_rejoin.and_then(|rejoin| rejoin.record.call.result.scalar_home())
            else {
                return Err("normalized foreign D41 child changed its scalar result custody");
            };
            if value.value_type() != *declared
                || Some(home.defining_operation) != source_operation
                || home.source_value != value.id
                || home.scalar_type != declared.scalar_type
            {
                return Err("normalized foreign D41 child changed its scalar result custody");
            }
            let Some(shape) = calling_conventions::ValueShape::for_scalar(declared.scalar_type)
            else {
                return Ok(None);
            };
            if home.shape != shape {
                return Err("normalized foreign D41 child changed its scalar result custody");
            }
            Some(shape)
        }
        (
            Some(OperationResult::Structural(result)),
            BoundaryMachineResult::Structural(declared),
            None,
        ) => {
            let Some(rejoin) = fragment_rejoin else {
                return Ok(None);
            };
            let Some(home) = rejoin.record.call.result.structural_home() else {
                return Err("normalized foreign D41 child changed its structural result custody");
            };
            let placement = foreign
                .binding
                .boundary_entry_plan
                .call
                .result
                .as_ref()
                .ok_or("normalized foreign D41 child lost its structural result placement")?;
            let retained_types = publication
                .and_then(|binding| binding.call_origins().function(occurrence.machine()))
                .and_then(|function| function.structural_types.as_ref())
                .ok_or("normalized foreign D41 child lost its structural declarations")?;
            let geometry =
                calling_conventions::terminal_layout::NativeGeometry::with_storage_inputs(
                    retained_types,
                    retained_types.storage_inputs(),
                )
                .map_err(|_| "foreign result declarations have invalid identities")?;
            let shape = home
                .layout
                .checked_shape(result.structural_type, &geometry)
                .ok_or("normalized foreign D41 child changed its structural result layout")?;
            let declared_codec =
                TargetBoundaryResult::declared_reference_codec(result.structural_type, |id| {
                    result_geometry.declaration(id).ok()
                });
            let layout_matches =
                if let Some(codec) = rejoin.record.call.result.scalar_reference_codec() {
                    let descriptor = runtime_abi::ScalarReferenceLayout::NATIVE;
                    declared_codec == Some(codec)
                        && shape
                            == calling_conventions::ValueShape::integer(
                                descriptor.byte_size,
                                descriptor.alignment,
                            )
                        && placement.shape
                            == calling_conventions::ValueShape::integer(
                                descriptor.address_byte_size,
                                descriptor.alignment,
                            )
                        && placement.is_complete_scalar_result()
                } else {
                    declared_codec.is_none()
                        && placement.shape.byte_size == shape.byte_size
                        && placement.shape.alignment == shape.alignment
                };
            if home.operation_result()
                != source_operation.map(|operation| (operation, result.as_ref()))
                || result.structural_type != declared.structural_type
                || result.multiplicity != declared.multiplicity
                || result.qualifications != declared.qualifications
                || result.projected_qualifications != declared.projected_qualifications
                || !retained_types
                    .iter()
                    .any(|item| item.id == result.structural_type)
                || retained_types
                    .iter()
                    .any(|item| result_geometry.declaration(item.id).ok() != Some(item))
                || !layout_matches
            {
                return Err("normalized foreign D41 child changed its structural result custody");
            }
            Some(placement.shape)
        }
        _ => return Err("normalized foreign D41 child changed its result custody"),
    };
    if let Some(rejoin) = fragment_rejoin
        && matches!(rejoin.record.call.result, TargetBoundaryResult::Unit) != result_shape.is_none()
    {
        return Err("normalized foreign D41 child changed its scalar result custody");
    }
    let callbacks: &[machine_code::CallbackAddressMaterialization] = match (
        foreign.callback_addresses.as_slice(),
        foreign
            .binding
            .boundary_entry_plan
            .call
            .callback_materializations
            .as_slice(),
    ) {
        (callbacks, materials) if callbacks.len() == materials.len() => callbacks,
        ([], materials) if fragment_rejoin.is_some() && !materials.is_empty() => {
            return Ok(None);
        }
        _ => return Err("normalized foreign D41 child changed its callback-plan custody"),
    };
    let mut callback_ordinals = Vec::with_capacity(callbacks.len());
    let mut callbacks_strictly_increasing = true;
    for callback in callbacks {
        if !matches!(callback.target.destination, NativePlace::Parameter(_)) {
            continue;
        }
        let ordinal = usize::try_from(callback.target.application.native_ordinal)
            .map_err(|_| "normalized foreign D41 callback ordinal does not fit this target")?;
        if ordinal >= foreign.binding.boundary_entry_plan.call.parameters.len() {
            return Err("normalized foreign D41 callback ordinal is outside its native signature");
        }
        if let Some(&previous) = callback_ordinals.last() {
            if previous == ordinal {
                return Err(
                    "normalized foreign D41 callback ordinal is outside its native signature",
                );
            }
            if previous > ordinal {
                callbacks_strictly_increasing = false;
                if callback_ordinals.contains(&ordinal) {
                    return Err(
                        "normalized foreign D41 callback ordinal is outside its native signature",
                    );
                }
            }
        }
        callback_ordinals.push(ordinal);
    }
    if !callbacks_strictly_increasing {
        callback_ordinals.sort_unstable();
    }
    // Native-only callbacks occupy ABI slots, not semantic formals. Walk the
    // complete operand roster once so consecutive callbacks and callbacks after
    // the last semantic argument retain the same correspondence as lowering.
    let operand_placements = foreign.binding.operand_placements();
    let operand_count = operand_placements.len();
    let private_positions = if callback_ordinals.is_empty() {
        Vec::new()
    } else {
        callback_ordinals
            .iter()
            .map(|&ordinal| foreign.binding.operand_for_native_ordinal(ordinal))
            .collect::<Vec<_>>()
    };
    let semantic_positions = operand_placements
        .semantic_positions(&private_positions)
        .ok_or("normalized foreign D41 callback has no distinct native position")?;
    if semantic_positions.len() != declaration.parameter_order.len() {
        return Err("normalized foreign D41 child changed its complete native signature");
    }
    for (physical, semantic_position) in foreign
        .scalar_arguments
        .iter()
        .zip(declaration.parameter_positions(terminal_psi::BoundaryParameterKind::Scalar))
    {
        let native_position = semantic_positions[semantic_position];
        if usize::try_from(physical.parameter_index).ok() != Some(native_position)
            || operand_placements.get(native_position) != Some(&physical.placement)
        {
            return Err("normalized foreign D41 child changed a scalar argument position");
        }
    }
    let mut native_parameter_shapes = vec![None; operand_count];
    let mut scalar_shapes = parameter_shapes.into_iter();
    let mut structural_shapes = structural_parameter_shapes.into_iter().flatten();
    for (position, kind) in semantic_positions
        .into_iter()
        .zip(&declaration.parameter_order)
    {
        let shape = match kind {
            terminal_psi::BoundaryParameterKind::Scalar => scalar_shapes.next(),
            terminal_psi::BoundaryParameterKind::Structural => structural_shapes.next(),
        }
        .ok_or("normalized foreign D41 child changed its parameter order")?;
        native_parameter_shapes[position] = Some(shape);
    }
    for callback in callbacks {
        if !matches!(callback.target.destination, NativePlace::Parameter(_)) {
            continue;
        }
        let ordinal = usize::try_from(callback.target.application.native_ordinal)
            .map_err(|_| "normalized foreign D41 callback ordinal does not fit this target")?;
        let position = foreign.binding.operand_for_native_ordinal(ordinal);
        let slot = native_parameter_shapes
            .get_mut(position)
            .ok_or("normalized foreign D41 callback ordinal is outside its native signature")?;
        if slot.replace(callback.target.application.shape).is_some() {
            return Err("normalized foreign D41 child repeats a native parameter");
        }
    }
    let signature = calling_conventions::CallSignature {
        parameters: foreign
            .binding
            .passed_operands(native_parameter_shapes)
            .collect::<Option<Vec<_>>>()
            .ok_or("normalized foreign D41 child lost a native parameter")?,
        result: result_shape,
    };

    let mut ordinal_cursor = callback_ordinals.iter().copied();
    for callback in callbacks {
        let placement_matches = callback.target.application.placement.shape
            == callback.target.application.shape
            && match &callback.destination {
                CallbackAddressDestination::Register(register) => {
                    callback.target.application.placement.locations.as_slice()
                        == [calling_conventions::ValueLocation::Register {
                            register: *register,
                            value_byte_offset: 0,
                            byte_size: callback.target.application.shape.byte_size,
                        }]
                }
                CallbackAddressDestination::OutgoingStack { byte_offset } => {
                    callback.target.application.placement.locations.as_slice()
                        == [calling_conventions::ValueLocation::Stack {
                            stack_byte_offset: *byte_offset,
                            value_byte_offset: 0,
                            byte_size: callback.target.application.shape.byte_size,
                            alignment: callback.target.application.shape.alignment,
                        }]
                }
                CallbackAddressDestination::RecordField {
                    root_register,
                    placements,
                } => {
                    if callback.target.field_placements.as_ref() != Some(placements) {
                        return Err(
                            "normalized foreign D41 child changed its callback target custody",
                        );
                    }
                    callback.target.application.placement.locations.as_slice()
                        == [calling_conventions::ValueLocation::Register {
                            register: *root_register,
                            value_byte_offset: 0,
                            byte_size: callback.target.application.shape.byte_size,
                        }]
                }
            };
        let callback_ordinal = usize::try_from(callback.target.application.native_ordinal)
            .map_err(|_| "normalized foreign D41 callback ordinal does not fit this target")?;
        if matches!(callback.target.destination, NativePlace::Parameter(_))
            && ordinal_cursor.next() != Some(callback_ordinal)
        {
            return Err("normalized foreign D41 child changed its callback target custody");
        }
        if Some(callback.target.terminal_operation) != source_operation
            || callback.target.registrar_boundary_entry_plan != foreign.binding.boundary_entry_plan
            || callback
                .target
                .callback_function
                .callback_thunk_placement_index()
                != Some(callback.target.placement_index)
            || callback.target.registrar_application_commitment == [0; 32]
            || callback.target.application.shape != pointer_shape
            || !placement_matches
            || foreign
                .binding
                .boundary_entry_plan
                .call
                .parameters
                .get(callback_ordinal)
                != Some(&callback.target.application.placement)
            || foreign
                .binding
                .boundary_entry_plan
                .call
                .callback_materializations
                .iter()
                .filter(|row| row.destination == callback.target.destination)
                .take(2)
                .count()
                != 1
        {
            return Err("normalized foreign D41 child changed its callback target custody");
        }
    }
    if ordinal_cursor.next().is_some() {
        return Err("normalized foreign D41 child changed its callback target custody");
    }
    let validated_plan = if let Some(callback) = callbacks.first() {
        calling_conventions::validate_boundary_entry_plan_with_callback_materializations(
            foreign.binding.boundary_entry_plan.clone(),
            &signature,
            &callback.target.registrar_context,
        )
        .map_err(
            |_| "normalized foreign D41 child contains an invalid callback boundary entry plan",
        )?
    } else {
        validate_boundary_entry_plan(foreign.binding.boundary_entry_plan.clone(), &signature)
            .map_err(|_| "normalized foreign D41 child contains an invalid boundary entry plan")?
    };
    if validated_plan.plan() != &foreign.binding.boundary_entry_plan {
        return Err("normalized external child changed its boundary plan during replay");
    }
    let boundary_plan_identity = foreign
        .binding
        .boundary_entry_plan
        .contract_commitment_digest();
    let (selected_supply, execution) = match foreign.provider_execution {
        machine_code::ExternalExecutionRecord::FixedActivation(binding) => {
            if selected_plan.is_some() {
                return Err("fixed activation also names a foreign provider plan");
            }
            let execution = crate::native_artifact::provider_execution::rejoin_fixed_activation(
                module,
                declaration,
                foreign,
                binding,
            )?;
            (
                crate::physical::NativeSelectedSupply::FixedActivation(binding),
                execution,
            )
        }
        machine_code::ExternalExecutionRecord::CompilerImport(import) => {
            let selected =
                selected_plan.ok_or("compiler import lost its selected primitive plan")?;
            if target != import.locator().target().native_target() {
                return Err("compiler import belongs to another target");
            }
            let execution = crate::native_artifact::provider_execution::rejoin_compiler_import(
                module,
                declaration,
                foreign,
                import,
                selected,
            )?;
            (
                crate::physical::NativeSelectedSupply::ProviderPlan(selected.plan_digest()),
                execution,
            )
        }
        machine_code::ExternalExecutionRecord::Provider(record) => {
            let selected_plan =
                selected_plan.ok_or("normalized call has no selected checked provider plan")?;
            crate::native_artifact::provider_execution::validate_foreign_provider_binding(
                requirement_identity,
                foreign,
                std::slice::from_ref(selected_plan),
                &module.identities,
            )?;
            let execution = super::provider_custody::rejoin_admitted_provider_execution(
                requirement_identity,
                selected_plan,
                provider_executions,
                record,
            )?;
            (
                crate::physical::NativeSelectedSupply::ProviderPlan(selected_plan.plan_digest()),
                target_vocabulary::ExternalExecutionBinding::Provider(execution),
            )
        }
        machine_code::ExternalExecutionRecord::NativeBinding(_) => {
            if selected_plan.is_some() {
                return Err("native binding also names a selected provider plan");
            }
            let execution =
                rejoin_native_foreign_execution_indexed(module, *boundary, foreign, native_index)?;
            (
                crate::physical::NativeSelectedSupply::NativeBinding(execution.receipt()),
                target_vocabulary::ExternalExecutionBinding::NativeBinding(execution),
            )
        }
    };

    let foreign_key = (foreign.machine, invocation_site);
    let foreign_pos =
        object_foreign_calls.partition_point(|&(existing_key, _)| existing_key < foreign_key);
    let image_call = object_foreign_calls
        .get(foreign_pos)
        .filter(|&&(matched_key, candidate)| {
            matched_key == foreign_key && candidate.owner == foreign.owner
        })
        .filter(|_| {
            object_foreign_calls
                .get(foreign_pos + 1)
                .is_none_or(|&(next_key, _)| next_key != foreign_key)
        })
        .map(|&(_, candidate)| candidate)
        .ok_or("normalized foreign D41 child does not rejoin one final-image call")?;
    if image_call != foreign {
        return Err("normalized foreign D41 call custody changed before final-image emission");
    }

    let function = object
        .function_on_machine(occurrence.machine())
        .ok_or("normalized foreign D41 child names an absent object function")?;
    let matching_attributions = object
        .semantic_code_attribution_for_ordinal(occurrence.machine(), occurrence.operation_ordinal())
        .iter()
        .filter(|attribution| {
            attribution.attribution.site == machine_code::semantic_code_site(invocation_site)
        })
        .collect::<Vec<_>>();
    let intervals = CoveredInvocationIntervals::derive(function, &matching_attributions)?;
    intervals.require_invocation(
        fragment_rejoin.map(|rejoin| rejoin.call_span),
        target.architecture,
        foreign,
        object.text_bytes(),
    )?;
    let expected_kind = match target.architecture {
        Architecture::X86_64 => RelocationKind::X86_64Relative32,
        Architecture::Aarch64 => RelocationKind::Aarch64Branch26,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err("target does not support native import relocations");
        }
    };
    let (mutable_intervals, relocation) = if foreign.binding.import_locator().is_none() {
        if fragment_rejoin.is_none_or(|rejoin| rejoin.import.is_some()) {
            return Err("kernel entry lacks independently replayed fragment custody");
        }
        if intervals.has_text_relocation(object) {
            return Err("kernel entry contains an unexpected relocation");
        }
        (
            Vec::new(),
            if foreign.binding.fixed_activation().is_some() {
                PhysicalRelocationDisposition::ResolvedInternalCall
            } else {
                PhysicalRelocationDisposition::DirectInstructionBytes
            },
        )
    } else {
        let locator = foreign
            .binding
            .import_locator()
            .ok_or("normalized external call has no entry mechanism")?;
        if let Some((field_record, import)) = fragment_rejoin.and_then(|rejoin| rejoin.import) {
            let plan = publication
                .ok_or("fragment rejoin requires the publication binding")?
                .relocation_free_object();
            let field = &field_record.resolution;
            let field_offset = usize::try_from(field.field_section_offset).map_err(
                |_| "normalized foreign D41 import field offset does not fit this target",
            )?;
            let field_byte_width = usize::from(field.field_byte_width);
            let field_kind = match field.kind {
                machine_code::NormalizedForeignCallResolutionKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1 => {
                    RelocationKind::X86_64Relative32
                }
                machine_code::NormalizedForeignCallResolutionKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1 => {
                    RelocationKind::Aarch64Branch26
                }
            };
            if field_offset != foreign.text_offset
                || field_byte_width != 4
                || field.addend != 0
                || field_kind != expected_kind
            {
                return Err(
                    "normalized foreign D41 child changed import owner, symbol, addend, kind, or span",
                );
            }
            let mut overlapping_fields =
                plan.unresolved_normalized_foreign_calls
                    .iter()
                    .filter(|candidate| {
                        usize::try_from(candidate.resolution.field_section_offset).map_or(
                            true,
                            |offset| {
                                intervals.overlaps_object_span(
                                    offset,
                                    usize::from(candidate.resolution.field_byte_width),
                                )
                            },
                        )
                    });
            let (Some(sole_field), None) = (overlapping_fields.next(), overlapping_fields.next())
            else {
                return Err(
                    "normalized foreign invocation interval does not contain exactly one import field",
                );
            };
            if !std::ptr::eq(sole_field, field_record)
                || !intervals.contains_object_span(field_offset, field_byte_width)
            {
                return Err(
                    "normalized foreign selected import field lies outside its invocation interval",
                );
            }
            let field_end = field_offset
                .checked_add(field_byte_width)
                .ok_or("normalized foreign import field end overflow")?;
            if field.callback_materializations.is_empty() {
                (
                    vec![(field_offset, field_end)],
                    PhysicalRelocationDisposition::UnresolvedNormalizedForeignCallImportField(
                        normalized_foreign_call_import_field(
                            locator.identity_digest().as_bytes(),
                            boundary_plan_identity,
                            occurrence.machine(),
                            invocation_site,
                            field.boundary,
                            field.ordinal,
                            import.symbol,
                            foreign.text_offset,
                            field_byte_width,
                            field.addend,
                            field_kind,
                            final_image_symbol_digest,
                        ),
                    ),
                )
            } else {
                let expected_origin =
                    invocation_relocation_origin(function.symbol, invocation_site);
                let mut import_records = object
                    .relocations()
                    .records()
                    .map(|(_, relocation)| relocation)
                    .filter(|relocation| {
                        relocation.origin == expected_origin
                            && relocation.offset == field_offset
                            && relocation.byte_width == field_byte_width
                            && relocation.addend == field.addend
                            && relocation.kind == field_kind
                            && object
                                .object()
                                .layout
                                .normalized_imports
                                .iter()
                                .any(|import| {
                                    import.locator.as_ref() == locator
                                        && import.symbol == relocation.symbol_handle
                                })
                    });
                let (Some(import_relocation), None) =
                    (import_records.next(), import_records.next())
                else {
                    return Err(
                        "normalized foreign D41 child changed import owner, symbol, addend, kind, or span",
                    );
                };
                if foreign.callback_addresses.len() != field.callback_materializations.len() {
                    return Err(
                        "normalized foreign callback custody differs from its materialization inventory",
                    );
                }
                let mut mutable_intervals = vec![(field_offset, field_end)];
                let mut callback_relocations =
                    Vec::with_capacity(field.callback_materializations.len());
                for (custody, placed) in foreign
                    .callback_addresses
                    .iter()
                    .zip(field.callback_materializations.iter())
                {
                    let callback_symbol = callback_reference(
                        object,
                        linked_object,
                        custody.target.callback_function,
                    )?;
                    let mut exact_callback_relocation =
                        |section_offset: u64, kind: RelocationKind| -> Result<_, &'static str> {
                            let offset = usize::try_from(section_offset).map_err(|_| {
                                "normalized foreign D41 callback field offset does not fit this target"
                            })?;
                            let relocation = admitted_callback_relocation(
                                object
                                    .relocations()
                                    .records()
                                    .map(|(_, relocation)| relocation),
                                expected_origin,
                                offset,
                                callback_symbol,
                                kind,
                            )?;
                            if !intervals.contains_object_span(offset, 4) {
                                return Err(
                                    "normalized foreign callback relocation crosses its invocation interval",
                                );
                            }
                            let end = offset
                                .checked_add(4)
                                .ok_or("callback relocation end overflow")?;
                            mutable_intervals.push((offset, end));
                            Ok(relocation)
                        };
                    callback_relocations.push(match placed.encoding {
                        machine_code::PlacedCallbackAddressEncoding::X86_64Relative32 {
                            relocation_section_offset,
                            ..
                        } => NormalizedForeignCallbackRelocations::X86_64Relative32 {
                            callback_function: custody.target.callback_function,
                            relocation: exact_callback_relocation(
                                relocation_section_offset,
                                RelocationKind::X86_64Relative32,
                            )?,
                        },
                        machine_code::PlacedCallbackAddressEncoding::Aarch64PageAddress {
                            page_relocation_section_offset,
                            page_offset_relocation_section_offset,
                            ..
                        } => NormalizedForeignCallbackRelocations::Aarch64PageAddress {
                            callback_function: custody.target.callback_function,
                            page: exact_callback_relocation(
                                page_relocation_section_offset,
                                RelocationKind::Aarch64Page21,
                            )?,
                            page_offset: exact_callback_relocation(
                                page_offset_relocation_section_offset,
                                RelocationKind::Aarch64PageOffset12,
                            )?,
                        },
                    });
                }
                (
                    mutable_intervals,
                    PhysicalRelocationDisposition::UnresolvedNormalizedForeignCall(
                        normalized_foreign_call_relocation(
                            locator.identity_digest().as_bytes(),
                            boundary_plan_identity,
                            import_relocation.symbol_handle,
                            import_relocation.origin,
                            import_relocation.offset,
                            import_relocation.byte_width,
                            import_relocation.addend,
                            import_relocation.kind,
                            callback_relocations,
                            final_image_symbol_digest,
                        ),
                    ),
                )
            }
        } else {
            let mut matching_imports = object
                .object()
                .layout
                .normalized_imports
                .iter()
                .filter(|import| import.locator.as_ref() == locator);
            let (Some(import), None) = (matching_imports.next(), matching_imports.next()) else {
                return Err("normalized foreign D41 child does not rejoin one object import");
            };
            let overlapping_relocations = object
                .relocations()
                .records()
                .map(|(_, relocation)| relocation)
                .filter(|relocation| {
                    relocation.section == SectionKind::Text
                        && intervals.overlaps_object_span(relocation.offset, relocation.byte_width)
                })
                .collect::<Vec<_>>();
            let expected_origin = invocation_relocation_origin(function.symbol, invocation_site);
            let mut matching_import_relocations =
                overlapping_relocations
                    .iter()
                    .copied()
                    .filter(|relocation| {
                        relocation.origin == expected_origin
                            && relocation.offset == foreign.text_offset
                            && relocation.byte_width == 4
                            && relocation.symbol_handle == import.symbol
                            && relocation.addend == 0
                            && relocation.kind == expected_kind
                    });
            let (Some(relocation), None) = (
                matching_import_relocations.next(),
                matching_import_relocations.next(),
            ) else {
                return Err(
                    "normalized foreign D41 child changed import owner, symbol, addend, kind, or span",
                );
            };
            let mut callback_relocations = Vec::with_capacity(callbacks.len());
            for callback in callbacks {
                let callback_symbol =
                    callback_reference(object, linked_object, callback.target.callback_function)?;
                if !intervals.contains_object_span(callback.code_offset, callback.byte_count) {
                    return Err(
                        "normalized foreign D41 callback materialization left its operation interval",
                    );
                }
                let exact_callback_relocation =
                    |offset: usize, kind: RelocationKind| -> Result<_, &'static str> {
                        admitted_callback_relocation(
                            overlapping_relocations.iter().copied(),
                            expected_origin,
                            offset,
                            callback_symbol,
                            kind,
                        )
                    };
                callback_relocations.push(match callback.encoding {
                    machine_code::CallbackAddressEncoding::X86_64Relative32 {
                        relocation_offset,
                    } => NormalizedForeignCallbackRelocations::X86_64Relative32 {
                        callback_function: callback.target.callback_function,
                        relocation: exact_callback_relocation(
                            relocation_offset,
                            RelocationKind::X86_64Relative32,
                        )?,
                    },
                    machine_code::CallbackAddressEncoding::Aarch64PageAddress {
                        page_relocation_offset,
                        page_offset_relocation_offset,
                    } => NormalizedForeignCallbackRelocations::Aarch64PageAddress {
                        callback_function: callback.target.callback_function,
                        page: exact_callback_relocation(
                            page_relocation_offset,
                            RelocationKind::Aarch64Page21,
                        )?,
                        page_offset: exact_callback_relocation(
                            page_offset_relocation_offset,
                            RelocationKind::Aarch64PageOffset12,
                        )?,
                    },
                });
            }
            let expected_relocation_count = 1 + callback_relocations
                .iter()
                .map(|relocations| match relocations {
                    NormalizedForeignCallbackRelocations::X86_64Relative32 { .. } => 1,
                    NormalizedForeignCallbackRelocations::Aarch64PageAddress { .. } => 2,
                })
                .sum::<usize>();
            if overlapping_relocations.len() != expected_relocation_count
                || overlapping_relocations.iter().any(|relocation| {
                    !intervals.contains_object_span(relocation.offset, relocation.byte_width)
                })
            {
                return Err(
                    "normalized foreign invocation relocation inventory has extra or out-of-span fields",
                );
            }
            let mutable_intervals = overlapping_relocations
                .iter()
                .map(|relocation| {
                    let end = relocation
                        .offset
                        .checked_add(relocation.byte_width)
                        .ok_or("normalized foreign relocation end overflow")?;
                    Ok((relocation.offset, end))
                })
                .collect::<Result<Vec<_>, &'static str>>()?;
            (
                mutable_intervals,
                PhysicalRelocationDisposition::UnresolvedNormalizedForeignCall(
                    normalized_foreign_call_relocation(
                        locator.identity_digest().as_bytes(),
                        boundary_plan_identity,
                        import.symbol,
                        relocation.origin,
                        relocation.offset,
                        relocation.byte_width,
                        relocation.addend,
                        relocation.kind,
                        callback_relocations,
                        final_image_symbol_digest,
                    ),
                ),
            )
        }
    };

    let byte_digests = intervals.byte_digests(
        function.bytes(object),
        object.text_bytes(),
        image,
        &mutable_intervals,
        placement.seal_digests,
    )?;

    let realization = foreign.binding.clone();
    let role = BoundaryTraitSettlementRole::External {
        execution,
        realization,
    };
    let parent_identity = admitted_provider_boundary_trait_settlement_identity(
        occurrence,
        requirement_identity,
        selected_supply,
        target,
        execution,
        boundary_plan_identity,
        &foreign.binding.mechanism,
        structural_arguments,
        &declaration.structural_parameters,
    );
    let parent =
        PhysicalChildParent::BoundaryTraitSettlement(crate::physical::BoundaryTraitSettlement {
            occurrence: *occurrence,
            requirement_identity: requirement_identity.to_owned(),
            selected_supply,
            target,
            role,
            identity: parent_identity,
        });
    Ok(Some(placement.seal(
        parent,
        NativePhysicalOccurrence::Boundary(occurrence.identity()),
        intervals.machine,
        intervals.object,
        byte_digests.object,
        byte_digests.final_image,
        relocation,
    )?))
}

// A private body retains local unresolved symbol handles after composition.
// Its relocation must name that local reference, while the completed object
// must define the same function identity, not merely a matching symbol name.
fn callback_reference(
    object: &image_emission::ObjectArtifact,
    linked_object: &image_emission::ObjectArtifact,
    function: function_identity::MachineFunctionIdentity,
) -> Result<native_object::ObjectSymbolHandle, &'static str> {
    native_object::object_function_symbol(linked_object.object(), function)
        .ok_or("normalized foreign D41 callback lost its linked private definition")?;
    native_object::object_function_reference(object.object(), function)
        .map(|(symbol, _)| symbol)
        .ok_or("normalized foreign D41 callback lost its private object reference")
}

fn admitted_callback_relocation<'a>(
    candidates: impl Iterator<Item = &'a native_object::RelocationRecord>,
    origin: native_object::RelocationOrigin,
    offset: usize,
    callback_symbol: native_object::ObjectSymbolHandle,
    kind: RelocationKind,
) -> Result<NormalizedForeignCallbackRelocation, &'static str> {
    let mut matching = candidates.filter(|candidate| {
        candidate.origin == origin
            && candidate.offset == offset
            && candidate.byte_width == 4
            && candidate.symbol_handle == callback_symbol
            && candidate.addend == 0
            && candidate.kind == kind
    });
    let (Some(matching), None) = (matching.next(), matching.next()) else {
        return Err("normalized foreign D41 callback changed a private-function relocation");
    };
    Ok(normalized_foreign_callback_relocation(
        matching.symbol_handle,
        matching.origin,
        matching.offset,
        matching.byte_width,
        matching.addend,
        matching.kind,
    ))
}

pub(crate) fn normalized_foreign_structural_parameter_shapes(
    structural_arguments: &[terminal_psi::StructuralArgument],
    structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    caller_structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    parameter_order: &[terminal_psi::BoundaryParameterKind],
    callback_present: bool,
    plan_parameters: &target_vocabulary::ForeignCallOperands<'_>,
    pointer_shape: calling_conventions::ValueShape,
) -> Result<Option<Vec<calling_conventions::ValueShape>>, &'static str> {
    if structural_arguments.len() != structural_parameters.len() {
        return Err("normalized foreign D41 child changed its structural call occurrence");
    }
    if structural_arguments.is_empty() {
        return Ok(Some(Vec::new()));
    }
    if callback_present {
        return Ok(None);
    }
    let structural_positions = parameter_order
        .iter()
        .enumerate()
        .filter_map(|(position, kind)| {
            (*kind == terminal_psi::BoundaryParameterKind::Structural).then_some(position)
        });
    if plan_parameters.len() != parameter_order.len()
        || structural_positions.clone().count() != structural_arguments.len()
    {
        return Err("normalized foreign D41 child changed its structural call custody");
    }
    let mut shapes = Vec::with_capacity(structural_arguments.len());
    for (lane_position, ((argument, parameter), native_position)) in structural_arguments
        .iter()
        .zip(structural_parameters)
        .zip(structural_positions)
        .enumerate()
    {
        let placement = plan_parameters
            .get(native_position)
            .ok_or("normalized foreign D41 child lost a source transport operand")?;
        if usize::try_from(parameter.position).ok() != Some(lane_position)
            || argument.access != parameter.access
        {
            return Err("normalized foreign D41 child changed its structural call occurrence");
        }
        if !matches!(
            parameter.access,
            terminal_psi::StructuralAccess::SharedBorrow
                | terminal_psi::StructuralAccess::MutableBorrow
                | terminal_psi::StructuralAccess::WriteOnlyBorrow
        ) || parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
            || argument.path.is_empty()
            || argument
                .path
                .iter()
                .any(|segment| !matches!(segment, terminal_psi::StructuralPathSegment::Field(_)))
            || !caller_structural_parameters
                .iter()
                .any(|source| source.place == argument.place)
        {
            return Ok(None);
        }
        let access_pointer_word = placement
            .single_word_byte_size()
            .ok_or("normalized foreign D41 child changed its structural call custody")?;
        if placement.shape != pointer_shape || access_pointer_word != pointer_shape.byte_size {
            return Err("normalized foreign D41 child changed its structural call custody");
        }
        shapes.push(pointer_shape);
    }
    Ok(Some(shapes))
}

struct CoveredInvocationIntervals {
    machine: Vec<NativeByteSpan>, // Non-empty, strictly increasing, non-overlapping spans relative to the function's machine bytes.
    object: Vec<NativeByteSpan>, // Parallel 1:1 spans in object `.text` (`function.text_offset + machine[i].offset`).
}

struct CoveredByteDigests {
    object: [u8; 32],      // Zeroed when `seal_digests` is false.
    final_image: [u8; 32], // Equals `object` when `mutable_offsets` is empty.
}

impl CoveredInvocationIntervals {
    fn derive(
        function: &ObjectFunction,
        attributions: &[&ObjectCodeAttribution],
    ) -> Result<Self, &'static str> {
        if !attributions
            .iter()
            .any(|row| row.attribution.byte_count != 0)
        {
            return Err("normalized foreign call has no emitted attribution intervals");
        }
        let mut machine = Vec::with_capacity(attributions.len());
        let mut object = Vec::with_capacity(attributions.len());
        for attribution in attributions {
            let offset = attribution.attribution.code_offset;
            let count = attribution.attribution.byte_count;
            let object_offset = attribution.text_offset;
            // The fragment verifies zero-length anchors against their instruction
            // and site. They mark a position but own no bytes or relocations.
            if count == 0 {
                if offset > function.byte_count
                    || function.text_offset.checked_add(offset) != Some(object_offset)
                {
                    return Err("normalized foreign call has a detached attribution anchor");
                }
                continue;
            }
            if function.text_offset.checked_add(offset) != Some(object_offset)
                || offset
                    .checked_add(count)
                    .is_none_or(|end| end > function.byte_count)
                || object_offset.checked_add(count).is_none()
                || machine.last().is_some_and(|previous: &NativeByteSpan| {
                    previous
                        .offset()
                        .checked_add(previous.byte_count())
                        .is_none_or(|end| end >= offset)
                })
            {
                return Err(
                    "normalized foreign call has unordered, overlapping or detached intervals",
                );
            }
            machine.push(native_byte_span(offset, count));
            object.push(native_byte_span(object_offset, count));
        }
        Ok(Self { machine, object })
    }

    fn contains_object_span(&self, offset: usize, count: usize) -> bool {
        count != 0
            && offset.checked_add(count).is_some_and(|end| {
                let candidate = self.object.partition_point(|span| span.offset() <= offset);
                candidate.checked_sub(1).is_some_and(|index| {
                    let span = self.object[index];
                    span.offset()
                        .checked_add(span.byte_count())
                        .is_some_and(|span_end| end <= span_end)
                })
            })
    }

    fn has_text_relocation(&self, object: &image_emission::ObjectArtifact) -> bool {
        self.has_text_relocation_with(|start, end| object.has_text_relocation_in_range(start, end))
    }

    fn has_text_relocation_with(
        &self,
        mut has_relocation: impl FnMut(usize, usize) -> bool,
    ) -> bool {
        self.object.iter().any(|span| {
            span.offset()
                .checked_add(span.byte_count())
                .is_none_or(|end| has_relocation(span.offset(), end))
        })
    }

    fn overlaps_object_span(&self, offset: usize, count: usize) -> bool {
        offset.checked_add(count).is_none_or(|end| {
            let index = self.object.partition_point(|span| {
                span.offset()
                    .checked_add(span.byte_count())
                    .is_some_and(|span_end| span_end <= offset)
            });
            self.object.get(index).is_some_and(|span| {
                span.offset()
                    .checked_add(span.byte_count())
                    .is_none_or(|span_end| ranges_overlap(span.offset(), span_end, offset, end))
            })
        })
    }

    fn require_invocation(
        &self,
        placed: Option<&machine_code::PlacedInstructionSpan>,
        architecture: target::Architecture,
        foreign: &ObjectForeignCall,
        object_bytes: &[u8],
    ) -> Result<(), &'static str> {
        let (offset, count) = if let Some(placed) = placed {
            (
                usize::try_from(placed.section_offset)
                    .map_err(|_| "foreign call offset overflow")?,
                usize::try_from(placed.byte_count).map_err(|_| "foreign call size overflow")?,
            )
        } else {
            if foreign.binding.import_locator().is_none() {
                return Err("kernel entry lacks retained instruction custody");
            }
            // Without a fragment-published instruction span, verify the raw unpatched call stub
            // directly in object `.text`: `call rel32` (`e8 00 00 00 00`) on x86-64 or `bl #0`
            // (`0x9400_0000`) on AArch64.
            match architecture {
                target::Architecture::X86_64 => {
                    let offset = foreign
                        .text_offset
                        .checked_sub(1)
                        .ok_or("foreign x86 call opcode offset underflow")?;
                    let end = offset
                        .checked_add(5)
                        .ok_or("foreign x86 call end overflow")?;
                    if object_bytes.get(offset..end) != Some(&[0xe8, 0, 0, 0, 0]) {
                        return Err(
                            "foreign object call differs from its exact x86 import instruction",
                        );
                    }
                    (offset, 5)
                }
                target::Architecture::Aarch64 => {
                    let end = foreign
                        .text_offset
                        .checked_add(4)
                        .ok_or("foreign aarch64 call end overflow")?;
                    if !foreign.text_offset.is_multiple_of(4)
                        || object_bytes.get(foreign.text_offset..end)
                            != Some(&0x9400_0000_u32.to_le_bytes())
                    {
                        return Err(
                            "foreign object call differs from its exact aarch64 import instruction",
                        );
                    }
                    (foreign.text_offset, 4)
                }
                target::Architecture::Riscv64
                | target::Architecture::Alpha
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => {
                    return Err("target does not support native import instructions");
                }
            }
        };
        if !self.contains_object_span(offset, count) {
            return Err("normalized foreign invocation instruction is outside its owned intervals");
        }
        Ok(())
    }

    fn byte_digests(
        &self,
        machine_bytes: &[u8],
        object_bytes: &[u8],
        final_image_bytes: &[u8],
        mutable_offsets: &[(usize, usize)],
        seal_digests: bool,
    ) -> Result<CoveredByteDigests, &'static str> {
        for &(start, end) in mutable_offsets {
            let count = end
                .checked_sub(start)
                .ok_or("foreign mutable interval is reversed")?;
            if !self.contains_object_span(start, count) {
                return Err("foreign mutable interval crosses uncovered bytes");
            }
        }
        let mut object_digest = seal_digests.then(wire::crypto::blake3::Hasher::new);
        let mut final_image_digest =
            (seal_digests && !mutable_offsets.is_empty()).then(wire::crypto::blake3::Hasher::new);
        for (machine_span, object_span) in self.machine.iter().zip(&self.object) {
            let before_machine = span(machine_bytes, *machine_span)?;
            let before_object = span(object_bytes, *object_span)?;
            let after_image = span(final_image_bytes, *object_span)?;
            if before_machine != before_object {
                return Err("normalized foreign call changed before object custody");
            }
            if before_object != after_image {
                if mutable_offsets.is_empty() {
                    return Err(
                        "normalized foreign bytes changed outside their exact relocation set",
                    );
                }
                for (byte_index, (before, after)) in
                    before_object.iter().zip(after_image).enumerate()
                {
                    if before != after {
                        let offset = object_span
                            .offset()
                            .checked_add(byte_index)
                            .ok_or("normalized foreign covered byte offset overflow")?;
                        if !mutable_offsets
                            .iter()
                            .any(|(start, end)| offset >= *start && offset < *end)
                        {
                            return Err(
                                "normalized foreign bytes changed outside their exact relocation set",
                            );
                        }
                    }
                }
            }
            if let Some(hasher) = &mut object_digest {
                hasher.update(before_object);
            }
            if let Some(hasher) = &mut final_image_digest {
                hasher.update(after_image);
            }
        }
        let object = object_digest.map_or([0; 32], |hasher| hasher.finalize().into());
        let final_image = final_image_digest.map_or(object, |hasher| hasher.finalize().into());
        Ok(CoveredByteDigests {
            object,
            final_image,
        })
    }
}

pub(super) mod floating_control;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overlaps_object_span_fails_closed_on_integer_overflow() {
        let intervals = CoveredInvocationIntervals {
            machine: vec![native_byte_span(0, 8)],
            object: vec![native_byte_span(16, 8)],
        };
        assert!(!intervals.overlaps_object_span(0, 16));
        assert!(intervals.overlaps_object_span(20, 4));
        assert!(!intervals.overlaps_object_span(24, 4));
        assert!(intervals.overlaps_object_span(usize::MAX - 1, 4));

        let overflowing_span_intervals = CoveredInvocationIntervals {
            machine: vec![native_byte_span(0, 8)],
            object: vec![native_byte_span(usize::MAX - 2, 8)],
        };
        assert!(overflowing_span_intervals.overlaps_object_span(0, 4));
        assert!(overflowing_span_intervals.has_text_relocation_with(|_, _| false));
    }
}
