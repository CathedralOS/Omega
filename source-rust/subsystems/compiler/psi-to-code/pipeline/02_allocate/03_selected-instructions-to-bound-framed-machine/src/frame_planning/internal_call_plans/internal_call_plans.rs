// We capture internal-call publication facts (`PhysicalInternalCallPlans`) while
// physical instructions, frame geometry, and emission semantics are still owned.
//
// `capture` walks every function in the post-allocation program and:
//   1. Records incoming structural parameter descriptors and indirect homes (for
//      non-hardware-entry functions, skipping inline register/stack values).
//   2. Splits each function's call contracts into `unpublished_calls` and the
//      published calls admitted by `published_call`.
//   3. For each published call, resolves every structural argument's concrete
//      `StructuralSourceLocation` (incoming placement, established primitive local,
//      established byte/element view, or structural block parameter), gathers copy
//      extent/transfer instructions for owned value copies (building a lazy sorted
//      access index when a function has multiple calls and >16 memory accesses),
//      and attaches the verified scalar call result when present.

// Scope boundary: we publish direct-machine internal call records only. Inlined
// calls, indirect callable targets, borrowed-scalar-reference arguments, cleanup
// call sites, and calls with structural results stay in `unpublished_calls` rather
// than entering the published call list.

// Provenance: machine-keyed lookups live in `source.rs`, view/local/result checks
// live in `established_views.rs`, `primitive_locals/`, and `scalar_result.rs`,
// and incoming-location unit tests live in `incoming_tests.rs`.

use InternalCallPlanError as Error;
use calling_conventions::{IndirectPointerLocation, ValueLocation, ValuePlacement};
use machine_code::internal_call_plans::*;
use machine_code::{
    InternalUnitCallSource, InternalUnitScalarArgumentSourceRecord,
    InternalUnitStructuralArgumentSourceRecord, StructuralSourceLocation, UnitParameterHomeRecord,
    UnitParameterRecord,
};
use selected_instructions::{SelectedFunction, SelectedMemoryAccessRole};
use semantic_vocabulary::{MachineId, PlaceId};
use target_vocabulary::CallSiteOwner;
use target_vocabulary::{LegalizedScalarArgument, NativeCallOrigin};

struct PlanningSource<'a> {
    program: &'a post_allocation_machine::PostAllocationMachineProgram,
    frames: &'a machine_code::TargetFrameLayoutPlan,
    semantic: &'a target_vocabulary::publication::EmissionProgramFacts,
    frames_strictly_sorted: bool, // Enables direct-index + binary-search lookup in `source::frame`.
    semantic_strictly_sorted: bool, // Enables direct-index + binary-search lookup in `source::function_facts`.
}

pub fn capture(
    program: &post_allocation_machine::PostAllocationMachineProgram,
    frames: &machine_code::TargetFrameLayoutPlan,
    semantic: &target_vocabulary::publication::EmissionProgramFacts,
) -> PhysicalInternalCallPlans {
    let frames_strictly_sorted = frames
        .functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);
    let semantic_strictly_sorted = semantic
        .functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);
    let source = PlanningSource {
        program,
        frames,
        semantic,
        frames_strictly_sorted,
        semantic_strictly_sorted,
    };
    PhysicalInternalCallPlans {
        functions: program
            .functions
            .iter()
            .map(|function| PhysicalFunctionInternalCalls {
                machine: function.machine,
                unpublished_calls: function
                    .calls
                    .iter()
                    .filter(|call| !published_call(function, call))
                    .map(|call| call.instruction)
                    .collect(),
                publication: prepare(&source, function),
            })
            .collect(),
    }
}

mod source;

fn prepare(
    source: &PlanningSource<'_>,
    selected: &SelectedFunction,
) -> Result<InternalCallPublication, Error> {
    let mut publication = InternalCallPublication {
        parameters: Vec::new(),
        homes: Vec::new(),
        calls: Vec::new(),
    };
    let is_hardware_entry = source
        .program
        .contracts
        .function_abi(selected.machine)
        .is_some_and(|abi| abi.assembly_hardware_entry.is_some());
    if !is_hardware_entry && let Some(contract) = &selected.structural {
        let parameters = &mut publication.parameters;
        parameters.reserve(contract.parameters.len());
        let homes = &mut publication.homes;
        for parameter in &contract.parameters {
            let target = &parameter.target;
            parameters.push(UnitParameterRecord {
                place: target.place,
                structural_type: target.structural_type,
                multiplicity: target.multiplicity,
                access: target.access,
                shape: target.shape,
            });
            if inline_value_placement(
                selected,
                target.structural_type,
                target.access,
                target.shape,
                &target.placement,
            ) {
                continue;
            }
            homes.push(UnitParameterHomeRecord {
                place: target.place,
                structural_type: target.structural_type,
                multiplicity: target.multiplicity,
                access: target.access,
                shape: target.shape,
                source: target.placement.clone(),
                location: parameter_location(contract, target)?,
                indirect: true,
            });
        }
    }
    let mut cached_frame_bytes: Option<u32> = None;
    let use_roster = selected.calls.len() > 1;
    let mut instruction_roster: Option<crate::instruction_roster::SelectedInstructionRoster<'_>> =
        None;
    let use_access_index = selected.calls.len() > 1 && selected.memory_accesses.len() > 16;
    let mut owned_access_index: Option<
        Vec<(
            semantic_vocabulary::OperationId,
            semantic_vocabulary::PlaceId,
            usize,
        )>,
    > = None;
    for contract in selected
        .calls
        .iter()
        .filter(|contract| published_call(selected, contract))
    {
        let call = &contract.call;
        let frame_bytes = match cached_frame_bytes {
            Some(bytes) => bytes,
            None => {
                let bytes = u32::try_from(
                    source::frame(source, selected.machine)?
                        .map_or(0, |frame| frame.frame_size_bytes),
                )
                .map_err(|_| Error::Overflow)?;
                cached_frame_bytes = Some(bytes);
                bytes
            }
        };
        let mut arguments = Vec::new();
        let mut scalar_arguments = Vec::new();
        for (parameter_index, argument) in call.arguments.iter().enumerate() {
            if let LegalizedScalarArgument::Scalar {
                source: value,
                placement,
            } = argument
            {
                scalar_arguments.push(PhysicalScalarCallArgument {
                    parameter_index: u32::try_from(parameter_index).map_err(|_| Error::Overflow)?,
                    source: InternalUnitScalarArgumentSourceRecord::SelectedCall {
                        source_value: value.value,
                        scalar_type: value.scalar_type,
                        instruction: contract.instruction,
                    },
                    destination: placement.clone(),
                });
                continue;
            }
            let LegalizedScalarArgument::Structural { target, .. } = argument else {
                return Err(Error::Unsupported("Unit call scalar publication"));
            };
            let (argument_source, location) = match &target.source {
                target_vocabulary::TargetStructuralArgumentSource::StructuralHome { .. } => {
                    return Err(Error::Mismatch(
                        "aggregate home cannot use pointer-only call records",
                    ));
                }
                target_vocabulary::TargetStructuralArgumentSource::EstablishedPrimitiveLocal {
                    psi_operation,
                } => (
                    InternalUnitStructuralArgumentSourceRecord::EstablishedPrimitiveLocal {
                        psi_operation: *psi_operation,
                    },
                    primitive_locals::location(source, selected, target, *psi_operation)?,
                ),
                target_vocabulary::TargetStructuralArgumentSource::Placement(placement) => (
                    InternalUnitStructuralArgumentSourceRecord::Placement(placement.clone()),
                    source_location(selected, target.place)?,
                ),
                target_vocabulary::TargetStructuralArgumentSource::EstablishedByteView {
                    psi_operation,
                } => (
                    InternalUnitStructuralArgumentSourceRecord::EstablishedByteView {
                        psi_operation: *psi_operation,
                    },
                    established_views::location(source, selected, target, *psi_operation)?,
                ),
                target_vocabulary::TargetStructuralArgumentSource::EstablishedElementView {
                    psi_operation,
                } => (
                    InternalUnitStructuralArgumentSourceRecord::EstablishedElementView {
                        psi_operation: *psi_operation,
                    },
                    established_views::location(source, selected, target, *psi_operation)?,
                ),
                target_vocabulary::TargetStructuralArgumentSource::BlockParameter {
                    block,
                    place,
                } => (
                    InternalUnitStructuralArgumentSourceRecord::BlockParameter {
                        block: *block,
                        place: *place,
                    },
                    established_views::block_location(source, selected, target, *block, *place)?,
                ),
            };
            let span = if target.access == terminal_psi::StructuralAccess::Owned {
                let operation = contract
                    .owner
                    .operation()
                    .ok_or(Error::Mismatch("cleanup cannot own an outgoing value copy"))?;
                let mut extent = Vec::new();
                let mut transfers = Vec::new();
                if use_access_index {
                    let index = owned_access_index.get_or_insert_with(|| {
                        let mut rows: Vec<_> = selected
                            .memory_accesses
                            .iter()
                            .enumerate()
                            .filter_map(|(idx, row)| match row.origin {
                                selected_instructions::SelectedMemoryAccessOrigin::Operation(
                                    op,
                                ) => Some((op, row.place, idx)),
                                selected_instructions::SelectedMemoryAccessOrigin::Edge(_)
                                | selected_instructions::SelectedMemoryAccessOrigin::Block(_) => {
                                    None
                                }
                            })
                            .collect();
                        rows.sort_by_key(|&(op, place, _)| (op, place));
                        rows
                    });
                    let start = index
                        .partition_point(|&(op, place, _)| (op, place) < (operation, target.place));
                    for &(op, place, row_idx) in &index[start..] {
                        if op != operation || place != target.place {
                            break;
                        }
                        let row = &selected.memory_accesses[row_idx];
                        if !matches!(row.role, SelectedMemoryAccessRole::AddressOutgoing { .. }) {
                            extent.push(row.instruction);
                        }
                        if matches!(
                            row.role,
                            SelectedMemoryAccessRole::ReadPlace
                                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                        ) {
                            transfers.push(row.instruction);
                        }
                    }
                } else {
                    for row in &selected.memory_accesses {
                        if row.origin
                            != selected_instructions::SelectedMemoryAccessOrigin::Operation(
                                operation,
                            )
                            || row.place != target.place
                        {
                            continue;
                        }
                        if !matches!(row.role, SelectedMemoryAccessRole::AddressOutgoing { .. }) {
                            extent.push(row.instruction);
                        }
                        if matches!(
                            row.role,
                            SelectedMemoryAccessRole::ReadPlace
                                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                        ) {
                            transfers.push(row.instruction);
                        }
                    }
                }
                PhysicalArgumentSpan::Copy { extent, transfers }
            } else {
                PhysicalArgumentSpan::Call
            };
            arguments.push(PhysicalStructuralCallArgument {
                place: target.place,
                access: target.access,
                path: target.path.clone(),
                root_structural_type: target.root_structural_type,
                structural_type: target.structural_type,
                shape: target.shape,
                source_byte_offset: target.source_byte_offset,
                source_location: location,
                call_stack_bytes: frame_bytes,
                fixed_array_length: target.fixed_array_length,
                element_stride: target.element_stride,
                source: argument_source,
                destination: target.destination.clone(),
                span,
            });
        }
        let call_source = match &call.source {
            NativeCallOrigin::Authored => InternalUnitCallSource::Authored,
            NativeCallOrigin::ProgramEntry {
                boundary,
                entry,
                source_signature,
                completion_claim_sources,
                completion_receipts,
            } => InternalUnitCallSource::ProgramEntry {
                boundary: *boundary,
                entry: *entry,
                source_signature: *source_signature,
                completion_claim_sources: completion_claim_sources.clone(),
                completion_receipts: completion_receipts.clone(),
            },
            NativeCallOrigin::InstalledProvider {
                boundary,
                provider,
                completion_claim_sources,
                completion_receipts,
            } => InternalUnitCallSource::InstalledProvider {
                boundary: *boundary,
                provider: Box::new(provider.clone()),
                completion_claim_sources: completion_claim_sources.clone(),
                completion_receipts: completion_receipts.clone(),
            },
        };
        let semantic_result = scalar_result::result(
            source,
            selected,
            contract,
            use_roster.then_some(&mut instruction_roster),
        )?;
        publication.calls.push(PhysicalInternalCall {
            instruction: contract.instruction,
            source: call_source,
            owner: contract.owner,
            target: call.target.machine().ok_or(Error::Mismatch(
                "legacy call mirror requires a direct machine target",
            ))?,
            semantic_result,
            scalar_arguments,
            arguments,
            claim_transfers: call.claim_transfers.clone(),
        });
    }
    Ok(publication)
}

fn published_call(
    selected: &SelectedFunction,
    contract: &selected_instructions::SelectedCallContract,
) -> bool {
    if !contract.inline_path.is_empty() {
        return false;
    }
    if contract.call.target.machine().is_none() {
        return false;
    }
    if contract.call.arguments.iter().any(|argument| {
        matches!(argument, LegalizedScalarArgument::Structural { target, .. }
            if target.shape.class == calling_conventions::ValueClass::BorrowedScalarReference)
    }) {
        return false;
    }
    if !matches!(contract.owner, CallSiteOwner::Operation(_)) {
        return false;
    }
    contract.call.structural_result.is_none()
        && !contract.call.arguments.iter().any(|argument| {
            let LegalizedScalarArgument::Structural { target, .. } = argument else {
                return false;
            };
            if inline_value_placement(
                selected,
                target.structural_type,
                target.access,
                target.shape,
                &target.destination,
            ) {
                return true;
            }
            use target_vocabulary::TargetStructuralArgumentSource;
            match &target.source {
                TargetStructuralArgumentSource::Placement(placement) => {
                    selected.structural.as_ref().is_some_and(|signature| {
                        signature.parameters.iter().any(|parameter| {
                            parameter.target.place == target.place
                                && parameter.target.placement == *placement
                                && inline_value_placement(
                                    selected,
                                    parameter.target.structural_type,
                                    parameter.target.access,
                                    parameter.target.shape,
                                    placement,
                                )
                        })
                    })
                }
                TargetStructuralArgumentSource::StructuralHome { .. } => true,
                TargetStructuralArgumentSource::BlockParameter { block, place } => {
                    let Some(signature) = &selected.structural else {
                        return true;
                    };
                    let Some(parameter) = selected.structural_block_parameter(*block, *place)
                    else {
                        return true;
                    };
                    parameter.place != target.place
                        || parameter.structural_type != target.root_structural_type
                        || structural_storage_queries::address_joins::is_address_join_in(
                            parameter,
                            signature.structural_types.as_slice(),
                        )
                        || !signature.structural_types.iter().any(|declaration| {
                            declaration.id == target.root_structural_type
                                && matches!(
                                    declaration.shape,
                                    terminal_psi::StructuralTypeShape::ByteSequence(
                                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                                    ) | terminal_psi::StructuralTypeShape::ElementView { .. }
                                )
                        })
                }
                TargetStructuralArgumentSource::EstablishedPrimitiveLocal { .. }
                | TargetStructuralArgumentSource::EstablishedByteView { .. }
                | TargetStructuralArgumentSource::EstablishedElementView { .. } => false,
            }
        })
        && (contract.call.result_placement.is_none()
            || contract
                .call
                .arguments
                .iter()
                .any(|argument| matches!(argument, LegalizedScalarArgument::Structural { .. })))
}

// This publication table describes incoming pointers and value copies.
// Inline descriptors, like inline owned aggregates, live in the selected
// call contract and have no indirect pointer home to publish.
fn inline_value_placement(
    selected: &SelectedFunction,
    structural_type: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
    logical: calling_conventions::ValueShape,
    placement: &ValuePlacement,
) -> bool {
    let direct_slice = placement.shape == calling_conventions::ValueShape::integer(16, 8)
        && selected
            .structural
            .as_ref()
            .and_then(|signature| signature.structural_type(structural_type))
            .is_some_and(|declaration| {
                calling_conventions::terminal_layout::direct_slice_parameter(
                    &declaration.shape,
                    access,
                    logical,
                )
            });
    (access == terminal_psi::StructuralAccess::Owned || direct_slice)
        && ((placement.shape == calling_conventions::ValueShape::integer(0, 1)
            && placement.locations.is_empty())
            || !placement.locations.is_empty()
                && placement.locations.iter().all(|location| {
                    matches!(
                        location,
                        calling_conventions::register_or_stack_pair_pattern!(..)
                    )
                }))
}
fn source_location(
    function: &SelectedFunction,
    place: PlaceId,
) -> Result<StructuralSourceLocation, Error> {
    let contract = function.structural.as_ref().ok_or(Error::Mismatch(
        "structural argument has no incoming contract",
    ))?;
    let mut parameters = contract
        .parameters
        .iter()
        .filter(|parameter| parameter.target.place == place);
    let (Some(parameter), None) = (parameters.next(), parameters.next()) else {
        return Err(Error::Mismatch(
            "structural argument has no unique incoming root",
        ));
    };
    parameter_location(contract, &parameter.target)
}

fn parameter_location(
    contract: &target_vocabulary::LegalizedStructuralContract,
    parameter: &target_vocabulary::TargetStructuralParameter,
) -> Result<StructuralSourceLocation, Error> {
    let declared = contract
        .structural_type(parameter.structural_type)
        .ok_or(Error::Mismatch(
            "structural parameter has no declared carrier",
        ))?;
    incoming_location(parameter.access, &parameter.placement, &declared.shape)
}

fn incoming_location(
    access: terminal_psi::StructuralAccess,
    placement: &ValuePlacement,
    declaration: &terminal_psi::StructuralTypeShape,
) -> Result<StructuralSourceLocation, Error> {
    if access == terminal_psi::StructuralAccess::Owned {
        let [
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset: Some(_),
                byte_size,
                alignment,
            },
        ] = placement.locations.as_slice()
        else {
            return Err(Error::Mismatch("owned incoming home has no ABI value copy"));
        };
        if !placement.shape.class.is_integer()
            || *byte_size != placement.shape.byte_size
            || *alignment != placement.shape.alignment
        {
            return Err(Error::Mismatch(
                "owned incoming home differs from value shape",
            ));
        }
        return Ok(match pointer {
            IndirectPointerLocation::Register(register) => {
                StructuralSourceLocation::IncomingIndirectPointer {
                    register: *register,
                }
            }
            IndirectPointerLocation::Stack {
                stack_byte_offset,
                alignment,
            } => StructuralSourceLocation::IncomingIndirectStackPointer {
                stack_byte_offset: *stack_byte_offset,
                alignment: *alignment,
            },
        });
    }
    let scalar_descriptor =
        placement.shape.class == calling_conventions::ValueClass::BorrowedScalarReference;
    let opaque_pointer =
        calling_conventions::terminal_layout::opaque_borrow_transport(declaration, access);
    if opaque_pointer.is_some_and(|pointer| pointer != placement.shape) {
        return Err(Error::Mismatch(
            "opaque borrow has a substituted pointer shape",
        ));
    }
    if !(opaque_pointer.is_some()
        || placement.shape.class == calling_conventions::ValueClass::BorrowedReference
        || scalar_descriptor
            && placement.shape == calling_conventions::ValueShape::borrowed_scalar_reference())
    {
        return Err(Error::Mismatch("borrowed home has no reference ABI"));
    }
    let location = match placement.locations.as_slice() {
        [
            ValueLocation::Register {
                register,
                value_byte_offset: 0,
                byte_size: 8,
            },
        ] if !scalar_descriptor => IndirectPointerLocation::Register(*register),
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size: 8,
                alignment: 8,
            },
        ] if !scalar_descriptor => IndirectPointerLocation::Stack {
            stack_byte_offset: *stack_byte_offset,
            alignment: 8,
        },
        [
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset: None,
                byte_size,
                alignment,
            },
        ] if opaque_pointer.is_none()
            && *byte_size == placement.shape.byte_size
            && *alignment == placement.shape.alignment
            && indirect_pointer_supports_copy(pointer) =>
        {
            *pointer
        }
        _ => {
            return Err(Error::Unsupported(
                "borrowed publication requires exact pointer placement",
            ));
        }
    };
    Ok(if opaque_pointer.is_some() {
        StructuralSourceLocation::IncomingOpaquePointer { location }
    } else {
        StructuralSourceLocation::IncomingBorrowedPointer { location }
    })
}

fn indirect_pointer_supports_copy(pointer: &IndirectPointerLocation) -> bool {
    match pointer {
        IndirectPointerLocation::Register(_) => true,
        IndirectPointerLocation::Stack {
            stack_byte_offset,
            alignment: 8,
        } => stack_byte_offset.is_multiple_of(8),
        _ => false,
    }
}

#[cfg(test)]
mod incoming_tests;

mod established_views;

mod primitive_locals;
mod scalar_result;
