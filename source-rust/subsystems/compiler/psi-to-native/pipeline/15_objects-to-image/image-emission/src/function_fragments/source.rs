pub(super) fn profile(
    source: &crate::object_input::ObjectEmissionInput,
) -> Option<target::TargetProfile> {
    source.emission_facts().physical.contracts.profile()
}

pub(crate) fn selected_constant_operand(
    replay: &crate::FragmentReplay,
    machine: semantic_vocabulary::MachineId,
    instruction: selected_instructions::SelectedInstructionId,
    operand: u16,
) -> Result<Option<u64>, super::Error> {
    let function = replay
        .original_encoding()
        .ok_or(Error::Mismatch(
            "original physical instructions were not retained (ReplayUnavailable)",
        ))?
        .physical
        .function(machine)
        .ok_or(super::Error::Mismatch(
            "constant operand has no retained function",
        ))?;
    installation_admission::selected::selected_constant_operand(function, instruction, operand)
        .map_err(Into::into)
}

use super::Error;
use crate::object_input::ObjectEmissionInput;
use machine_code::function_metadata::FunctionTemporaryStack;
use machine_code::{FunctionFragmentEmissionPlan, FunctionTargetFrameLayout};
use semantic_vocabulary::MachineId;

mod stack_calls {
    use super::{Error, MachineId};
    use crate::object_input::ObjectEmissionInput;
    use selected_instructions::SelectedCallTarget;
    use target_vocabulary::{CallSiteOwner, NativeCallTarget};

    #[derive(Clone, Copy)]
    pub(in crate::function_fragments) struct CallStackEdge {
        pub owner: CallSiteOwner,
        pub callee: MachineId,
        pub section_offset: u64,
    }

    impl From<&machine_code::PlacedInternalMachineCallResolution> for CallStackEdge {
        fn from(call: &machine_code::PlacedInternalMachineCallResolution) -> Self {
            Self {
                owner: call.owner,
                callee: call.callee,
                section_offset: call.field_section_offset,
            }
        }
    }

    pub(in crate::function_fragments) fn stack_calls(
        source: &ObjectEmissionInput,
        machine: MachineId,
        callable_invocations: &terminal_semantics::callable_values::ReachableCallableInvocations,
    ) -> Result<Vec<CallStackEdge>, Error> {
        let text = source.text_section();
        let mut edges = text
            .resolved_internal_machine_calls
            .iter()
            .filter(|call| call.caller == machine)
            .map(CallStackEdge::from)
            .collect::<Vec<_>>();
        let emissions = source;
        let selected = emissions
            .emission_facts()
            .physical
            .calls
            .function(machine)
            .ok_or(Error::Mismatch("stack caller has no selected function"))?;
        let placed = text
            .function(machine)
            .ok_or(Error::Mismatch("stack caller has no placed function"))?;
        let catalog = emissions
            .emission_facts()
            .physical
            .contracts
            .publication()
            .code_catalogs()
            .dynamic_dispatch();
        for call in &selected.calls {
            if let NativeCallTarget::Callable { callee, contract } = call.call.target {
                use terminal_semantics::callable_values::CallableInvocationTarget;
                let site = crate::callable_calls::call_site(call.owner)
                    .map_err(|detail| Error::CallableInvocation { detail })?;
                let Some(invocation) = callable_invocations.site(machine, site) else {
                    if callable_invocations
                        .reached_machines
                        .binary_search(&machine)
                        .is_ok()
                    {
                        return Err(Error::Mismatch(
                            "callable stack demand lost its reached occurrence",
                        ));
                    }
                    // Retaining an uninvoked body adds no activation demand.
                    continue;
                };
                if invocation.invocation.target != CallableInvocationTarget::Value(callee, contract)
                {
                    return Err(Error::Mismatch(
                        "callable stack demand changed its evaluated code or contract",
                    ));
                }
                if !invocation.targets_are_resolved() {
                    return Err(Error::Unsupported(
                        "callable stack demand has unresolved code and no physical ceiling",
                    ));
                }
                let instruction = call
                    .occurrence
                    .as_ref()
                    .ok_or(Error::Mismatch("callable stack call has no instruction"))?;
                if instruction.target != Some(SelectedCallTarget::Callable { contract }) {
                    return Err(Error::Mismatch("callable stack call target changed"));
                }
                let span = placed
                    .instruction_span(call.instruction)
                    .ok_or(Error::Mismatch("callable stack call has no emitted span"))?;
                for callee in &invocation.selected_machines {
                    if text.function(*callee).is_none() {
                        return Err(Error::Mismatch(
                            "callable stack call target has no emitted function",
                        ));
                    }
                    edges.push(CallStackEdge {
                        owner: call.owner,
                        callee: *callee,
                        section_offset: span.section_offset,
                    });
                }
                continue;
            }
            let NativeCallTarget::Dynamic {
                interface, slot, ..
            } = call.call.target
            else {
                continue;
            };
            let instruction = call
                .occurrence
                .as_ref()
                .ok_or(Error::Mismatch("dynamic stack call has no instruction"))?;
            if instruction.target != Some(SelectedCallTarget::Dynamic { interface, slot }) {
                return Err(Error::Mismatch("dynamic stack call target changed"));
            }
            let span = placed
                .instruction_span(call.instruction)
                .ok_or(Error::Mismatch("dynamic stack call has no emitted span"))?;
            let position = usize::try_from(slot).map_err(|_| Error::Overflow)?;
            if catalog
                .interface(interface)
                .and_then(|interface| interface.slots.get(position))
                .is_none()
            {
                return Err(Error::Mismatch("dynamic stack call has no declared slot"));
            }
            let mut targets = Vec::new();
            for table in catalog
                .tables
                .iter()
                .filter(|table| table.interface == interface)
            {
                let target = table.rows.get(position).ok_or(Error::Mismatch(
                    "dynamic stack call table is missing its slot",
                ))?;
                if let Some(target) = target {
                    if text.function(*target).is_none() {
                        return Err(Error::Mismatch(
                            "dynamic stack call target has no emitted function",
                        ));
                    }
                    targets.push(*target);
                }
            }
            targets.sort();
            targets.dedup();
            edges.extend(targets.into_iter().map(|callee| CallStackEdge {
                owner: call.owner,
                callee,
                section_offset: span.section_offset,
            }));
        }
        Ok(edges)
    }
}

#[cfg(test)]
pub(super) use abstract_operations::requires_graph_storage_replay;
pub(super) use stack_calls::{CallStackEdge, stack_calls};

pub(super) fn fragments(source: &ObjectEmissionInput) -> &FunctionFragmentEmissionPlan {
    source.fragments()
}

/// The optimized program's function for `machine`, which must be unique.
pub(super) fn function_facts(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&verified_optimization_input::publication::EmissionFunctionFacts, Error> {
    let mut functions = source
        .emission_facts()
        .semantic
        .program
        .functions
        .iter()
        .filter(|function| function.machine == machine);
    match (functions.next(), functions.next()) {
        (Some(function), None) => Ok(function),
        _ => Err(Error::Mismatch(
            "shared function has no unique current source",
        )),
    }
}

/// Callable reach was evaluated during preparation against the exact optimized
/// program and invocation roots; the driver carried the program entry's summary.
pub(super) fn callable_invocations(
    source: &ObjectEmissionInput,
) -> Result<&terminal_semantics::callable_values::ReachableCallableInvocations, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .execution()
        .map(target_vocabulary::NativeExecutionFacts::callable_invocations)
        .ok_or(Error::Mismatch(
            "current program has no prepared callable invocation context",
        ))
}

pub(super) fn publication_function(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&target_vocabulary::NativeFunctionPublication, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .publication()
        .function(machine)
        .ok_or(Error::Mismatch("current function has no publication facts"))
}

/// The target calling contract retained by the current physical program.
pub(super) fn function_abi(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&target_vocabulary::function_abi::LegalizedFunctionAbi, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .function_abi(machine)
        .ok_or(Error::Mismatch(
            "shared function has no current calling contract",
        ))
}

pub(super) fn frame(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<Option<&FunctionTargetFrameLayout>, Error> {
    let layout = source.frame_layout();
    let mut rows = layout.functions.iter().filter(|row| row.machine == machine);
    match (rows.next(), rows.next()) {
        (Some(row), None) => Ok(Some(row)),
        _ => Err(Error::Mismatch(
            "shared frame has no unique function geometry",
        )),
    }
}

pub(super) fn fragment_metadata(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<
    (
        Option<semantic_vocabulary::StructuralTypeId>,
        &target_vocabulary::TerminalPsiProvenance,
    ),
    Error,
> {
    let plan = fragments(source);
    if let Some(function) = plan.function(machine) {
        return Ok((function.attachment, &function.provenance));
    }
    Err(Error::Mismatch("missing placed fragment"))
}

pub(super) fn temporary_stack_index(
    rows: &[FunctionTemporaryStack],
    machine: MachineId,
) -> Result<usize, Error> {
    rows.binary_search_by_key(&machine, |row| row.machine)
        .map_err(|_| Error::Mismatch("missing selected function for temporary stack replay"))
}

fn ordered_temporary_stack_rows(
    mut rows: Vec<FunctionTemporaryStack>,
    duplicate: &'static str,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    rows.sort_unstable_by_key(|row| row.machine);
    if rows
        .windows(2)
        .any(|pair| pair[0].machine == pair[1].machine)
    {
        return Err(Error::Mismatch(duplicate));
    }
    Ok(rows)
}

pub(super) fn temporary_stack_bytes_by_function(
    source: &ObjectEmissionInput,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    ordered_temporary_stack_rows(
        source.emission_facts().physical.temporary_stack.clone(),
        "temporary stack plan repeats a function",
    )
}

pub(super) fn decoded_temporary_stack_bytes_by_function(
    source: &ObjectEmissionInput,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let mut peaks = ordered_temporary_stack_rows(
        source
            .emission_facts()
            .physical
            .cpu
            .functions
            .iter()
            .map(|function| FunctionTemporaryStack {
                machine: function.machine,
                byte_count: 0,
            })
            .collect(),
        "encoding instruction roster changed for temporary stack replay",
    )?;
    let mut rows = source.readback().instruction_effects.iter();
    let mut seen = std::collections::BTreeSet::new();
    for &(machine, instruction) in &source.emission_facts().physical.cpu.instruction_roster {
        let row = rows.next().ok_or(Error::Mismatch(
            "missing encoding row for temporary stack replay",
        ))?;
        if row.machine != machine
            || row.instruction != instruction
            || !seen.insert((machine, instruction))
        {
            return Err(Error::Mismatch(
                "encoding instruction roster changed for temporary stack replay",
            ));
        }
        let index = temporary_stack_index(&peaks, machine)?;
        if let Some(effects) = row.effects() {
            let peak = &mut peaks[index].byte_count;
            *peak = (*peak).max(temporary_stack_peak(std::iter::once(effects)));
        }
    }
    if rows.next().is_some() {
        return Err(Error::Mismatch(
            "extra encoding row for temporary stack replay",
        ));
    }
    Ok(peaks)
}

pub(super) fn replayed_temporary_stack_bytes_by_function(
    replay: &crate::FragmentReplay,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let originals = replay.original_encoding().ok_or(Error::Mismatch(
        "original physical instructions were not retained (ReplayUnavailable)",
    ))?;
    let encoding = &originals.encoding;
    temporary_stack_bytes_for_selected_functions(
        originals.physical.functions.iter(),
        encoding.rows(),
        encoding.encoded(),
    )
}

#[cfg(test)]
fn temporary_stack_bytes_for_function(
    machine: MachineId,
    selected: &selected_instructions::SelectedFunctions,
    rows: &[machine_code::SelectedFormEncodingRow],
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<u32, Error> {
    selected.function(machine).ok_or(Error::Mismatch(
        "missing selected function for temporary stack replay",
    ))?;
    let peaks = temporary_stack_bytes_for_selected_functions(selected.iter(), rows, encoded)?;
    Ok(peaks[temporary_stack_index(&peaks, machine)?].byte_count)
}

fn temporary_stack_bytes_for_selected_functions<'function>(
    selected: impl IntoIterator<Item = &'function selected_instructions::SelectedFunction>,
    rows: &[machine_code::SelectedFormEncodingRow],
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let mut encoded_rows = rows.iter();
    let mut peaks = Vec::new();
    let mut identities = std::collections::BTreeSet::new();
    let mut effects = Vec::new();
    for function in selected {
        identities.clear();
        effects.clear();
        for block in &function.blocks {
            for instruction in block.instructions.iter().chain(std::iter::once(
                selected_instructions::terminator_instruction(&block.terminator),
            )) {
                let row = encoded_rows.next().ok_or(Error::Mismatch(
                    "missing encoding row for temporary stack replay",
                ))?;
                if row.instruction != instruction.id || !identities.insert(row.instruction) {
                    return Err(Error::Mismatch(
                        "encoding instruction roster changed for temporary stack replay",
                    ));
                }
                if let Some(footprint) = encoded.footprint(row.footprint) {
                    effects.push(&footprint.encoded);
                }
            }
        }
        peaks.push(FunctionTemporaryStack {
            machine: function.machine,
            byte_count: temporary_stack_peak(effects.iter().copied()),
        });
    }
    if encoded_rows.next().is_some() {
        return Err(Error::Mismatch(
            "extra encoding row for temporary stack replay",
        ));
    }
    ordered_temporary_stack_rows(
        peaks,
        "encoding instruction roster changed for temporary stack replay",
    )
}

fn temporary_stack_peak<'effects>(
    effects: impl Iterator<Item = &'effects selected_instructions::MachineEncodedEffects>,
) -> u32 {
    effects
        .filter_map(|effects| match effects.stack {
            selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 {
                byte_count,
                ..
            } => Some(u32::from(byte_count)),
            _ => None,
        })
        .max()
        .unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::requires_graph_storage_replay;
    use abstract_operations::AbstractOperation;
    use semantic_vocabulary::{OperationId, ValueId};

    #[test]
    fn atomic_storage_requires_retained_graph_replay() {
        use abstract_operations::atomic::AbstractAtomicLocation;
        use abstract_operations::{AbstractAtomicEvent, AtomicResidencyEdge};
        use semantic_vocabulary::PlaceId;

        let operation = AbstractOperation::AtomicEvent {
            psi_operation: OperationId::new(1).unwrap(),
            event: AbstractAtomicEvent::Store {
                location: AbstractAtomicLocation {
                    root: PlaceId::new(1).unwrap(),
                    path: vec![terminal_psi::StructuralPathSegment::Field(
                        terminal_psi::TerminalIdentityIndex(1),
                    )],
                },
                ordering: terminal_psi::MemoryOrdering::NoOrdering,
                value: ValueId::new(1).unwrap(),
            },
            reads_from: None,
            modification_after: Some(AtomicResidencyEdge::InitialResidency),
            resident_obligation: None,
        };
        assert!(requires_graph_storage_replay(&[operation]));
    }

    #[test]
    fn replay_requirement_is_specific_to_primitive_storage_operations() {
        use abstract_operations::AbstractResult;
        use semantic_vocabulary::{
            IntegerSign, IntegerType, PlaceId, ScalarType, StructuralTypeId,
        };
        use terminal_psi::{
            StructuralAccess, StructuralMultiplicity, StructuralOperationResult,
            StructuralParameterDeclaration,
        };

        let operation = OperationId::new(1).unwrap();
        let scalar = AbstractResult {
            value: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        };
        let result = StructuralOperationResult {
            qualification_establishments: Vec::new(),
            place: PlaceId::new(1).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: vec![],
            projected_qualifications: vec![],
            additional_input_qualifications: Vec::new(),
            claims: vec![],
        };
        let existing = [AbstractOperation::BooleanConstant {
            psi_operation: operation,
            result: scalar.value,
            value: true,
        }];
        assert!(!requires_graph_storage_replay(&[]));
        assert!(!requires_graph_storage_replay(&existing));
        for operation in [
            AbstractOperation::WriteOnlyPrimitiveStore {
                psi_operation: operation,
                path: Vec::new(),
                destination: abstract_operations::StructuralScalarStoreDestination::Parameter(
                    StructuralParameterDeclaration {
                        place: result.place,
                        position: 0,
                        structural_type: result.structural_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: StructuralAccess::MutableBorrow,
                        qualifications: vec![],
                        projected_qualifications: vec![],
                        additional_input_qualifications: Vec::new(),
                    },
                ),
                value: scalar,
                range_obligation: None,
            },
            AbstractOperation::EstablishPrimitiveLocal {
                psi_operation: operation,
                result: result.clone(),
                value: scalar,
                range_obligation: None,
            },
            AbstractOperation::PrimitiveLocalStore {
                psi_operation: operation,
                destination: result.place,
                value: scalar,
            },
            AbstractOperation::PrimitiveScalarRead {
                storage_scalar: scalar.scalar_type,
                psi_operation: operation,
                path: Vec::new(),
                result: scalar,
                source: result.place,
            },
        ] {
            assert!(requires_graph_storage_replay(std::slice::from_ref(
                &operation
            )));
            let mut mixed = existing.to_vec();
            mixed.push(operation);
            assert!(requires_graph_storage_replay(&mixed));
        }
    }

    mod temporary_stack {
        use super::super::temporary_stack_bytes_for_function;
        use machine_code::{
            SelectedFormDecodedFootprint, SelectedFormEncodedRowStore, SelectedFormEncodingRow,
            SelectedFormEncodingState, SelectedFormMachineDisposition,
        };
        use selected_instructions::{
            MachineAlternativeFamily, MachineAlternativeKey, MachineEncodedEffects,
            MachineEncodedStackEffect, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
            SelectedFunction, SelectedFunctions, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedTerminator,
        };
        use semantic_vocabulary::{BlockId, EdgeId, MachineId};

        fn instruction(id: u32, kind: SelectedInstructionKind) -> SelectedInstruction {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: register_model::RegisterConstraintKey {
                    family: register_model::RegisterConstraintFamily::Instruction,
                    variant: 0,
                },
                operands: Vec::new(),
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: Default::default(),
            }
        }

        fn function(machine: u64) -> SelectedFunction {
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(machine).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: (vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![instruction(0, SelectedInstructionKind::CopyI64)],
                    terminator: SelectedTerminator::Return {
                        instruction: instruction(1, SelectedInstructionKind::ReturnUnit),
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }])
                .into(),
            }
        }

        fn encoding(peaks: &[u16]) -> (Vec<SelectedFormEncodingRow>, SelectedFormEncodedRowStore) {
            let mut store = SelectedFormEncodedRowStore::new();
            let mut rows = Vec::new();
            for &peak in peaks {
                for id in 0..2 {
                    let mut effects = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
                    if id == 0 && peak != 0 {
                        effects.stack = MachineEncodedStackEffect::TemporaryBytesV1 {
                            stack_pointer: register_model::RegisterViewId(4),
                            byte_count: peak,
                        };
                    }
                    let (code, footprint) = store.intern(
                        &[if id == 0 { 0x90 } else { 0xc3 }],
                        SelectedFormDecodedFootprint {
                            register_reads: Vec::new(),
                            register_writes: Vec::new(),
                            implicit_defs: Vec::new(),
                            implicit_clobbers: Vec::new(),
                            encoded: effects,
                        },
                    );
                    rows.push(SelectedFormEncodingRow {
                        instruction: SelectedInstructionId(id),
                        alternative: MachineAlternativeKey {
                            family: MachineAlternativeFamily::CopyI64,
                            variant: 0,
                        },
                        machine_disposition: SelectedFormMachineDisposition::RetainedV1,
                        state: SelectedFormEncodingState::Encoded,
                        address: None,
                        code,
                        footprint,
                    });
                }
            }
            (rows, store)
        }

        fn assert_function_peaks(order: &[(u64, u16)]) {
            let mut functions = SelectedFunctions::default();
            for &(machine, _) in order {
                functions.push(function(machine));
            }
            let (rows, store) = encoding(&order.iter().map(|&(_, peak)| peak).collect::<Vec<_>>());
            let actual = functions
                .iter()
                .map(|function| {
                    temporary_stack_bytes_for_function(function.machine, &functions, &rows, &store)
                        .unwrap()
                })
                .collect::<Vec<_>>();
            let expected = order
                .iter()
                .map(|&(_, peak)| u32::from(peak))
                .collect::<Vec<_>>();
            assert_eq!(actual, expected);
        }

        #[test]
        fn temporary_stack_keeps_ordinary_and_flags_functions_separate() {
            assert_function_peaks(&[(1, 0), (2, 8)]);
        }

        #[test]
        fn temporary_stack_does_not_import_another_functions_directed_fp_peak() {
            assert_function_peaks(&[(1, 0), (2, 8), (3, 16)]);
        }

        #[test]
        fn temporary_stack_identity_survives_reverse_function_order() {
            assert_function_peaks(&[(3, 16), (2, 8), (1, 0)]);
        }

        #[test]
        fn temporary_stack_rejects_changed_missing_extra_and_duplicate_roster_rows() {
            let mut functions = SelectedFunctions::default();
            functions.push(function(1));
            functions.push(function(2));
            let (rows, store) = encoding(&[0, 8]);
            let check = |rows: &[SelectedFormEncodingRow]| {
                temporary_stack_bytes_for_function(
                    MachineId::new(1).unwrap(),
                    &functions,
                    rows,
                    &store,
                )
            };
            check(&rows).unwrap();
            let mut changed = rows.clone();
            changed[1].instruction = SelectedInstructionId(7);
            assert!(check(&changed).is_err());
            assert!(check(&rows[..3]).is_err());
            changed = rows.clone();
            changed.push(rows[0].clone());
            assert!(check(&changed).is_err());
            let mut duplicate = functions.clone();
            duplicate[0].blocks[0].instructions[0].id = SelectedInstructionId(1);
            changed = rows.clone();
            changed[0].instruction = SelectedInstructionId(1);
            assert!(
                temporary_stack_bytes_for_function(
                    MachineId::new(1).unwrap(),
                    &duplicate,
                    &changed,
                    &store
                )
                .is_err()
            );
            assert!(
                temporary_stack_bytes_for_function(
                    MachineId::new(3).unwrap(),
                    &functions,
                    &rows,
                    &store
                )
                .is_err()
            );
        }

        #[test]
        fn temporary_stack_keeps_tight_under_budget_numeric_controls() {
            let mut functions = SelectedFunctions::default();
            for machine in 1..=3 {
                functions.push(function(machine));
            }
            let (rows, store) = encoding(&[0, 8, 16]);
            for (machine, exact, insufficient) in [(2, 8, 7), (3, 16, 15)] {
                let required = temporary_stack_bytes_for_function(
                    MachineId::new(machine).unwrap(),
                    &functions,
                    &rows,
                    &store,
                )
                .unwrap();
                assert!(required <= exact);
                assert!(required > insufficient);
            }
        }
    }
}
