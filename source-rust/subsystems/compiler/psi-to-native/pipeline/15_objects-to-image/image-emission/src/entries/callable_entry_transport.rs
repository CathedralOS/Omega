mod body_footprint {
    #[cfg(test)]
    use installation_admission::cpu::{
        Error as CpuError, authenticated_callable_cpu_targets, check_mask_operation,
    };
    use installation_admission::cpu::{Footprint, callable_cpu_targets, is_call};

    use calling_conventions::{
        MachineState, MachineStateSet, Preemption, RegisterSet, StateEffectsEvidence,
    };
    use machine_code::{
        ResolvedBranchEvidence, SelectedFormInternalMachineFixupKind,
        placed_body::PlacedInstructionEffects,
    };
    use register_model::RegisterUnitKind;
    use selected_instructions::{MachineAlternativeFamily, SelectedInstructionId};

    use crate::{FunctionFragmentObjectArtifactError as Error, ObjectArtifact};
    use semantic_vocabulary::MachineId;

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct NativeBodyCpuState(installation_admission::cpu::BodyCpuEffects);

    impl NativeBodyCpuState {
        pub fn observations(&self) -> &installation_admission::cpu::BodyCpuEffects {
            &self.0
        }

        pub fn effects(&self) -> &StateEffectsEvidence {
            self.0.effects()
        }
        pub fn generated_effects(&self) -> &StateEffectsEvidence {
            self.0.generated_effects()
        }
        pub fn floating_control(&self) -> bool {
            self.0.floating_control()
        }
        pub fn require_without_floating_state(&self) -> Result<(), Error> {
            self.0.require_without_floating_state().map_err(Into::into)
        }
        pub(super) fn into_effects(self) -> StateEffectsEvidence {
            self.0.into_effects()
        }
    }

    pub(super) fn collect(
        body: &ObjectArtifact,
        preemption: Preemption,
    ) -> Result<NativeBodyCpuState, Error> {
        collect_from(body, body.entry, preemption)
    }

    pub(super) fn collect_from(
        body: &ObjectArtifact,
        entry: MachineId,
        preemption: Preemption,
    ) -> Result<NativeBodyCpuState, Error> {
        let source = body.emission_input.readback();
        let callable_invocations = crate::callable_calls::prepare_with(
            body.call_origins(),
            &body.physical_facts().contracts,
            entry,
        )
        .map_err(|reason| Error::PhysicalEntry(diagnostics::Diagnostic::error(reason)))?;
        let model = source.physical().model();
        let origins = &body.emission_input.emission_facts().physical.cpu;
        let encoded_rows = index_encoded_rows(
            origins.instruction_roster.iter().copied(),
            &source.instruction_effects,
        )?;
        let call_effects = direct_call_effects(body.target.architecture)?;
        let mut footprint = Footprint::default();
        let mut generated_effects = StateEffectsEvidence::new(
            RegisterSet::default(),
            RegisterSet::default(),
            MachineStateSet::empty(),
            MachineStateSet::empty(),
        );
        let mut visited = arena::IdSet::<MachineId>::default();
        let mut pending = vec![entry];
        pending.extend(callable_invocations.roots.iter().copied());
        let mut frame_floating_control = false;
        let mut opaque_control = false;
        while let Some(machine) = pending.pop() {
            if !visited.insert(machine) {
                continue;
            }
            let function = source
                .layout
                .function(machine)
                .ok_or(Error::Mismatch("interrupt callee lacks final native body"))?;
            let origin = origins.function(machine).ok_or(Error::Mismatch(
                "interrupt callee lacks physical CPU origins",
            ))?;
            let protocols = &source.protocol;
            let frame = protocols
                .functions
                .iter()
                .find(|frame| frame.machine == machine)
                .ok_or(Error::Mismatch(
                    "entry callee lacks its actual frame protocol",
                ))?;
            let frame_layout = source
                .frame
                .functions
                .iter()
                .find(|frame| frame.machine == machine)
                .ok_or(Error::Mismatch(
                    "entry callee lacks its actual frame layout",
                ))?;
            for restore in &frame_layout.unwind.restores {
                let view = model
                    .view(restore.view)
                    .ok_or(Error::Mismatch("entry frame names unknown register view"))?;
                for unit in view.units.iter().chain(&view.write_units) {
                    let unit = model
                        .unit(*unit)
                        .ok_or(Error::Mismatch("entry frame names unknown register unit"))?;
                    frame_floating_control |= unit.kind == RegisterUnitKind::FloatingControl;
                }
            }
            for span in [frame.prologue, frame.epilogue] {
                let bytes = span.bytes(&protocols.bytes).ok_or(Error::Mismatch(
                    "entry frame protocol has a stale byte span",
                ))?;
                let decoded = match body.target.architecture {
                    target::Architecture::X86_64 => target_x86_64::decode_x86_64_generated_entry(bytes, None),
                    target::Architecture::Aarch64 => target_aarch64::decode_aarch64_generated_entry(bytes, None),
                }.map_err(|reason| Error::NativeEntryBridge(physical_recipes::native_entry_bridge::NativeEntryBridgeError::GeneratedEntryEffects(reason)))?;
                generated_effects = generated_effects.compose(&decoded.effects);
            }
            if preemption == Preemption::Masked && !origin.unmasks_interrupts.is_empty() {
                return Err(Error::Unsupported(
                    "masked interrupt handler can enable nested interrupts",
                ));
            }
            for row in function.blocks.iter().flat_map(|block| &block.instructions) {
                if let Some(fixup) = row.internal_machine_fixup() {
                    if !matches!((body.target.architecture, fixup.kind),
                        (target::Architecture::X86_64, SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1)
                        | (target::Architecture::Aarch64, SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1)) {
                        return Err(Error::Unsupported("entry internal call has another target transport"));
                    }
                    generated_effects = generated_effects.compose(&call_effects);
                    pending.push(fixup.callee);
                    continue;
                }
                if let Some(branch) = &row.branch {
                    let effects = match branch.as_ref() {
                        ResolvedBranchEvidence::Conditional(branch) => {
                            for view in &branch.decoded_register_reads {
                                footprint.read_view(model, *view)?;
                            }
                            &branch.decoded_effects
                        }
                        ResolvedBranchEvidence::Jump(branch) => &branch.decoded_effects,
                    };
                    footprint.effects(model, effects)?;
                    continue;
                }
                let encoded = encoded_row(&encoded_rows, machine, row.instruction)
                    .and_then(PlacedInstructionEffects::footprint)
                    .ok_or(Error::Mismatch(
                        "interrupt instruction lacks retained encoded effects",
                    ))?;
                if is_call(encoded.encoded.control) {
                    let mut targets = origin
                        .indirect_calls
                        .iter()
                        .filter(|(instruction, _)| *instruction == row.instruction);
                    let target = targets.next().map(|(_, target)| *target);
                    if targets.next().is_some() {
                        return Err(Error::Mismatch("native call has ambiguous physical source"));
                    }
                    if matches!(
                        target,
                        Some(selected_instructions::SelectedCallTarget::Callable { .. })
                    ) {
                        let calls =
                            body.call_origins()
                                .function(machine)
                                .ok_or(Error::Mismatch(
                                    "callable CPU footprint lost its physical caller",
                                ))?;
                        let mut matching = calls
                            .calls
                            .iter()
                            .filter(|call| call.instruction == row.instruction);
                        let call = matching.next().ok_or(Error::Mismatch(
                            "callable CPU footprint lost its selected call contract",
                        ))?;
                        if matching.next().is_some()
                            || call
                                .occurrence
                                .as_ref()
                                .is_none_or(|occurrence| occurrence.target != target)
                        {
                            return Err(Error::Mismatch(
                                "callable CPU footprint lost its selected call contract",
                            ));
                        }
                        if let Some(callees) = callable_cpu_targets(
                            &body.physical_facts().contracts,
                            callable_invocations,
                            machine,
                            call.owner,
                            call.call.target,
                        )? {
                            pending.extend(callees.iter().copied());
                        }
                        footprint.decoded(model, encoded)?;
                        continue;
                    }
                    let plans = body.foreign_call_plans();
                    let mut calls = plans.calls.iter().filter(|call| {
                        call.machine == machine && call.record.instruction == row.instruction
                    });
                    let call = &calls
                        .next()
                        .ok_or(Error::Unsupported(
                            "interrupt indirect call lacks admitted provider state",
                        ))?
                        .record;
                    if calls.next().is_some() {
                        return Err(Error::Mismatch(
                            "interrupt indirect call has ambiguous physical source",
                        ));
                    }
                    if !call.call.callbacks.is_empty() {
                        return Err(Error::Unsupported(
                            "interrupt provider callback closure has no retained state footprint",
                        ));
                    }
                    if preemption == Preemption::Masked
                        && call.call.binding.boundary_entry_plan.state.preemption
                            != Preemption::Masked
                    {
                        return Err(Error::Unsupported(
                            "opaque interrupt callee does not promise masked execution",
                        ));
                    }
                    let ceiling = call
                        .call
                        .binding
                        .boundary_entry_plan
                        .state
                        .permitted_transitive_use;
                    opaque_control |= !ceiling
                        .intersection(MachineStateSet::new([
                            MachineState::ControlState,
                            MachineState::ExtendedState,
                        ]))
                        .is_empty();
                    footprint.add_states(ceiling, ceiling);
                }
                footprint.decoded(model, encoded)?;
                match row.alternative.family {
                    MachineAlternativeFamily::CodeSegmentReload
                    | MachineAlternativeFamily::DataSegmentReload => {
                        footprint.state(MachineState::ControlState);
                        footprint.state(MachineState::SegmentState);
                        footprint.clobber(MachineState::SegmentState);
                    }
                    MachineAlternativeFamily::SegmentSelectorRead => {
                        footprint.state(MachineState::SegmentState);
                    }
                    MachineAlternativeFamily::ControlRegisterRead
                    | MachineAlternativeFamily::GlobalDescriptorTableLoad
                    | MachineAlternativeFamily::GlobalDescriptorTableStore
                    | MachineAlternativeFamily::TaskRegisterActivate
                    | MachineAlternativeFamily::InstalledInterruptCpuCheck
                    | MachineAlternativeFamily::InstalledInterruptTaskCommit
                    | MachineAlternativeFamily::InstalledInterruptTablePublication
                    | MachineAlternativeFamily::TaskRegisterRead
                    | MachineAlternativeFamily::ControlRegisterWrite => {
                        footprint.state(MachineState::ControlState);
                        if matches!(
                            row.alternative.family,
                            MachineAlternativeFamily::GlobalDescriptorTableLoad
                                | MachineAlternativeFamily::TaskRegisterActivate
                                | MachineAlternativeFamily::InstalledInterruptTaskCommit
                                | MachineAlternativeFamily::InstalledInterruptTablePublication
                                | MachineAlternativeFamily::ControlRegisterWrite
                        ) {
                            footprint.clobber(MachineState::ControlState);
                        }
                    }
                    MachineAlternativeFamily::ModelSpecificRead
                    | MachineAlternativeFamily::ModelSpecificWrite => {
                        if body.target.architecture != target::Architecture::X86_64 {
                            return Err(Error::Unsupported(
                                "MSR architectural state requires x86-64",
                            ));
                        }
                        let access = if row.alternative.family
                            == MachineAlternativeFamily::ModelSpecificRead
                        {
                            machine_code::cpu_origins::ModelSpecificAccess::Read
                        } else {
                            machine_code::cpu_origins::ModelSpecificAccess::Write
                        };
                        let mut registers = origin
                            .model_specific_registers
                            .iter()
                            .filter(|query| query.instruction == row.instruction);
                        let query = registers.next().ok_or(Error::Mismatch(
                            "MSR row has no function-local physical source",
                        ))?;
                        if registers.next().is_some() || query.access != access {
                            return Err(Error::Mismatch("MSR row and selected operation disagree"));
                        }
                        let expected = match access {
                            machine_code::cpu_origins::ModelSpecificAccess::Read => {
                                selected_instructions::RegisterOperation::ModelSpecificRead
                            }
                            machine_code::cpu_origins::ModelSpecificAccess::Write => {
                                selected_instructions::RegisterOperation::ModelSpecificWrite
                            }
                        };
                        let selector = query
                            .selector
                            .as_ref()
                            .map_err(|detail| Error::PhysicalSourceObservation(detail.clone()))?
                            .and_then(|value| u32::try_from(value).ok());
                        let architectural =
                            target_x86_64::x86_64_model_specific_register_state(expected, selector)
                                .map_err(Error::Unsupported)?;
                        footprint.add_states(
                            architectural.machine_state(),
                            architectural.clobbered_state(),
                        );
                    }
                    _ => {}
                }
            }
        }
        let effects = footprint.finish(model)?.with_generated_effects(
            generated_effects,
            frame_floating_control,
            opaque_control,
        );
        Ok(NativeBodyCpuState(effects))
    }

    fn index_encoded_rows(
        owners: impl IntoIterator<Item = (MachineId, SelectedInstructionId)>,
        rows: &[PlacedInstructionEffects],
    ) -> Result<Vec<&PlacedInstructionEffects>, Error> {
        let mut encoded = rows.iter();
        let mut indexed = Vec::with_capacity(rows.len());
        for owner in owners {
            let row = encoded.next().ok_or(Error::Mismatch(
                "interrupt encoding omits a physical instruction",
            ))?;
            if (row.machine, row.instruction) != owner {
                return Err(Error::Mismatch(
                    "interrupt encoding differs from physical instruction order",
                ));
            }
            indexed.push(row);
        }
        if encoded.next().is_some() {
            return Err(Error::Mismatch(
                "interrupt encoding has an unowned physical instruction",
            ));
        }
        indexed.sort_unstable_by_key(|row| (row.machine, row.instruction));
        if indexed.windows(2).any(|pair| {
            pair[0].machine == pair[1].machine && pair[0].instruction == pair[1].instruction
        }) {
            return Err(Error::Mismatch(
                "interrupt function repeats a physical instruction identity",
            ));
        }
        Ok(indexed)
    }

    fn encoded_row<'a>(
        rows: &[&'a PlacedInstructionEffects],
        machine: MachineId,
        instruction: SelectedInstructionId,
    ) -> Option<&'a PlacedInstructionEffects> {
        rows.binary_search_by_key(&(machine, instruction), |row| {
            (row.machine, row.instruction)
        })
        .ok()
        .map(|position| rows[position])
    }

    fn direct_call_effects(
        architecture: target::Architecture,
    ) -> Result<StateEffectsEvidence, Error> {
        let decoded = match architecture {
            target::Architecture::X86_64 => target_x86_64::decode_x86_64_generated_entry(
                &target_x86_64::ORDINARY_DIRECT_CALL_BYTES,
                Some(1),
            ),
            target::Architecture::Aarch64 => target_aarch64::decode_aarch64_generated_entry(
                &target_aarch64::ORDINARY_DIRECT_CALL_BYTES,
                Some(0),
            ),
        }
        .map_err(|reason| {
            Error::NativeEntryBridge(
                physical_recipes::native_entry_bridge::NativeEntryBridgeError::GeneratedEntryEffects(
                    reason,
                ),
            )
        })?;
        Ok(decoded.effects)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use calling_conventions::MachineRegister;
        use machine_code::SelectedFormDecodedFootprint;
        use register_model::RegisterUnitId;
        use selected_instructions::MachineEncodedEffects;

        #[test]
        fn callable_cpu_targets_need_the_exact_source_occurrence_and_resolved_context() {
            use semantic_vocabulary::{
                BlockId, CallableContractId, CallableInvocationSite, InvocationSite,
                MachineDescriptorId, OperationId, ValueId,
            };
            use terminal_semantics::callable_values::{
                CallableInvocation, CallableInvocationTarget, CallableValuePossibilities,
                ReachableCallableInvocation, ReachableCallableInvocations, ReachedCallableTarget,
            };
            let machine = MachineId::new(1).unwrap();
            let target = MachineId::new(2).unwrap();
            let operation = OperationId::new(3).unwrap();
            let callee = ValueId::new(4).unwrap();
            let contract = CallableContractId::new(5).unwrap();
            let body = target_vocabulary::NativeFunctionPublication {
                machine,
                operation_count: 1,
                sites: vec![(
                    target_vocabulary::publication::PsiProvenance::Operation(operation),
                    0,
                )],
                byte_literals: Vec::new(),
                call_targets: vec![(
                    operation,
                    target_vocabulary::NativeCallTarget::Callable { callee, contract },
                )],
            };
            let context = ReachableCallableInvocations {
                roots: vec![machine],
                reached_machines: vec![machine, target],
                inputs: Vec::new(),
                invocations: vec![ReachableCallableInvocation {
                    caller: machine,
                    invocation: CallableInvocation {
                        site: CallableInvocationSite::Invocation(InvocationSite::Operation(
                            operation,
                        )),
                        operation: Some(operation),
                        boundary: None,
                        position: (BlockId::new(1).unwrap(), 0),
                        successor: None,
                        target: CallableInvocationTarget::Value(callee, contract),
                        scalar_arguments: Vec::new(),
                        structural_arguments: Vec::new(),
                        structural_actual_types: Vec::new(),
                    },
                    target: ReachedCallableTarget::Callable(CallableValuePossibilities {
                        descriptors: vec![MachineDescriptorId::new(1).unwrap()],
                        inputs: Vec::new(),
                        unresolved_ceilings: Vec::new(),
                    }),
                    selected_machines: vec![target],
                }],
            };
            let query = |body: &_, context: &ReachableCallableInvocations| {
                authenticated_callable_cpu_targets(
                    body, context, machine, operation, callee, contract,
                )
                .map(|targets| targets.map(<[MachineId]>::to_vec))
            };
            assert_eq!(query(&body, &context).unwrap(), Some(vec![target]));
            let mut foreign = body.clone();
            foreign.call_targets[0].1 = target_vocabulary::NativeCallTarget::Callable {
                callee: ValueId::new(6).unwrap(),
                contract,
            };
            assert!(matches!(
                query(&foreign, &context),
                Err(CpuError::Mismatch(
                    "callable CPU footprint changed its evaluated source callee"
                ))
            ));
            foreign.call_targets.clear();
            assert!(query(&foreign, &context).is_err());
            let mut unresolved = context.clone();
            let ReachedCallableTarget::Callable(values) = &mut unresolved.invocations[0].target
            else {
                panic!("the test uses callable values")
            };
            values.unresolved_ceilings.push(contract);
            assert!(matches!(
                query(&body, &unresolved),
                Err(CpuError::Unsupported(
                    "callable CPU footprint has unresolved code and no admitted physical state ceiling"
                ))
            ));
            let mut unreachable = context.clone();
            unreachable.invocations.clear();
            assert_eq!(query(&body, &unreachable).unwrap(), None);
            unreachable.reached_machines.clear();
            assert!(matches!(
                query(&body, &unreachable),
                Err(CpuError::Unsupported(
                    "callable CPU footprint lacks an admitted invocation context for its native caller"
                ))
            ));
            let mut foreign = context;
            foreign.invocations[0].invocation.target =
                CallableInvocationTarget::Value(ValueId::new(6).unwrap(), contract);
            assert!(matches!(
                query(&body, &foreign),
                Err(CpuError::Mismatch(
                    "callable CPU footprint changed its retained invocation"
                ))
            ));
        }

        #[test]
        fn masked_handlers_cannot_enable_interrupts_or_restore_unknown_flags() {
            use terminal_psi::{InterruptControlKind, RegisterOperation, SystemRegister};
            assert!(
                check_mask_operation(
                    Preemption::Masked,
                    RegisterOperation::InterruptControl(InterruptControlKind::Disable)
                )
                .is_ok()
            );
            assert!(
                check_mask_operation(
                    Preemption::Masked,
                    RegisterOperation::SystemRead(SystemRegister::Rflags)
                )
                .is_ok()
            );
            assert!(
                check_mask_operation(
                    Preemption::Masked,
                    RegisterOperation::InterruptControl(InterruptControlKind::Enable)
                )
                .is_err()
            );
            assert!(
                check_mask_operation(
                    Preemption::Masked,
                    RegisterOperation::SystemWrite(SystemRegister::Rflags)
                )
                .is_err()
            );
        }

        #[test]
        fn checked_call_transport_does_not_invent_vector_writes() {
            let model = target_x86_64::x86_64_physical_register_model_ref();
            let mut footprint = Footprint::default();
            footprint
                .view(model, model.view_named("eax").unwrap().id)
                .unwrap();
            let result = footprint
                .finish(model)
                .unwrap()
                .into_effects()
                .compose(&direct_call_effects(target::Architecture::X86_64).unwrap());
            assert!(result.registers().contains(MachineRegister::X86Rax));
            assert!(result.registers().contains(MachineRegister::X86Rsp));
            assert!(
                !result
                    .machine_state()
                    .contains_all(MachineStateSet::new([MachineState::VectorRegisters]))
            );
            assert!(result.machine_state().contains_all(MachineStateSet::new([
                MachineState::InstructionPointer,
                MachineState::StackPointer
            ])));
        }

        #[test]
        fn vector_flags_and_unknown_units_remain_visible() {
            let model = target_x86_64::x86_64_physical_register_model_ref();
            let mut footprint = Footprint::default();
            footprint
                .view(model, model.view_named("xmm3").unwrap().id)
                .unwrap();
            for unit in &model.view_named("rflags").unwrap().write_units {
                footprint.write_unit(*unit);
            }
            let result = footprint
                .finish(model)
                .unwrap()
                .into_effects()
                .compose(&direct_call_effects(target::Architecture::X86_64).unwrap());
            assert!(result.registers().contains(MachineRegister::X86Xmm(3)));
            assert!(result.machine_state().contains_all(MachineStateSet::new([
                MachineState::VectorRegisters,
                MachineState::Flags
            ])));
            let mut invalid = Footprint::default();
            invalid.write_unit(RegisterUnitId(u16::MAX));
            assert!(invalid.finish(model).is_err());
        }

        #[test]
        fn read_only_vector_use_is_not_reported_as_a_register_write() {
            let model = target_x86_64::x86_64_physical_register_model_ref();
            let mut footprint = Footprint::default();
            footprint
                .read_view(model, model.view_named("xmm5").unwrap().id)
                .unwrap();
            let result = footprint.finish(model).unwrap().into_effects();
            assert!(
                result
                    .machine_state()
                    .contains_all(MachineStateSet::new([MachineState::VectorRegisters]))
            );
            assert!(!result.registers().contains(MachineRegister::X86Xmm(5)));
            assert!(result.registers_read().contains(MachineRegister::X86Xmm(5)));
            assert!(result.clobbered_state().is_empty());
        }

        #[test]
        fn repeated_instruction_numbers_keep_each_functions_own_effects() {
            use machine_code::{
                SelectedFormEncodedRowStore, SelectedFormEncodingRow, SelectedFormEncodingState,
                SelectedFormMachineDisposition,
            };
            use selected_instructions::MachineAlternativeKey;
            let model = target_x86_64::x86_64_physical_register_model_ref();
            let mut store = SelectedFormEncodedRowStore::new();
            let mut make_row = |instruction, view: Option<&str>| {
                let writes = view
                    .into_iter()
                    .map(|name| model.view_named(name).unwrap().id)
                    .collect();
                let (code, footprint) = store.intern(
                    &[],
                    SelectedFormDecodedFootprint {
                        register_reads: vec![],
                        register_writes: writes,
                        implicit_defs: vec![],
                        implicit_clobbers: vec![],
                        encoded: MachineEncodedEffects::fallthrough_v1(vec![], vec![]),
                    },
                );
                SelectedFormEncodingRow {
                    instruction: SelectedInstructionId(instruction),
                    alternative: MachineAlternativeKey {
                        family: MachineAlternativeFamily::CopyI64,
                        variant: 0,
                    },
                    machine_disposition: SelectedFormMachineDisposition::RetainedV1,
                    state: SelectedFormEncodingState::Encoded,
                    address: None,
                    code,
                    footprint,
                }
            };
            let rows = [
                make_row(0, Some("eax")),
                make_row(1, None),
                make_row(0, Some("xmm3")),
                make_row(1, None),
            ];
            let first = MachineId::new(10).unwrap();
            let second = MachineId::new(20).unwrap();
            let owners = [
                (first, SelectedInstructionId(0)),
                (first, SelectedInstructionId(1)),
                (second, SelectedInstructionId(0)),
                (second, SelectedInstructionId(1)),
            ];
            let rows = owners
                .iter()
                .zip(&rows)
                .map(|(&(machine, _), row)| {
                    PlacedInstructionEffects::from_footprint(
                        machine,
                        row.instruction,
                        &store,
                        row.footprint,
                    )
                })
                .collect::<Vec<_>>();
            let indexed = index_encoded_rows(owners, &rows).unwrap();
            let mut scalar = Footprint::default();
            scalar
                .decoded(
                    model,
                    encoded_row(&indexed, first, SelectedInstructionId(0))
                        .unwrap()
                        .footprint()
                        .unwrap(),
                )
                .unwrap();
            let scalar = scalar.finish(model).unwrap().into_effects();
            assert!(scalar.registers().contains(MachineRegister::X86Rax));
            assert!(
                !scalar
                    .machine_state()
                    .contains_all(MachineStateSet::new([MachineState::VectorRegisters]))
            );
            let mut vector = Footprint::default();
            vector
                .decoded(
                    model,
                    encoded_row(&indexed, second, SelectedInstructionId(0))
                        .unwrap()
                        .footprint()
                        .unwrap(),
                )
                .unwrap();
            assert!(
                vector
                    .finish(model)
                    .unwrap()
                    .into_effects()
                    .registers()
                    .contains(MachineRegister::X86Xmm(3))
            );
            assert!(index_encoded_rows([owners[0], owners[2], owners[3]], &rows).is_err());
            assert!(index_encoded_rows(owners, &rows[..3]).is_err());
            assert!(index_encoded_rows(owners[..3].iter().copied(), &rows).is_err());
            assert!(
                index_encoded_rows([owners[0], owners[1], owners[0], owners[1]], &rows).is_err()
            );
            assert!(encoded_row(&indexed, first, SelectedInstructionId(2)).is_none());
            assert!(
                encoded_row(
                    &indexed,
                    MachineId::new(21).unwrap(),
                    SelectedInstructionId(0)
                )
                .is_none()
            );
        }
    }
}

pub use body_footprint::NativeBodyCpuState;

use std::sync::Arc;

use crate::{FunctionFragmentObjectArtifactError as Error, ObjectArtifact, PrivateFunctionObject};
use calling_conventions::BoundaryEntryPlan;
use function_identity::MachineFunctionIdentity;
use physical_recipes::native_entry_bridge::{
    InstalledInterruptEntryPlan, NativeEntryBridgeRequest,
};

pub fn observe_native_body_cpu_state(
    body: &ObjectArtifact,
    preemption: calling_conventions::Preemption,
) -> Result<NativeBodyCpuState, Error> {
    body_footprint::collect(
        body.composition_source.as_deref().unwrap_or(body),
        preemption,
    )
}

pub fn observe_native_function_cpu_state(
    body: &ObjectArtifact,
    entry: semantic_vocabulary::MachineId,
    preemption: calling_conventions::Preemption,
) -> Result<NativeBodyCpuState, Error> {
    body_footprint::collect_from(
        body.composition_source.as_deref().unwrap_or(body),
        entry,
        preemption,
    )
}

pub fn observe_native_constant_operand(
    body: &ObjectArtifact,
    machine: semantic_vocabulary::MachineId,
    instruction: selected_instructions::SelectedInstructionId,
    operand: u16,
) -> Result<Option<u64>, Error> {
    let body = body.composition_source.as_deref().unwrap_or(body);
    let replay = body.fragment_replay.as_ref().ok_or(Error::Mismatch(
        "constant operand requires retained native source",
    ))?;
    crate::function_fragments::selected_constant_operand(replay, machine, instruction, operand)
}

pub type CallableEntryTransport = published_object::CallableEntryTransport;
pub type EncodedPrivateEntry = published_object::PrivateEntryObject;
use physical_recipes::callable_entry::{identity_transport, native_entry_request_from_abi};
pub(crate) fn validate_callable_transport(
    body: &ObjectArtifact,
    transport: &CallableEntryTransport,
) -> Result<(), Error> {
    if transport.context().psi != body.psi() || transport.context().entry != body.entry() {
        return Err(Error::Mismatch(
            "callable entry transport belongs to another body, ABI or state promise",
        ));
    }
    check_entry_contract(
        body,
        &transport.context().inbound,
        &transport.context().ordinals,
        None,
        transport.bridge(),
        &transport.context().effects,
    )
}

pub fn bind_private_function_entry(
    encoded: EncodedPrivateEntry,
    body: Arc<ObjectArtifact>,
) -> Result<PrivateFunctionObject, Error> {
    let (identity, transport) = encoded.into_parts();
    let (context, bridge) = transport.into_parts();
    if body.psi() != context.psi || body.entry() != context.entry {
        return Err(Error::Mismatch(
            "private entry plan belongs to another body",
        ));
    }
    Ok(PrivateFunctionObject {
        identity,
        body,
        entry_bridge: bridge,
        entry_effects: context.effects,
        inbound: context.inbound,
        inbound_ordinals: context.ordinals,
    })
}

fn check_entry_contract(
    body: &ObjectArtifact,
    inbound: &BoundaryEntryPlan,
    ordinals: &[u32],
    installed: Option<(MachineFunctionIdentity, InstalledInterruptEntryPlan)>,
    bridge: Option<&crate::NativeEntryBridge>,
    effects: &calling_conventions::StateEffectsEvidence,
) -> Result<(), Error> {
    if let Some((identity, _)) = installed {
        let execution = body.installed_entry_execution().ok_or(Error::Mismatch(
            "installed private entry has no retained execution domain",
        ))?;
        if execution.entry().callback_function != identity
            || execution.entry().entry().inbound() != inbound
            || execution.entry().entry().inbound_ordinals() != ordinals
        {
            return Err(Error::Mismatch(
                "installed private entry changed its execution domain",
            ));
        }
    } else if body.installed_entry_execution().is_some() {
        return Err(Error::Mismatch(
            "a privileged installed body cannot become an ordinary callable entry",
        ));
    }
    let request = native_entry_request(body, inbound, ordinals)?;
    let needs_bridge = installed.is_some() || !identity_transport(&request);
    match bridge {
        Some(bridge)
            if needs_bridge
                && bridge.request() == &request
                && bridge.installed_interrupt() == installed.map(|(_, plan)| plan)
                && bridge.complete_effects() == effects =>
        {
            crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bridge.bytes())
                .map_err(Error::NativeEntryBridge)
        }
        None if !needs_bridge
            && &request
                .checked_complete_effects(&calling_conventions::StateEffectsEvidence::empty())
                .map_err(Error::NativeEntryBridge)?
                == effects =>
        {
            Ok(())
        }
        _ => Err(Error::Mismatch(
            "callable entry transport belongs to another body, ABI or state promise",
        )),
    }
}

pub(crate) fn native_entry_request(
    body: &ObjectArtifact,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: &[u32],
) -> Result<NativeEntryBridgeRequest, Error> {
    let abi = body
        .physical_facts()
        .contracts
        .function_abi(body.entry)
        .ok_or(Error::Mismatch("callable body entry plan missing"))?;
    native_entry_request_from_abi(
        body.target,
        abi,
        body_footprint::collect(body, inbound.state.preemption)?.into_effects(),
        inbound,
        inbound_ordinals,
    )
    .map_err(|error| match error {
        physical_recipes::callable_entry::EntryRequestError::Mismatch(reason) => {
            Error::Mismatch(reason)
        }
        physical_recipes::callable_entry::EntryRequestError::Unsupported(reason) => {
            Error::Unsupported(reason)
        }
        physical_recipes::callable_entry::EntryRequestError::Overflow => Error::Overflow,
    })
}

pub(crate) fn validate_entry_transport(
    private: &crate::ObjectCompilerPrivateFunction,
) -> Result<(), Error> {
    let installed = private
        .entry_bridge
        .as_ref()
        .and_then(|bridge| bridge.installed_interrupt());
    check_entry_contract(
        &private.body,
        &private.inbound,
        &private.inbound_ordinals,
        installed.map(|plan| (private.identity, plan)),
        private.entry_bridge.as_ref(),
        &private.entry_effects,
    )
}
