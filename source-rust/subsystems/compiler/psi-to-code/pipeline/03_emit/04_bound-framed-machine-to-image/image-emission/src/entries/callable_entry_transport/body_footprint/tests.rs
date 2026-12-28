// Unit tests for `body_footprint`: callable target authentication, masked-interrupt checks,
// vector/flags register accounting, encoded-row indexing, and lookup helpers.

use super::*;
use calling_conventions::MachineRegister;
use machine_code::SelectedFormDecodedFootprint;
use register_model::RegisterUnitId;
use selected_instructions::MachineEncodedEffects;

#[test]
fn callable_cpu_targets_need_the_exact_source_occurrence_and_resolved_context() {
    use semantic_vocabulary::{
        BlockId, CallableContractId, CallableInvocationSite, InvocationSite, MachineDescriptorId,
        OperationId, ValueId,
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
                site: CallableInvocationSite::Invocation(InvocationSite::Operation(operation)),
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
        authenticated_callable_cpu_targets(body, context, machine, operation, callee, contract)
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
    let ReachedCallableTarget::Callable(values) = &mut unresolved.invocations[0].target else {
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
    assert!(
        check_mask_operation(
            Preemption::Masked,
            RegisterOperation::PrivilegeExit(terminal_psi::PrivilegeExitKind::InterruptReturn)
        )
        .is_err()
    );
    assert!(
        check_mask_operation(
            Preemption::Masked,
            RegisterOperation::PrivilegeExit(terminal_psi::PrivilegeExitKind::SystemReturn)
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
            address: Default::default(),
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
    let footprints = store.snapshot_footprints();
    let entries: Vec<machine_code::placed_body::PlacedInstructionEffectEntry> = owners
        .iter()
        .zip(&rows)
        .map(
            |(&(machine, _), row)| machine_code::placed_body::PlacedInstructionEffectEntry {
                machine,
                instruction: row.instruction,
                footprint_handle: row.footprint,
            },
        )
        .collect();
    let table = machine_code::placed_body::PlacedInstructionEffectsTable::from_parts(
        std::sync::Arc::clone(&footprints),
        entries.as_slice().into(),
    );
    let short_table = machine_code::placed_body::PlacedInstructionEffectsTable::from_parts(
        footprints,
        entries[..3].into(),
    );
    let indexed = index_encoded_rows(owners, &table).unwrap();
    let mut scalar = Footprint::default();
    scalar
        .decoded(
            model,
            MachineAlternativeFamily::CopyI64,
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
            MachineAlternativeFamily::CopyI64,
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
    assert!(index_encoded_rows([owners[0], owners[2], owners[3]], &table).is_err());
    assert!(index_encoded_rows(owners, &short_table).is_err());
    assert!(index_encoded_rows(owners[..3].iter().copied(), &table).is_err());
    assert!(index_encoded_rows([owners[0], owners[1], owners[0], owners[1]], &table).is_err());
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

#[test]
fn x86_64_ymm_upper_lane_clobbers_map_to_vector_calling_identity() {
    use calling_conventions::{
        CallSignature, CallingPolicy, evaluate_ordinary_boundary_entry_plan,
    };
    let model = target_x86_64::x86_64_physical_register_model_ref();
    let mut footprint = Footprint::default();
    for unit in target_x86_64::register_model::ymm_high_units() {
        footprint.write_unit(unit);
    }
    let body = footprint.finish(model).unwrap();
    assert!(body.require_without_floating_state().is_err());

    let effects = body.into_effects();
    assert!(
        effects
            .machine_state()
            .contains_all(MachineStateSet::new([MachineState::VectorRegisters]))
    );
    assert!(
        effects
            .clobbered_state()
            .contains_all(MachineStateSet::new([MachineState::VectorRegisters]))
    );
    for index in 0..16 {
        assert!(effects.registers().contains(MachineRegister::X86Xmm(index)));
    }

    let plan = evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature::default(),
    )
    .unwrap();
    assert!(effects.validate(&plan.plan().state).is_ok());
}

#[test]
fn find_machine_entry_handles_direct_slot_sorted_and_unsorted_tables() {
    let machine_id = |id: u64| MachineId::new(id).unwrap();
    let dense = [
        (machine_id(1), 10u32),
        (machine_id(2), 20),
        (machine_id(3), 30),
    ];
    assert_eq!(
        find_machine_entry(&dense, true, machine_id(2), |row| row.0),
        Some(&(machine_id(2), 20))
    );
    assert_eq!(
        find_machine_entry(&dense, true, machine_id(4), |row| row.0),
        None
    );

    let sparse_sorted = [
        (machine_id(2), 20u32),
        (machine_id(5), 50),
        (machine_id(5), 51),
        (machine_id(9), 90),
    ];
    assert_eq!(
        find_machine_entry(&sparse_sorted, true, machine_id(5), |row| row.0),
        Some(&(machine_id(5), 50))
    );
    assert_eq!(
        find_machine_entry(&sparse_sorted, true, machine_id(9), |row| row.0),
        Some(&(machine_id(9), 90))
    );
    assert_eq!(
        find_machine_entry(&sparse_sorted, true, machine_id(7), |row| row.0),
        None
    );

    let unsorted = [
        (machine_id(9), 90u32),
        (machine_id(2), 20),
        (machine_id(5), 50),
    ];
    assert_eq!(
        find_machine_entry(&unsorted, false, machine_id(5), |row| row.0),
        Some(&(machine_id(5), 50))
    );
    assert_eq!(
        find_machine_entry(&unsorted, false, machine_id(3), |row| row.0),
        None
    );
}

#[test]
fn unique_key_lookup_handles_small_direct_sorted_and_unsorted_index_modes() {
    let machine_id = |id: u64| MachineId::new(id).unwrap();
    let key = |row: &(MachineId, SelectedInstructionId, u32)| (row.0, row.1);

    let small = [
        (machine_id(2), SelectedInstructionId(4), 10u32),
        (machine_id(1), SelectedInstructionId(2), 20),
        (machine_id(2), SelectedInstructionId(4), 30),
    ];
    let small_lookup = UniqueKeyLookup::new(&small, key);
    assert!(matches!(small_lookup, UniqueKeyLookup::SmallLinear(_, _)));
    assert_eq!(
        small_lookup.find_unique((machine_id(1), SelectedInstructionId(2))),
        Ok(&small[1])
    );
    assert_eq!(
        small_lookup.find_unique((machine_id(2), SelectedInstructionId(4))),
        Err(UniqueKeyLookupError::Ambiguous)
    );
    assert_eq!(
        small_lookup.find_unique((machine_id(9), SelectedInstructionId(0))),
        Err(UniqueKeyLookupError::Missing)
    );

    let sorted: Vec<_> = (1u64..=10)
        .map(|id| {
            (
                machine_id(id),
                SelectedInstructionId(id as u32),
                id as u32 * 10,
            )
        })
        .chain(std::iter::once((
            machine_id(10),
            SelectedInstructionId(10),
            999,
        )))
        .collect();
    let sorted_lookup = UniqueKeyLookup::new(&sorted, key);
    assert!(matches!(sorted_lookup, UniqueKeyLookup::DirectSorted(_, _)));
    assert_eq!(
        sorted_lookup.find_unique((machine_id(4), SelectedInstructionId(4))),
        Ok(&sorted[3])
    );
    assert_eq!(
        sorted_lookup.find_unique((machine_id(10), SelectedInstructionId(10))),
        Err(UniqueKeyLookupError::Ambiguous)
    );
    assert_eq!(
        sorted_lookup.find_unique((machine_id(4), SelectedInstructionId(5))),
        Err(UniqueKeyLookupError::Missing)
    );

    let mut unsorted = sorted.clone();
    unsorted.reverse();
    let unsorted_lookup = UniqueKeyLookup::new(&unsorted, key);
    assert!(matches!(
        unsorted_lookup,
        UniqueKeyLookup::SortedIndex(_, _)
    ));
    assert_eq!(
        unsorted_lookup.find_unique((machine_id(4), SelectedInstructionId(4))),
        Ok(&unsorted[7])
    );
    assert_eq!(
        unsorted_lookup.find_unique((machine_id(10), SelectedInstructionId(10))),
        Err(UniqueKeyLookupError::Ambiguous)
    );
    assert_eq!(
        unsorted_lookup.find_unique((machine_id(11), SelectedInstructionId(11))),
        Err(UniqueKeyLookupError::Missing)
    );
}

#[test]
fn carried_effects_require_the_measured_entry_and_mask_contract() {
    let model = target_x86_64::x86_64_physical_register_model_ref();
    let entry = MachineId::new(1).unwrap();
    let measurement = installation_admission::cpu::EntryCpu {
        entry,
        effects: Ok(Footprint::default().finish(model).unwrap()),
        masked_refusal: Some("callee can enable interrupts"),
    };
    assert!(
        measurement
            .require(entry, Preemption::NotApplicable)
            .is_ok()
    );
    assert!(measurement.require(entry, Preemption::Masked).is_err());
    assert!(
        measurement
            .require(MachineId::new(2).unwrap(), Preemption::NotApplicable)
            .is_err()
    );
}
