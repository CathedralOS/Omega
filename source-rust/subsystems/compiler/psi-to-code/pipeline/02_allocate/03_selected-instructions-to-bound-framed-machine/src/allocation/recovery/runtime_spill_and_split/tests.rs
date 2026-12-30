// Unit tests for runtime spill, rematerialization, and split recovery using
// hand-built x86-64 and AArch64 selected programs with positive/negative twins.

use std::sync::Arc;

use operation_evidence::provenance::ValueDefinitionSite;
use operation_operands::values::ValueBinding;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::{
    ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
};
use register_homes::AllocatorAvailabilityPolicy;
use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedFunction, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionPlan, SelectedLocalStorageSlot,
    SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedProgram,
    SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IeeeFloatFormat, IntegerSign, IntegerType, IntegerValue, MachineId,
    OperationId, PlaceId, ScalarType, ValueId, WorkScheduleIdentity,
};
use target::NativeTarget;
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

use SelectedInstructionKind as Kind;

use super::runtime_spill::BlockDominance;
use crate::allocation::analyses::{
    ValidatedAllocationLegality, ValidatedLiveRanges, ValidatedLiveness,
    analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
    materialize_allocator_availability,
};
use crate::allocation::assignment::runtime_spill::recovery::candidates;
use crate::allocation::{
    RegisterHomeError, RuntimeRematerializationError, RuntimeSpillError, RuntimeSpillSpanPolicy,
    SelectedProgramView, assign_register_homes, rematerialize_selected_runtime_value,
    spill_selected_runtime_value, spill_selected_runtime_value_with_crossing_status,
};

fn environment() -> ValidatedTargetRegisterEnvironment {
    baseline_target_register_environment(NativeTarget::linux_x64()).unwrap()
}

fn budget() -> OptimizationWorkBudget {
    OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap()
}

fn unsigned(bits: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap())
}

fn scratch(id: u32, class: RegisterClassId, scalar_type: ScalarType) -> VirtualRegister {
    scratch_at(id, class, scalar_type, SelectedInstructionId(id), 0)
}

fn scratch_at(
    id: u32,
    class: RegisterClassId,
    scalar_type: ScalarType,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegister {
    plain_virtual_register(
        VirtualRegisterId(id),
        scalar_type,
        class,
        scratch_origin(instruction, operand),
    )
}

/// Builds instructions whose ids count up from zero, so register `n` can name
/// the `n`th instruction as its definition.
struct Body<'environment> {
    environment: &'environment ValidatedTargetRegisterEnvironment,
    instructions: Vec<SelectedInstruction>,
}

impl<'environment> Body<'environment> {
    fn new(environment: &'environment ValidatedTargetRegisterEnvironment) -> Self {
        Self {
            environment,
            instructions: Vec::new(),
        }
    }

    fn local_address(
        &mut self,
        slot: LocalStorageSlotId,
        byte_offset: u32,
        destination: u32,
    ) -> SelectedInstructionId {
        let key = self.environment.selected_keys().frame_address.unwrap();
        self.push(
            Kind::FrameAddress {
                slot: slot_of(slot).into(),
                byte_offset,
            },
            key,
            &[destination],
        )
    }

    fn store_word(&mut self, byte_offset: u32, address: u32, value: u32) -> SelectedInstructionId {
        let key = self.environment.selected_keys().store.unwrap();
        self.push(
            Kind::Store {
                byte_offset,
                byte_size: 8,
            },
            key,
            &[address, value],
        )
    }

    fn load64(&mut self, byte_offset: u32, base: u32, destination: u32) -> SelectedInstructionId {
        let key = self.environment.selected_keys().load64.unwrap();
        self.push(Kind::Load64 { byte_offset }, key, &[base, destination])
    }

    fn materialize_u64(&mut self, value: u128, destination: u32) -> SelectedInstructionId {
        let key = self.environment.selected_keys().materialize_i64;
        self.push(materialize_u64_kind(value), key, &[destination])
    }

    fn compare_immediate_zero(&mut self, register: u32) -> SelectedInstructionId {
        let key = self.environment.selected_keys().compare_i64_immediate;
        self.push(
            Kind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(0),
            },
            key,
            &[register],
        )
    }

    fn copy_i64(&mut self, source: u32, destination: u32) -> SelectedInstructionId {
        let key = self.environment.selected_keys().copy_i64;
        self.push(Kind::CopyI64, key, &[source, destination])
    }

    fn compare_zero(&mut self, source: u32) -> SelectedInstructionId {
        let key = self.environment.selected_keys().compare_i64_zero;
        self.push(Kind::CompareI64Zero, key, &[source])
    }

    fn push(
        &mut self,
        kind: Kind,
        key: RegisterConstraintKey,
        registers: &[u32],
    ) -> SelectedInstructionId {
        let id = SelectedInstructionId(self.instructions.len() as u32);
        let row = self.environment.constraint(key).unwrap();
        let registers: Vec<_> = registers.iter().copied().map(VirtualRegisterId).collect();
        self.instructions
            .push(crate::allocation::rewrites::instruction(
                id, kind, row, &registers,
            ));
        id
    }
}

fn program(
    environment: &ValidatedTargetRegisterEnvironment,
    local_storage_slots: Vec<SelectedLocalStorageSlot>,
    virtual_registers: Vec<VirtualRegister>,
    body: Body<'_>,
    memory_accesses: Vec<SelectedMemoryAccess>,
) -> SelectedProgram {
    let instructions = body.instructions;
    let return_row = environment
        .constraint(environment.selected_keys().return_unit)
        .unwrap();
    let terminator = crate::allocation::rewrites::instruction(
        SelectedInstructionId(instructions.len() as u32),
        Kind::ReturnUnit,
        return_row,
        &[],
    );
    let machine = machine_id(1);
    let function = SelectedFunction {
        contracts: function_contracts(
            machine,
            local_storage_slots,
            virtual_registers,
            memory_accesses,
        ),
        entry_block: SelectedBlockId(0),
        blocks: vec![source_block(
            0,
            1,
            instructions,
            return_terminator(terminator, edge_id(1)),
        )]
        .into(),
    };
    SelectedProgram {
        plan: instruction_plan(environment.target(), machine, vec![function], 7),
        optimization_unit: OptimizationUnitIdentity::from_bytes([3; 32]),
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
    }
}

fn allocator_availability(
    environment: &ValidatedTargetRegisterEnvironment,
) -> selected_instruction_analyses::ValidatedAllocatorAvailability {
    let allocation_keys = environment.allocation_constraint_keys();
    materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &allocation_keys,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap()
}

fn analyze_for_allocation(
    environment: &ValidatedTargetRegisterEnvironment,
    selected: &impl SelectedProgramView,
) -> (
    selected_instruction_analyses::ValidatedAllocatorAvailability,
    ValidatedLiveness,
    ValidatedLiveRanges,
    ValidatedAllocationLegality,
) {
    let allocation_keys = environment.allocation_constraint_keys();
    let availability = allocator_availability(environment);
    let liveness = analyze_liveness(selected).unwrap();
    let ranges = analyze_live_ranges(selected, &liveness).unwrap();
    let legality = analyze_allocation_legality(
        &ranges,
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &allocation_keys,
    )
    .unwrap();
    (availability, liveness, ranges, legality)
}

/// Analyze the program from scratch and assign homes for every register.
fn assign(
    environment: &ValidatedTargetRegisterEnvironment,
    selected: &impl SelectedProgramView,
) -> Result<(), RegisterHomeError> {
    let (_, _, ranges, legality) = analyze_for_allocation(environment, selected);
    assign_register_homes(&legality, &ranges, environment).map(|_| ())
}

/// How many registers of `class` home assignment may choose from.
fn homes_in(environment: &ValidatedTargetRegisterEnvironment, class: RegisterClassId) -> usize {
    let physical = environment.physical().model();
    let reserved = environment.reservations().reserved_units();
    let class = physical.classes.iter().find(|row| row.id == class).unwrap();
    class
        .views
        .iter()
        .filter(|view| {
            let view = &physical.views[usize::from(view.0)];
            view.allocatable
                && view
                    .units
                    .iter()
                    .chain(&view.write_units)
                    .all(|unit| reserved.binary_search(unit).is_err())
        })
        .count()
}

fn dominance(selected: &impl SelectedProgramView) -> BlockDominance {
    BlockDominance::of_function(0, &selected.selected_plan().functions[0]).unwrap()
}

fn slot_of(slot: LocalStorageSlotId) -> FrameStorageSlotId {
    FrameStorageSlotId::Local(slot)
}

fn inlined_slot(slot_index: u32) -> LocalStorageSlotId {
    LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index,
    }
}

fn structural_slot(operation_number: u64, place_number: u64) -> LocalStorageSlotId {
    LocalStorageSlotId::Structural {
        operation: operation_id(operation_number),
        place: place_id(place_number),
    }
}

fn spill_slot(register: VirtualRegisterId) -> LocalStorageSlotId {
    LocalStorageSlotId::Spill { register }
}

fn make_slot(id: LocalStorageSlotId, byte_size: u32, alignment: u16) -> SelectedLocalStorageSlot {
    SelectedLocalStorageSlot {
        id,
        byte_size,
        alignment,
        reason: selected_instructions::StackSlotReason::for_test_slot(id),
    }
}

fn virtual_register(
    id: VirtualRegisterId,
    scalar_type: ScalarType,
    class: RegisterClassId,
    origin: VirtualRegisterOrigin,
    definition_site: Option<ValueDefinitionSite>,
    entry_fixed_view: Option<register_model::RegisterViewId>,
) -> VirtualRegister {
    VirtualRegister {
        id,
        scalar_type,
        class,
        origin,
        definition_site,
        entry_fixed_view,
    }
}

fn word_result(
    id: VirtualRegisterId,
    class: RegisterClassId,
    instruction: u32,
    source_value: ValueId,
    definition_site: Option<ValueDefinitionSite>,
) -> VirtualRegister {
    virtual_register(
        id,
        unsigned(64),
        class,
        result_origin(SelectedInstructionId(instruction), source_value),
        definition_site,
        None,
    )
}

fn plain_virtual_register(
    id: VirtualRegisterId,
    scalar_type: ScalarType,
    class: RegisterClassId,
    origin: VirtualRegisterOrigin,
) -> VirtualRegister {
    virtual_register(id, scalar_type, class, origin, None, None)
}

fn successor_with_role(
    role: SelectedSuccessorRole,
    psi_edge: Option<EdgeId>,
    block: SelectedBlockId,
    source_target: BlockId,
    bindings: Vec<selected_instructions::SelectedValueBinding>,
) -> SelectedSuccessor {
    SelectedSuccessor {
        role,
        psi_edge,
        block,
        source_target,
        bindings,
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    }
}

fn semantic_successor(
    psi_edge: Option<EdgeId>,
    block: SelectedBlockId,
    source_target: BlockId,
    bindings: Vec<selected_instructions::SelectedValueBinding>,
) -> SelectedSuccessor {
    successor_with_role(
        SelectedSuccessorRole::Semantic,
        psi_edge,
        block,
        source_target,
        bindings,
    )
}

fn semantic_edge(edge: u64, block: u32, source_block_number: u64) -> SelectedSuccessor {
    semantic_edge_with_bindings(edge, block, source_block_number, Vec::new())
}

fn semantic_edge_with_bindings(
    edge: u64,
    block: u32,
    source_block_number: u64,
    bindings: Vec<selected_instructions::SelectedValueBinding>,
) -> SelectedSuccessor {
    semantic_successor(
        Some(edge_id(edge)),
        SelectedBlockId(block),
        block_id(source_block_number),
        bindings,
    )
}

fn continuation_successor(
    edge_number: u64,
    block_number: u32,
    source_block_number: u64,
    bindings: Vec<selected_instructions::SelectedValueBinding>,
) -> SelectedSuccessor {
    successor_with_role(
        SelectedSuccessorRole::EdgeTransferContinuation,
        Some(edge_id(edge_number)),
        SelectedBlockId(block_number),
        block_id(source_block_number),
        bindings,
    )
}

fn function_contracts(
    machine: MachineId,
    local_storage_slots: Vec<SelectedLocalStorageSlot>,
    virtual_registers: Vec<VirtualRegister>,
    memory_accesses: Vec<SelectedMemoryAccess>,
) -> Arc<SelectedFunctionContracts> {
    Arc::new(SelectedFunctionContracts {
        payloads: Default::default(),
        structural_block_parameters: Vec::new(),
        machine,
        attachment: None,
        provenance: Default::default(),
        structural: None,
        local_storage_slots,
        outgoing_arguments: Vec::new(),
        calls: Vec::new(),
        normalized_foreign_calls: Vec::new(),
        memory_accesses,
        boundary_settlements: Vec::new(),
        virtual_registers,
    })
}

fn memory_access(
    instruction: SelectedInstructionId,
    role: SelectedMemoryAccessRole,
    origin: SelectedMemoryAccessOrigin,
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
) -> SelectedMemoryAccess {
    SelectedMemoryAccess {
        instruction,
        role,
        origin,
        place,
        byte_offset,
        byte_count,
    }
}

fn result_origin(
    instruction: SelectedInstructionId,
    source_value: ValueId,
) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::InstructionResult {
        instruction,
        source_value,
    }
}

fn scratch_origin(instruction: SelectedInstructionId, operand: u16) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::InstructionScratch {
        instruction,
        operand,
    }
}

fn parameter_origin(
    source_value: ValueId,
    block: SelectedBlockId,
    parameter_index: u16,
) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::BlockParameter {
        source_value,
        block,
        parameter_index: parameter_index.into(),
    }
}

fn node_site(block: BlockId, node: u32) -> Option<ValueDefinitionSite> {
    Some(ValueDefinitionSite::Node { block, node })
}

fn param_site(block: BlockId, position: u16) -> Option<ValueDefinitionSite> {
    Some(ValueDefinitionSite::BlockParameter {
        block,
        position: position.into(),
    })
}

// Multi-block fixtures assign instruction IDs explicitly, including gaps and
// out-of-order definitions. Preserve the operand metadata of the chosen row.
fn row_instruction(
    id: u32,
    kind: Kind,
    row: &register_model::RegisterInstructionConstraint,
    registers: &[VirtualRegisterId],
) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: row.key,
        operands: row
            .operands
            .iter()
            .zip(registers)
            .map(
                |(operand, &virtual_register)| selected_instructions::SelectedOperand {
                    operand: operand.operand,
                    virtual_register,
                    access: operand.access,
                    class: operand.class,
                    fixed_view: operand.fixed_view,
                    tied_to: operand.tied_to,
                    early_clobber: operand.early_clobber,
                },
            )
            .collect(),
        implicit_uses: row.implicit_uses.as_slice().into(),
        implicit_defs: row.implicit_defs.as_slice().into(),
        clobbers: row.clobbers.as_slice().into(),
        provenance: Default::default(),
    }
}

fn make_block(
    id: SelectedBlockId,
    origin: SelectedBlockOrigin,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    SelectedBlock {
        id,
        origin,
        instructions,
        terminator,
    }
}

fn source_block(
    block_number: u32,
    source_block_number: u64,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    make_block(
        SelectedBlockId(block_number),
        SelectedBlockOrigin::Source(block_id(source_block_number)),
        instructions,
        terminator,
    )
}

fn edge_transfer_block(
    block_number: u32,
    edge_number: u64,
    target_block_number: u64,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    make_block(
        SelectedBlockId(block_number),
        SelectedBlockOrigin::EdgeTransfer {
            edge: edge_id(edge_number),
            target: block_id(target_block_number),
        },
        instructions,
        terminator,
    )
}

fn jump_terminator(
    instruction: SelectedInstruction,
    successor: SelectedSuccessor,
) -> SelectedTerminator {
    SelectedTerminator::Jump {
        instruction,
        successor,
    }
}

fn return_terminator(
    instruction: SelectedInstruction,
    psi_return_edge: EdgeId,
) -> SelectedTerminator {
    SelectedTerminator::Return {
        instruction,
        psi_return_edge,
    }
}

fn branch_zero_terminator(
    instruction: SelectedInstruction,
    when_zero: SelectedSuccessor,
    when_nonzero: SelectedSuccessor,
) -> SelectedTerminator {
    SelectedTerminator::ConditionalBranchZero {
        instruction,
        when_zero,
        when_nonzero,
    }
}

fn instruction_plan(
    target: NativeTarget,
    entry: MachineId,
    functions: Vec<SelectedFunction>,
    fingerprint: u8,
) -> Arc<SelectedInstructionPlan> {
    Arc::new(SelectedInstructionPlan {
        contracts: Default::default(),
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([fingerprint; 32]),
        },
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        target,
        entry,
        functions: functions.into(),
    })
}

fn value_id(id: u64) -> ValueId {
    ValueId::new(id).unwrap()
}

fn edge_id(id: u64) -> EdgeId {
    EdgeId::new(id).unwrap()
}

fn block_id(id: u64) -> BlockId {
    BlockId::new(id).unwrap()
}

fn operation_id(id: u64) -> OperationId {
    OperationId::new(id).unwrap()
}

fn place_id(id: u64) -> PlaceId {
    PlaceId::new(id).unwrap()
}

fn machine_id(id: u64) -> MachineId {
    MachineId::new(id).unwrap()
}

fn materialize_u64_kind(value: u128) -> Kind {
    Kind::MaterializeI64 {
        value: selected_instructions::SelectedInt64Immediate::from_integer_value(
            IntegerValue::Unsigned(value),
        )
        .expect("selected immediate fits 64 bits"),
    }
}

fn spill_value(
    selected: &impl selected_instruction_analyses::ValidatedSelectedAnalysis,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<crate::allocation::ValidatedRuntimeSpill, RuntimeSpillError> {
    spill_selected_runtime_value(
        selected,
        0,
        register,
        environment,
        budget(),
        &dominance(selected),
    )
}

fn spill_value_with_policy(
    selected: &impl selected_instruction_analyses::ValidatedSelectedAnalysis,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    policy: RuntimeSpillSpanPolicy,
) -> Result<(crate::allocation::ValidatedRuntimeSpill, bool), RuntimeSpillError> {
    spill_selected_runtime_value_with_crossing_status(
        selected,
        0,
        register,
        environment,
        budget(),
        policy,
        &dominance(selected),
    )
}

fn rematerialize_value(
    selected: &impl selected_instruction_analyses::ValidatedSelectedAnalysis,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<
    crate::allocation::runtime_rematerialization::ValidatedRuntimeRematerialization,
    RuntimeRematerializationError,
> {
    rematerialize_selected_runtime_value(
        selected,
        0,
        register,
        environment,
        budget(),
        &dominance(selected),
    )
}

fn derive_bounded_spill<'environment>(
    selected: &SelectedProgram,
    register: VirtualRegisterId,
    environment: &'environment ValidatedTargetRegisterEnvironment,
    dominance_tree: &BlockDominance,
) -> crate::allocation::rewrites::runtime_spill::RuntimeSpillDerivation<'environment> {
    crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
        selected,
        0,
        register,
        environment,
        dominance_tree,
        crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
            RuntimeSpillSpanPolicy::UnitWriteBounded,
            budget(),
        ),
    )
    .expect("derive bounded spill")
}

fn apply_bounded_spill_batch(
    selected: &SelectedProgram,
    registers: &[VirtualRegisterId],
    environment: &ValidatedTargetRegisterEnvironment,
) -> SelectedInstructionPlan {
    let dominance_tree = dominance(selected);
    let derived: Vec<_> = registers
        .iter()
        .copied()
        .map(|register| {
            (
                register,
                derive_bounded_spill(selected, register, environment, &dominance_tree),
            )
        })
        .collect();
    crate::allocation::rewrites::runtime_spill::rewrite::apply_runtime_spills_batch(
        selected.selected_plan().clone(),
        0,
        derived,
    )
    .expect("batch spill succeeds")
}

fn recover_single_function_after_failure(
    environment: &ValidatedTargetRegisterEnvironment,
    selected: SelectedProgram,
    initial_failure: RegisterHomeError,
) -> Result<
    crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecovered,
    crate::allocation::assignment::runtime_spill::RuntimeSpillAllocationError,
> {
    let (availability, liveness, ranges, legality) = analyze_for_allocation(environment, &selected);
    let initial_facts = selected_instruction_analyses::UnsealedRecoveryFacts::from_validated(
        &liveness, &ranges, &legality,
    );
    crate::allocation::assignment::runtime_spill::recovery::recover_single_function(
        crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
            function_index: 0,
            initial_program: selected,
            initial_facts,
            initial_failure,
            pending_pressure: Vec::new(),
            environment,
            availability: &availability,
            budget: budget(),
        },
    )
}

fn with_x86_feature(selected: &mut SelectedProgram, feature: target::X86TargetFeature) {
    let plan = Arc::make_mut(&mut selected.plan);
    plan.contracts = Arc::new(
        (*plan.contracts)
            .clone()
            .with_x86_deployment_features(target::X86FeatureSet::from_feature(feature)),
    );
}

fn has_store64_to_slot(block: &SelectedBlock, expected_slot: LocalStorageSlotId) -> bool {
    block.instructions.iter().any(|instruction| {
        matches!(
            instruction.kind,
            Kind::Store64 {
                slot: packed,
                byte_offset: 0,
            } if matches!(packed.expand(), selected_instructions::FrameStorageSlotId::Local(slot) if slot == expected_slot)
        )
    })
}

fn has_load64_from_slot(block: &SelectedBlock, expected_slot: LocalStorageSlotId) -> bool {
    block.instructions.iter().any(|instruction| {
        matches!(
            instruction.kind,
            Kind::Load64Frame {
                slot: packed,
                ..
            } if matches!(packed.expand(), selected_instructions::FrameStorageSlotId::Local(slot) if slot == expected_slot)
        )
    })
}

fn count_load64_frame(block: &SelectedBlock) -> usize {
    block
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::Load64Frame { .. }))
        .count()
}

fn register_binding(
    argument_value: ValueId,
    parameter_value: ValueId,
    scalar_type: ScalarType,
    argument: VirtualRegisterId,
    parameter: VirtualRegisterId,
) -> selected_instructions::SelectedValueBinding {
    value_binding(
        ValueBinding {
            argument: argument_value,
            parameter: parameter_value,
            scalar_type,
        },
        selected_instructions::SelectedValueTransport::Registers {
            argument,
            parameter,
        },
    )
}

fn gpr_binding(
    argument_value: u64,
    parameter_value: u64,
    argument: VirtualRegisterId,
    parameter: VirtualRegisterId,
) -> selected_instructions::SelectedValueBinding {
    register_binding(
        value_id(argument_value),
        value_id(parameter_value),
        unsigned(64),
        argument,
        parameter,
    )
}

fn unused_u64_binding(
    argument_value: u64,
    parameter_value: u64,
) -> selected_instructions::SelectedValueBinding {
    value_binding(
        ValueBinding {
            argument: value_id(argument_value),
            parameter: value_id(parameter_value),
            scalar_type: unsigned(64),
        },
        selected_instructions::SelectedValueTransport::Unused,
    )
}

fn value_binding(
    semantic: ValueBinding,
    transport: selected_instructions::SelectedValueTransport,
) -> selected_instructions::SelectedValueBinding {
    selected_instructions::SelectedValueBinding {
        semantic,
        transport,
    }
}

/// Shared multi-block test IR builder parameterized by a validated target register environment.
struct SpillFixture {
    environment: ValidatedTargetRegisterEnvironment,
    keys: selected_instructions::SelectedConstraintKeys,
    gpr_class: RegisterClassId,
}

impl SpillFixture {
    fn for_target(target: NativeTarget) -> Self {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
        Self {
            environment,
            keys,
            gpr_class,
        }
    }

    fn linux_x64() -> Self {
        Self::for_target(NativeTarget::linux_x64())
    }

    fn macos_arm64() -> Self {
        Self::for_target(NativeTarget::macos_arm64())
    }

    fn row(&self, key: RegisterConstraintKey) -> &register_model::RegisterInstructionConstraint {
        self.environment.constraint(key).unwrap()
    }

    fn instruction(
        &self,
        id: u32,
        kind: Kind,
        key: RegisterConstraintKey,
        registers: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        row_instruction(id, kind, self.row(key), registers)
    }

    fn instruction_with_provenance(
        &self,
        id: u32,
        kind: Kind,
        key: RegisterConstraintKey,
        registers: &[VirtualRegisterId],
        provenance: selected_instructions::SelectedInstructionProvenance,
    ) -> SelectedInstruction {
        let mut instruction = self.instruction(id, kind, key, registers);
        instruction.provenance = provenance;
        instruction
    }

    fn materialize_u64(
        &self,
        id: u32,
        value: u128,
        destination: VirtualRegisterId,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            materialize_u64_kind(value),
            self.keys.materialize_i64,
            &[destination],
        )
    }

    fn copy_i64(
        &self,
        id: u32,
        source: VirtualRegisterId,
        destination: VirtualRegisterId,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            Kind::CopyI64,
            self.keys.copy_i64,
            &[source, destination],
        )
    }

    fn compare_zero(&self, id: u32, source: VirtualRegisterId) -> SelectedInstruction {
        self.instruction(
            id,
            Kind::CompareI64Zero,
            self.keys.compare_i64_zero,
            &[source],
        )
    }

    fn frame_address(
        &self,
        id: u32,
        slot: LocalStorageSlotId,
        byte_offset: u32,
        destination: VirtualRegisterId,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            Kind::FrameAddress {
                slot: slot_of(slot).into(),
                byte_offset,
            },
            self.keys.frame_address.unwrap(),
            &[destination],
        )
    }

    fn store_bytes(
        &self,
        id: u32,
        byte_offset: u32,
        byte_size: u8,
        address: VirtualRegisterId,
        value: VirtualRegisterId,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            Kind::Store {
                byte_offset,
                byte_size,
            },
            self.keys.store.unwrap(),
            &[address, value],
        )
    }

    fn store64(
        &self,
        id: u32,
        slot: LocalStorageSlotId,
        registers: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        self.instruction(
            id,
            Kind::Store64 {
                slot: slot_of(slot).into(),
                byte_offset: 0,
            },
            self.keys.store64.unwrap(),
            registers,
        )
    }

    fn load64_frame(
        &self,
        id: u32,
        slot: LocalStorageSlotId,
        registers: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        self.instruction(
            id,
            Kind::Load64Frame {
                slot: slot_of(slot).into(),
                byte_offset: 0,
            },
            self.keys.load64_frame.unwrap(),
            registers,
        )
    }

    fn jump_terminator(&self, id: u32, successor: SelectedSuccessor) -> SelectedTerminator {
        jump_terminator(
            self.instruction(id, Kind::Jump, self.keys.jump, &[]),
            successor,
        )
    }

    fn return_terminator(&self, id: u32, return_edge: u64) -> SelectedTerminator {
        return_terminator(
            self.instruction(id, Kind::ReturnUnit, self.keys.return_unit, &[]),
            edge_id(return_edge),
        )
    }

    fn branch_zero_terminator(
        &self,
        id: u32,
        when_zero: SelectedSuccessor,
        when_nonzero: SelectedSuccessor,
    ) -> SelectedTerminator {
        branch_zero_terminator(
            self.instruction(
                id,
                Kind::ConditionalBranchZero,
                self.keys.conditional_branch,
                &[],
            ),
            when_zero,
            when_nonzero,
        )
    }

    fn gpr_result(
        &self,
        register: VirtualRegisterId,
        instruction_id: u32,
        source_value: u64,
        site: Option<ValueDefinitionSite>,
    ) -> VirtualRegister {
        word_result(
            register,
            self.gpr_class,
            instruction_id,
            value_id(source_value),
            site,
        )
    }

    fn gpr_parameter(
        &self,
        register: VirtualRegisterId,
        source_value: u64,
        block_number: u32,
        position: u16,
        source_block_number: u64,
    ) -> VirtualRegister {
        self.gpr_parameter_typed(
            register,
            unsigned(64),
            source_value,
            block_number,
            position,
            source_block_number,
        )
    }

    fn gpr_parameter_typed(
        &self,
        register: VirtualRegisterId,
        scalar_type: ScalarType,
        source_value: u64,
        block_number: u32,
        position: u16,
        source_block_number: u64,
    ) -> VirtualRegister {
        virtual_register(
            register,
            scalar_type,
            self.gpr_class,
            parameter_origin(
                value_id(source_value),
                SelectedBlockId(block_number),
                position,
            ),
            param_site(block_id(source_block_number), position),
            None,
        )
    }

    fn gpr_node_result(
        &self,
        register: VirtualRegisterId,
        instruction_id: u32,
        source_value: u64,
        source_block_number: u64,
        node: u32,
    ) -> VirtualRegister {
        self.gpr_result(
            register,
            instruction_id,
            source_value,
            node_site(block_id(source_block_number), node),
        )
    }

    fn gpr_scratch(&self, id: u32) -> VirtualRegister {
        scratch(id, self.gpr_class, unsigned(64))
    }

    fn gpr_scratch_from(
        &self,
        id: u32,
        instruction: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegister {
        scratch_at(id, self.gpr_class, unsigned(64), instruction, operand)
    }

    fn gpr_scratch_at(
        &self,
        register: VirtualRegisterId,
        instruction_id: u32,
        operand: u16,
    ) -> VirtualRegister {
        plain_virtual_register(
            register,
            unsigned(64),
            self.gpr_class,
            scratch_origin(SelectedInstructionId(instruction_id), operand),
        )
    }

    fn program_from_blocks(
        &self,
        slots: Vec<SelectedLocalStorageSlot>,
        registers: Vec<VirtualRegister>,
        accesses: Vec<SelectedMemoryAccess>,
        blocks: Vec<SelectedBlock>,
    ) -> SelectedProgram {
        let machine = machine_id(1);
        let function = SelectedFunction {
            contracts: function_contracts(machine, slots, registers, accesses),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        };
        SelectedProgram {
            plan: instruction_plan(self.environment.target(), machine, vec![function], 7),
            optimization_unit: OptimizationUnitIdentity::from_bytes([3; 32]),
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        }
    }

    fn spill(
        &self,
        selected: &impl selected_instruction_analyses::ValidatedSelectedAnalysis,
        register: VirtualRegisterId,
    ) -> Result<crate::allocation::ValidatedRuntimeSpill, RuntimeSpillError> {
        spill_value(selected, register, &self.environment)
    }

    fn spill_with_policy(
        &self,
        selected: &impl selected_instruction_analyses::ValidatedSelectedAnalysis,
        register: VirtualRegisterId,
        policy: RuntimeSpillSpanPolicy,
    ) -> Result<(crate::allocation::ValidatedRuntimeSpill, bool), RuntimeSpillError> {
        spill_value_with_policy(selected, register, &self.environment, policy)
    }

    fn rematerialize(
        &self,
        selected: &impl selected_instruction_analyses::ValidatedSelectedAnalysis,
        register: VirtualRegisterId,
    ) -> Result<
        crate::allocation::runtime_rematerialization::ValidatedRuntimeRematerialization,
        RuntimeRematerializationError,
    > {
        rematerialize_value(selected, register, &self.environment)
    }

    fn assign(&self, selected: &impl SelectedProgramView) -> Result<(), RegisterHomeError> {
        assign(&self.environment, selected)
    }

    fn view_named(&self, name: &str) -> register_model::RegisterViewId {
        self.environment
            .physical()
            .model()
            .view_named(name)
            .unwrap()
            .id
    }

    fn body(&self) -> Body<'_> {
        Body::new(&self.environment)
    }

    fn single_block(
        &self,
        slots: Vec<SelectedLocalStorageSlot>,
        registers: Vec<VirtualRegister>,
        body: Body<'_>,
        accesses: Vec<SelectedMemoryAccess>,
    ) -> SelectedProgram {
        program(&self.environment, slots, registers, body, accesses)
    }

    fn entry_gpr(
        &self,
        register: VirtualRegisterId,
        parameter_index: usize,
        source_value: u64,
    ) -> VirtualRegister {
        plain_virtual_register(
            register,
            unsigned(64),
            self.gpr_class,
            VirtualRegisterOrigin::EntryParameter {
                parameter_index,
                source_value: value_id(source_value),
            },
        )
    }

    fn abi_transport_gpr(
        &self,
        register: VirtualRegisterId,
        scalar_type: ScalarType,
        instruction_id: u32,
        place: PlaceId,
        byte_offset: u32,
        fixed_view: Option<register_model::RegisterViewId>,
    ) -> VirtualRegister {
        virtual_register(
            register,
            scalar_type,
            self.gpr_class,
            VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(instruction_id),
                place,
                byte_offset,
            },
            None,
            fixed_view,
        )
    }

    fn recover_after_failure(
        &self,
        selected: SelectedProgram,
        initial_failure: RegisterHomeError,
    ) -> Result<
        crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecovered,
        crate::allocation::assignment::runtime_spill::RuntimeSpillAllocationError,
    > {
        recover_single_function_after_failure(&self.environment, selected, initial_failure)
    }

    fn verify_recovered_homes(
        &self,
        recovered: &crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecovered,
    ) {
        crate::allocation::verify_function_register_homes(
            &recovered.function,
            &recovered.ranges,
            &recovered.homes,
            &self.environment,
        )
        .unwrap();
    }
}

const VECTORS: u32 = 17;

/// One more live value than the baseline XMM register bank can hold.
fn seventeen_live_vectors(
    vector_type: ScalarType,
) -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    live_vectors(vector_type, VECTORS)
}

fn build_packed_zero_store_program(
    environment: &ValidatedTargetRegisterEnvironment,
    vector_type: ScalarType,
    count: u32,
) -> (RegisterClassId, SelectedProgram) {
    let keys = environment.selected_keys();
    let zero = keys.packed_materialize_zero.unwrap();
    let store = keys.packed_store_128.unwrap();
    let frame_address = keys.frame_address.unwrap();
    let vector_class = environment.constraint(zero).unwrap().operands[0].class;
    let pointer_class = environment.constraint(frame_address).unwrap().operands[0].class;
    let array = inlined_slot(0);
    let mut body = Body::new(environment);
    let mut registers = Vec::new();
    for vector in 0..count {
        body.push(Kind::PackedMaterializeZero, zero, &[vector]);
        registers.push(scratch(vector, vector_class, vector_type));
    }
    let pointer = count;
    body.local_address(array, 0, pointer);
    registers.push(scratch(pointer, pointer_class, unsigned(64)));
    for vector in (0..count).rev() {
        body.push(
            Kind::PackedStore128 {
                byte_offset: 16 * vector,
            },
            store,
            &[pointer, vector],
        );
    }
    let slots = vec![make_slot(array, 16 * count, 16)];
    let selected = program(environment, slots, registers, body, Vec::new());
    (vector_class, selected)
}

// Define every vector before storing them in reverse order.
fn live_vectors(
    vector_type: ScalarType,
    count: u32,
) -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    let environment = environment();
    let (vector_class, selected) =
        build_packed_zero_store_program(&environment, vector_type, count);
    assert_eq!(homes_in(&environment, vector_class), 32);
    (environment, selected)
}

fn build_normalized_foreign_call(
    boundary: semantic_vocabulary::BoundaryMachineId,
    call_plan: calling_conventions::BoundaryEntryPlan,
    locator: target::NormalizedForeignLocator,
    requirement_identity: &str,
    scalar_arguments: Vec<target_vocabulary::TargetUnitScalarCallArgument>,
) -> target_vocabulary::LegalizedNormalizedForeignCall {
    target_vocabulary::LegalizedNormalizedForeignCall {
        suspension_crossing: None,
        boundary,
        provider_execution: target_vocabulary::ExternalExecutionBinding::NativeBinding(
            target_vocabulary::NativeBindingExecution::from_commitments([1; 32], [2; 32], [3; 32])
                .unwrap(),
        ),
        binding: target_vocabulary::NormalizedForeignCallBinding {
            boundary_entry_plan: call_plan,
            mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                stack: target_vocabulary::NativeBindingStack::Hosted,
                locator,
                receipt: [1; 32],
                requirement_identity: requirement_identity.into(),
            },
        },
        scalar_arguments: scalar_arguments.into(),
        structural_arguments: Arc::from([]),
        structural_indices: Arc::from([]),
        descriptor_input: None,
        result: target_vocabulary::TargetBoundaryResult::Unit,
        callbacks: Arc::from([]),
    }
}

fn attach_normalized_foreign_call(
    selected: &mut SelectedProgram,
    instruction: SelectedInstructionId,
    scalar_arguments: Vec<
        selected_instructions::calls::normalized_foreign::ScalarArgumentTransport,
    >,
    invocation_operation: u64,
    call: target_vocabulary::LegalizedNormalizedForeignCall,
) {
    Arc::make_mut(&mut selected.plan).functions[0]
        .normalized_foreign_calls
        .push(selected_instructions::SelectedNormalizedForeignCall {
            instruction,
            transport: selected_instructions::calls::normalized_foreign::ForeignCallTransport {
                scalar_arguments,
                ..Default::default()
            },
            invocation_site: operation_id(invocation_operation).into(),
            call,
            effect: operation_evidence::provenance::EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        });
}

#[test]
fn evex_vl_doubles_usable_xmm_homes_only_with_the_required_proof() {
    use target::X86TargetFeature::{Avx2, Avx512bw, Avx512vl};
    for (feature, count, fits) in [
        (Avx2, 17, false),
        (Avx512bw, 17, false),
        (Avx512vl, 32, true),
        (Avx512vl, 33, false),
    ] {
        let (environment, mut selected) = live_vectors(unsigned(128), count);
        with_x86_feature(&mut selected, feature);
        let result = assign(&environment, &selected);
        if fits {
            result.expect("all 32 EVEX homes should be available without spill recovery");
        } else {
            assert!(
                matches!(result, Err(RegisterHomeError::NoCompatibleHome { .. })),
                "{feature:?} {count}: {result:?}"
            );
        }
    }
}

#[test]
fn wide_vector_pressure_uses_one_operand_frame_transfers() {
    use target::X86TargetFeature;
    let environment = environment();
    let keys = environment.selected_keys();
    let address = keys.frame_address.unwrap();
    let pointer_class = environment.constraint(address).unwrap().operands[0].class;
    let place = place_id(1);
    let array = structural_slot(1, 1);
    let victim = VirtualRegisterId(1);
    let spill = spill_slot(victim);
    let slot = slot_of(spill);
    for (bits, count, feature, load, store, expected_load, expected_store) in [
        (
            256,
            17,
            X86TargetFeature::Avx2,
            keys.packed_load_256.unwrap(),
            keys.packed_store_256.unwrap(),
            Kind::PackedLoad256Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            Kind::PackedStore256Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
        ),
        (
            512,
            33,
            X86TargetFeature::Avx512f,
            keys.packed_load_512.unwrap(),
            keys.packed_store_512.unwrap(),
            Kind::PackedLoad512Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            Kind::PackedStore512Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
        ),
    ] {
        let bytes = u32::from(bits) / 8;
        let class = environment.constraint(load).unwrap().operands[1].class;
        let mut body = Body::new(&environment);
        body.local_address(array, 0, 0);
        let mut registers = vec![scratch(0, pointer_class, unsigned(64))];
        for vector in 1..=count {
            let byte_offset = (vector - 1) * bytes;
            let kind = if bits == 256 {
                Kind::PackedLoad256 { byte_offset }
            } else {
                Kind::PackedLoad512 { byte_offset }
            };
            let instruction = body.push(kind, load, &[0, vector]);
            let mut register = scratch(vector, class, unsigned(bits));
            register.origin = VirtualRegisterOrigin::AbiTransport {
                instruction,
                place,
                byte_offset,
            };
            registers.push(register);
        }
        for vector in (1..=count).rev() {
            let byte_offset = (count - vector) * bytes;
            let kind = if bits == 256 {
                Kind::PackedStore256 { byte_offset }
            } else {
                Kind::PackedStore512 { byte_offset }
            };
            body.push(kind, store, &[0, vector]);
        }
        let mut selected = program(
            &environment,
            vec![make_slot(array, count * bytes, 16)],
            registers,
            body,
            Vec::new(),
        );
        with_x86_feature(&mut selected, feature);
        assert!(matches!(
            assign(&environment, &selected),
            Err(RegisterHomeError::NoCompatibleHome { .. })
        ));
        let spilled = spill_value(&selected, victim, &environment).unwrap();
        let function = &spilled.selected_plan().functions[0];
        let home = function
            .local_storage_slots
            .iter()
            .find(|row| row.id == spill)
            .unwrap();
        assert_eq!((home.byte_size, home.alignment), (bytes, 16));
        assert_eq!(
            crate::spill_cost::candidate_bytes(function),
            Some(2 * bytes as usize)
        );
        let instructions = &function.blocks[0].instructions;
        assert_eq!(
            instructions
                .iter()
                .filter(|row| matches!(row.kind, Kind::FrameAddress { .. }))
                .count(),
            1
        );
        for kind in [expected_store, expected_load] {
            let transfer = instructions.iter().find(|row| row.kind == kind).unwrap();
            assert_eq!(transfer.operands.len(), 1);
            assert!(transfer.clobbers.is_empty());
        }
        assign(&environment, &spilled).unwrap();
    }
}

#[test]
fn seventeen_live_packed_vectors_spill_whole_through_a_sixteen_byte_slot() {
    let (environment, selected) = seventeen_live_vectors(unsigned(128));
    assert!(matches!(
        assign(&environment, &selected),
        Err(RegisterHomeError::NoCompatibleHome { function: 0, .. })
    ));
    let victim = VirtualRegisterId(0);
    assert!(candidates(selected.plan(), 0).contains(&(0, victim)));

    let spilled = spill_value(&selected, victim, &environment).unwrap();
    let function = &spilled.selected_plan().functions[0];
    let spill_slot = LocalStorageSlotId::Spill { register: victim };
    let home = function
        .local_storage_slots
        .iter()
        .find(|slot| slot.id == spill_slot)
        .unwrap();
    assert_eq!((home.byte_size, home.alignment), (16, 16));

    // The store and the reload each move all 16 bytes directly against the
    // spill slot via PackedStore128Frame/PackedLoad128Frame without emitting a
    // FrameAddress for the spill slot; no 8-byte move touches the vector.
    let instructions = &function.blocks[0].instructions;
    assert!(!instructions.iter().any(|row| {
        row.kind
            == Kind::FrameAddress {
                slot: slot_of(spill_slot).into(),
                byte_offset: 0,
            }
    }));
    let store = instructions
        .iter()
        .find(|row| {
            row.kind
                == Kind::PackedStore128Frame {
                    slot: slot_of(spill_slot).into(),
                    byte_offset: 0,
                }
                && row.operands[0].virtual_register == victim
        })
        .unwrap();
    assert_eq!(store.operands.len(), 2);
    let reload = instructions
        .iter()
        .find(|row| {
            row.kind
                == Kind::PackedLoad128Frame {
                    slot: slot_of(spill_slot).into(),
                    byte_offset: 0,
                }
        })
        .unwrap();
    assert_eq!(reload.operands.len(), 2);
    let reloaded = function
        .virtual_register(reload.operands[0].virtual_register)
        .unwrap();
    assert_eq!(reloaded.scalar_type, unsigned(128));
    assert_eq!(reloaded.origin, scratch_origin(reload.id, 0));
    let last_store = instructions.last().unwrap();
    assert_eq!(last_store.kind, Kind::PackedStore128 { byte_offset: 0 });
    assert_eq!(last_store.operands[1].virtual_register, reloaded.id);
    assert!(
        !instructions
            .iter()
            .any(|row| matches!(row.kind, Kind::Load64 { .. } | Kind::Store64 { .. }))
    );

    assign(&environment, &spilled).unwrap();
}

#[test]
fn aarch64_packed128_runtime_spill_emits_direct_frame_load_and_store() {
    let environment = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    let (_, selected) = build_packed_zero_store_program(&environment, unsigned(128), 1);
    let victim = VirtualRegisterId(0);
    let spilled = spill_value(&selected, victim, &environment).unwrap();
    let function = &spilled.selected_plan().functions[0];
    let spill_slot = LocalStorageSlotId::Spill { register: victim };
    let instructions = &function.blocks[0].instructions;
    assert!(!instructions.iter().any(|row| {
        row.kind
            == Kind::FrameAddress {
                slot: slot_of(spill_slot).into(),
                byte_offset: 0,
            }
    }));
    assert!(instructions.iter().any(|row| {
        row.kind
            == Kind::PackedStore128Frame {
                slot: slot_of(spill_slot).into(),
                byte_offset: 0,
            }
            && row.operands[0].virtual_register == victim
    }));
    assert!(instructions.iter().any(|row| {
        row.kind
            == Kind::PackedLoad128Frame {
                slot: slot_of(spill_slot).into(),
                byte_offset: 0,
            }
    }));
    assign(&environment, &spilled).unwrap();
}

#[test]
fn a_vector_register_typed_as_a_word_is_refused_instead_of_spilling_half() {
    // Vector promotion used to type these registers `f64`. Spilling by that type
    // would store only the low 8 bytes, so the spill refuses scratch that does
    // not state a whole 128-bit vector, and recovery never offers it.
    let (environment, selected) =
        seventeen_live_vectors(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64));
    let victim = VirtualRegisterId(0);
    assert!(!candidates(selected.plan(), 0).contains(&(0, victim)));
    assert_eq!(
        spill_value(&selected, victim, &environment).err(),
        Some(RuntimeSpillError::UnsupportedValue)
    );
}

#[test]
fn general_purpose_integer_scratch_spills_as_a_word_while_vector_class_word_scratch_refuses() {
    // Wide-width integer lowering produces 64-bit general-purpose scratch limbs
    // that must spill through an 8-byte slot under register pressure.
    let (environment, selected) = vector_through_bits(NativeTarget::linux_x64());
    let gpr_scratch = VirtualRegisterId(0);
    assert!(candidates(selected.plan(), 0).contains(&(0, gpr_scratch)));
    let spilled = spill_value(&selected, gpr_scratch, &environment)
        .expect("64-bit integer scratch in the general-purpose carrier class must spill");
    let instructions = &spilled.selected_plan().functions[0].blocks[0].instructions;
    assert!(
        instructions
            .iter()
            .any(|row| matches!(row.kind, Kind::Store64 { .. }))
            && instructions
                .iter()
                .any(|row| matches!(row.kind, Kind::Load64 { .. } | Kind::Load64Frame { .. }))
    );
    assign(&environment, &spilled).unwrap();

    // Negative twin: a vector-class scratch register typed as `u64` must still
    // be refused so spilling never truncates a 128-bit vector to 8 bytes.
    let (environment, vector_as_u64) = seventeen_live_vectors(unsigned(64));
    assert_eq!(
        spill_value(&vector_as_u64, VirtualRegisterId(0), &environment).err(),
        Some(RuntimeSpillError::UnsupportedValue)
    );
}

/// One 128-bit value moves from a word into its vector class and back. Only
/// the target differs between the twins.
fn vector_through_bits_in_environment(
    environment: &ValidatedTargetRegisterEnvironment,
) -> SelectedProgram {
    let keys = environment.selected_keys();
    let to_vector = keys.bits_to_float64.unwrap();
    let to_word = keys.float64_to_bits.unwrap();
    let word_class = environment.constraint(to_vector).unwrap().operands[0].class;
    let vector_class = environment.constraint(to_vector).unwrap().operands[1].class;
    let mut body = Body::new(environment);
    body.materialize_u64(7, 0);
    body.push(Kind::BitsToFloat64, to_vector, &[0, 1]);
    body.push(Kind::Float64ToBits, to_word, &[1, 2]);
    let registers = vec![
        scratch(0, word_class, unsigned(64)),
        scratch_at(1, vector_class, unsigned(128), SelectedInstructionId(1), 1),
        scratch_at(2, word_class, unsigned(64), SelectedInstructionId(2), 1),
    ];
    program(environment, Vec::new(), registers, body, Vec::new())
}

fn vector_through_bits(
    target: NativeTarget,
) -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    let environment = baseline_target_register_environment(target).unwrap();
    let selected = vector_through_bits_in_environment(&environment);
    (environment, selected)
}

#[test]
fn a_target_without_sixteen_byte_packed_moves_refuses_to_spill_a_vector() {
    // Targets with 16-byte packed moves spill the 128-bit vector through a
    // 16-byte slot; a synthetic environment without `packed_load_128`/
    // `packed_store_128` refuses the spill instead of falling back to 8 bytes.
    let spill_with = |environment: ValidatedTargetRegisterEnvironment| {
        let selected = vector_through_bits_in_environment(&environment);
        spill_value(&selected, VirtualRegisterId(1), &environment)
    };
    let x64_env = environment();
    let x64_spilled = spill_with(x64_env.clone()).unwrap();
    assert!(
        x64_spilled.selected_plan().functions[0]
            .local_storage_slots
            .iter()
            .any(|slot| slot.byte_size == 16)
    );
    let mut keys_without_packed = x64_env.selected_keys();
    keys_without_packed.packed_load_128 = None;
    keys_without_packed.packed_store_128 = None;
    keys_without_packed.packed_load_128_frame = None;
    keys_without_packed.packed_store_128_frame = None;
    let without_packed = x64_env.with_selected_keys_for_test(keys_without_packed);
    assert_eq!(
        spill_with(without_packed).err(),
        Some(RuntimeSpillError::UnsupportedValue)
    );
    // When only indirect 128-bit packed moves are declared (no direct frame forms),
    // spilling falls back to FrameAddress + PackedLoad128/PackedStore128.
    let mut keys_indirect_only = x64_env.selected_keys();
    keys_indirect_only.packed_load_128_frame = None;
    keys_indirect_only.packed_store_128_frame = None;
    let indirect_only = x64_env.with_selected_keys_for_test(keys_indirect_only);
    let indirect_spilled = spill_with(indirect_only).unwrap();
    let indirect_insts = &indirect_spilled.selected_plan().functions[0].blocks[0].instructions;
    assert!(
        indirect_insts
            .iter()
            .any(|row| row.kind == Kind::PackedStore128 { byte_offset: 0 })
            && indirect_insts
                .iter()
                .any(|row| row.kind == Kind::PackedLoad128 { byte_offset: 0 })
    );
}

/// A pointer to a local array stays live while every general-purpose register
/// holds another value, and is used once afterwards.
fn pointer_live_across_pressure(
    evidence: Option<SelectedMemoryAccessOrigin>,
    transport: Option<(PlaceId, u32)>,
) -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    let environment = environment();
    let keys = environment.selected_keys();
    let frame_address = keys.frame_address.unwrap();
    let materialize = keys.materialize_i64;
    let pointer_class = environment.constraint(frame_address).unwrap().operands[0].class;
    let values = homes_in(&environment, pointer_class) as u32;
    let array = match transport {
        Some((place, _)) => LocalStorageSlotId::StructuralBlockParameter {
            block: block_id(2),
            place,
        },
        None => LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        },
    };
    let mut body = Body::new(&environment);
    let offset = transport.map_or(0, |(_, offset)| offset);
    let pointer = body.local_address(array, offset, 0);
    let mut registers = vec![scratch(0, pointer_class, unsigned(64))];
    if let Some((place, byte_offset)) = transport {
        registers[0].origin = VirtualRegisterOrigin::AbiTransport {
            instruction: pointer,
            place,
            byte_offset,
        };
    }
    for value in 1..=values {
        body.push(
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(value.into()),
            },
            materialize,
            &[value],
        );
        registers.push(scratch(value, pointer_class, unsigned(64)));
    }
    // Each value is consumed by storing it through itself, so the values die
    // before the pointer's one use and leave a free register behind.
    for value in 1..=values {
        body.store_word(0, value, value);
    }
    body.store_word(0, 0, 0);
    let memory_accesses = if let Some(origin) = evidence {
        vec![memory_access(
            pointer,
            SelectedMemoryAccessRole::AddressLocal { slot: array },
            origin,
            transport.map_or(place_id(1), |(place, _)| place),
            offset,
            8,
        )]
    } else {
        Vec::new()
    };
    let slots = vec![make_slot(array, 8 + offset, 8)];
    let selected = program(&environment, slots, registers, body, memory_accesses);
    (environment, selected)
}

#[test]
fn constant_batch_preserves_sequential_victim_order_and_budget() {
    use super::runtime_rematerialization::constants::ConstantBatch;

    let environment = environment();
    let keys = environment.selected_keys();
    let class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let mut body = Body::new(&environment);
    let mut registers = Vec::new();
    for value in 0..64 {
        body.push(
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(value.into()),
            },
            keys.materialize_i64,
            &[value],
        );
        registers.push(scratch(value, class, unsigned(64)));
    }
    for address in (0..64).step_by(2) {
        body.store_word(0, address, address + 1);
    }
    let selected = program(&environment, Vec::new(), registers, body, Vec::new());
    let tree = dominance(&selected);
    let mut sequential = selected.clone();
    let mut batch = ConstantBatch::default();
    // Reverse both the store order and the two operands within each store.
    for register in (0..64).rev().map(VirtualRegisterId) {
        batch
            .try_push(&selected, 0, register, &environment, budget(), &tree)
            .unwrap();
        sequential.plan = rematerialize_selected_runtime_value(
            &sequential,
            0,
            register,
            &environment,
            budget(),
            &tree,
        )
        .unwrap()
        .shared_transformed();
    }
    assert_eq!(batch.finish(&selected, 0).transformed(), sequential.plan());

    // 97 instructions, one function, one use and one block cost 102 steps.
    // The next victim must also pay for the preceding insertion.
    let tight = OptimizationWorkBudget::new(1, 1, 102, 1, 1).unwrap();
    batch
        .try_push(
            &selected,
            0,
            VirtualRegisterId(0),
            &environment,
            tight,
            &tree,
        )
        .unwrap();
    assert!(
        batch
            .try_push(
                &selected,
                0,
                VirtualRegisterId(1),
                &environment,
                tight,
                &tree
            )
            .is_none()
    );
    let first = rematerialize_selected_runtime_value(
        &selected,
        0,
        VirtualRegisterId(0),
        &environment,
        tight,
        &tree,
    )
    .unwrap();
    assert_eq!(
        batch.finish(&selected, 0).transformed(),
        first.transformed()
    );
}

#[test]
fn a_frame_address_under_pressure_is_rematerialized_before_its_use_not_spilled() {
    assert_address_recovery(None);
}

#[test]
fn an_abi_transport_frame_address_retains_its_place_and_offset_after_recovery() {
    assert_address_recovery(Some((place_id(13), 8)));
}

fn assert_address_recovery(transport: Option<(PlaceId, u32)>) {
    let (environment, selected) = pointer_live_across_pressure(
        transport.map(|_| SelectedMemoryAccessOrigin::Block(block_id(1))),
        transport,
    );
    assert!(matches!(
        assign(&environment, &selected),
        Err(RegisterHomeError::NoCompatibleHome { function: 0, .. })
    ));
    let victim = VirtualRegisterId(0);
    assert!(candidates(selected.plan(), 0).contains(&(0, victim)));

    let rematerialized = rematerialize_value(&selected, victim, &environment).unwrap();
    let function = &rematerialized.selected_plan().functions[0];
    assert_eq!(
        function.local_storage_slots,
        selected.plan().functions[0].local_storage_slots
    );
    // Each use operand of the final store reads its own copy of the address,
    // defined just before the store by the same `FrameAddress`.
    let instructions = &function.blocks[0].instructions;
    let original = &instructions[0];
    assert_eq!(
        original,
        &selected.plan().functions[0].blocks[0].instructions[0]
    );
    assert_eq!(
        function.memory_accesses,
        selected.plan().functions[0].memory_accesses
    );
    let (last_store, before) = instructions.split_last().unwrap();
    let copies = &before[before.len() - last_store.operands.len()..];
    for (operand, copy) in last_store.operands.iter().zip(copies) {
        assert_eq!(
            (copy.kind, copy.constraint),
            (original.kind, original.constraint)
        );
        assert_eq!(copy.operands[0].access, RegisterOperandAccess::Def);
        let regenerated = copy.operands[0].virtual_register;
        assert_ne!(regenerated, victim);
        assert_eq!(operand.virtual_register, regenerated);
        assert_eq!(
            function.virtual_register(regenerated).unwrap().origin,
            match transport {
                Some((place, byte_offset)) => VirtualRegisterOrigin::AbiTransport {
                    instruction: copy.id,
                    place,
                    byte_offset,
                },
                None => scratch_origin(copy.id, 0),
            }
        );
    }

    assign(&environment, &rematerialized).unwrap();
}

#[test]
fn an_operation_owned_frame_address_keeps_its_one_instruction() {
    for transport in [None, Some((place_id(13), 8))] {
        // The row ties the address to its defining instruction's identity, which a
        // copy would not carry.
        let (environment, selected) = pointer_live_across_pressure(
            Some(SelectedMemoryAccessOrigin::Operation(operation_id(1))),
            transport,
        );
        assert_eq!(
            rematerialize_value(&selected, VirtualRegisterId(0), &environment).err(),
            Some(RuntimeRematerializationError::UnsupportedValue)
        );
    }
}

/// A loop can pass a descriptor back in the slot it already occupies.
/// Selection keeps the binding as evidence but emits no copy on that edge.
#[test]
fn a_resident_descriptor_edge_keeps_its_original_address_evidence() {
    use selected_instructions::{SelectedStructuralBinding, SelectedStructuralTransport};

    let target = block_id(2);
    let edge = edge_id(2);
    let place = place_id(13);
    let (environment, mut selected) = pointer_live_across_pressure(
        Some(SelectedMemoryAccessOrigin::Block(block_id(1))),
        Some((place, 0)),
    );
    let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
    let mut entry = function.blocks[0].clone();
    let ret = entry.terminator.clone();
    let successor = |role, block, structural_bindings| SelectedSuccessor {
        role,
        psi_edge: Some(edge),
        block: SelectedBlockId(block),
        source_target: target,
        bindings: Vec::new(),
        structural_bindings,
        structural_case: None,
        work: Vec::new(),
    };
    let jump = |id, successor| {
        jump_terminator(
            crate::allocation::rewrites::instruction(
                SelectedInstructionId(id),
                Kind::Jump,
                environment
                    .constraint(environment.selected_keys().jump)
                    .unwrap(),
                &[],
            ),
            successor,
        )
    };
    let first_free = selected_instructions::terminator_instruction(&ret).id.0 + 1;
    entry.terminator = jump(
        first_free,
        successor(SelectedSuccessorRole::Semantic, 1, vec![]),
    );
    let victim = VirtualRegisterId(0);
    let binding = SelectedStructuralBinding {
        semantic: operation_operands::values::AbstractStructuralBinding {
            parameter: place,
            argument: terminal_psi::StructuralArgument::whole(
                place,
                terminal_psi::StructuralAccess::SharedBorrow,
            ),
        },
        transport: SelectedStructuralTransport::WholeValue {
            argument: victim,
            source_byte_offset: 0,
            destination: function.local_storage_slots[0].id,
            byte_size: 8,
            alignment: 8,
        },
        source_indices: vec![],
    };
    // Other bindings may still need work on this edge.
    let unrelated = crate::allocation::rewrites::instruction(
        SelectedInstructionId(first_free + 2),
        materialize_u64_kind(0),
        environment
            .constraint(environment.selected_keys().materialize_i64)
            .unwrap(),
        &[VirtualRegisterId(function.virtual_registers.len() as u32)],
    );
    function.virtual_registers.push(VirtualRegister {
        origin: scratch_origin(unrelated.id, 0),
        ..scratch(
            unrelated.operands[0].virtual_register.0,
            unrelated.operands[0].class,
            unsigned(64),
        )
    });
    let transfer = make_block(
        SelectedBlockId(1),
        SelectedBlockOrigin::EdgeTransfer { edge, target },
        vec![unrelated],
        jump(
            first_free + 1,
            successor(
                SelectedSuccessorRole::EdgeTransferContinuation,
                2,
                vec![binding],
            ),
        ),
    );
    let end = make_block(
        SelectedBlockId(2),
        SelectedBlockOrigin::Source(target),
        vec![],
        ret,
    );
    function.blocks = vec![entry, transfer.clone(), end].into();
    assert!(matches!(
        assign(&environment, &selected),
        Err(RegisterHomeError::NoCompatibleHome { .. })
    ));
    let recovered = rematerialize_value(&selected, victim, &environment).unwrap();
    assert_eq!(recovered.selected_plan().functions[0].blocks[1], transfer);
    assign(&environment, &recovered).unwrap();

    let spilled = spill_value(&selected, victim, &environment).unwrap();
    assert_eq!(spilled.selected_plan().functions[0].blocks[1], transfer);
    assign(&environment, &spilled).unwrap();

    let mut term = transfer.terminator.clone();
    let SelectedTerminator::Jump { successor, .. } = &mut term else {
        panic!("expected Jump terminator");
    };
    let SelectedStructuralTransport::WholeValue {
        source_byte_offset, ..
    } = &mut successor.structural_bindings[0].transport
    else {
        panic!("expected WholeValue structural transport");
    };
    *source_byte_offset = 8;
    Arc::make_mut(&mut selected.plan).functions[0]
        .blocks
        .replace_block_contents(1, transfer.instructions, term);
    assert_eq!(
        rematerialize_value(&selected, victim, &environment).err(),
        Some(RuntimeRematerializationError::UnsupportedUse)
    );
    assert_eq!(
        spill_value(&selected, victim, &environment).err(),
        Some(RuntimeSpillError::UnsupportedUse)
    );
}

/// The dominator tree must answer exactly what "every path from the entry to
/// `block` passes through `anchor`" means, including on a loop and for a block
/// the entry never reaches.
#[test]
fn block_dominance_matches_paths_that_avoid_the_anchor() {
    // 0 -> {1, 2}; 1 -> 3; 2 -> 3; 3 -> {4, 1}; 4 returns; 5 -> 3 is unreachable.
    let edges: [&[u32]; 6] = [&[1, 2], &[3], &[3], &[4, 1], &[], &[3]];
    let environment = environment();
    let return_row = environment
        .constraint(environment.selected_keys().return_unit)
        .unwrap();
    let successor = |block: u32| {
        semantic_successor(
            Some(EdgeId::new(u64::from(block) + 1).unwrap()),
            SelectedBlockId(block),
            BlockId::new(u64::from(block) + 1).unwrap(),
            Vec::new(),
        )
    };
    let blocks: Vec<SelectedBlock> = edges
        .iter()
        .enumerate()
        .map(|(index, targets)| {
            let instruction = crate::allocation::rewrites::instruction(
                SelectedInstructionId(index as u32),
                Kind::ReturnUnit,
                return_row,
                &[],
            );
            let terminator = match **targets {
                [] => return_terminator(instruction, edge_id(99)),
                [only] => jump_terminator(instruction, successor(only)),
                [first, second] => SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero: successor(first),
                    when_zero: successor(second),
                },
                ref other => panic!("unexpected outgoing edge count {}", other.len()),
            };
            make_block(
                SelectedBlockId(index as u32),
                SelectedBlockOrigin::Source(block_id(index as u64 + 1)),
                Vec::new(),
                terminator,
            )
        })
        .collect();
    let (_, selected) = pointer_live_across_pressure(None, None);
    let mut function = selected.plan().functions[0].clone();
    function.blocks = blocks.into();
    let dominance = BlockDominance::of_function(0, &function).unwrap();

    let reaches_avoiding = |avoid: Option<usize>, target: usize| {
        let mut seen = [false; 6];
        let mut pending = vec![0usize];
        while let Some(block) = pending.pop() {
            if Some(block) == avoid || seen[block] {
                continue;
            }
            seen[block] = true;
            pending.extend(edges[block].iter().map(|&next| next as usize));
        }
        seen[target]
    };
    for anchor in 0..edges.len() {
        for block in 0..edges.len() {
            let expected = reaches_avoiding(None, block)
                && (anchor == block || !reaches_avoiding(Some(anchor), block));
            assert_eq!(
                dominance.dominates(anchor, block),
                expected,
                "{anchor} dominates {block}"
            );
        }
    }
}

/// On AArch64, `FrameAddress`, `Load64`, and `Store` have no unit-write
/// clobbers, so shared reloads inside a straight-line basic block span from
/// the first use all the way to the last use. When more values than allocatable
/// GPRs are all used twice across the same block, shared-reload spills do not
/// reduce peak pressure across the gap; retrying recovery with
/// `RuntimeSpillSpanPolicy::PerUse` emits short per-use reloads and succeeds.
#[test]
fn aarch64_intra_block_shared_reload_pressure_recovers_via_per_use_spills() {
    let fixture = SpillFixture::for_target(NativeTarget::linux_arm64());
    let allocatable_gprs = homes_in(&fixture.environment, fixture.gpr_class);
    let value_count = (allocatable_gprs + 2) as u32;

    let slots_ids = [inlined_slot(0), inlined_slot(1), inlined_slot(2)];
    let mut body = fixture.body();
    let mut registers = Vec::new();
    for (register_id, slot) in slots_ids.into_iter().enumerate() {
        body.local_address(slot, 0, register_id as u32);
        registers.push(fixture.gpr_scratch(register_id as u32));
    }
    let first_value_register = 3u32;
    for index in 0..value_count {
        let register = first_value_register + index;
        let instruction_id = body.load64(8 * index, 0, register);
        registers.push(plain_virtual_register(
            VirtualRegisterId(register),
            unsigned(64),
            fixture.gpr_class,
            VirtualRegisterOrigin::StructuralObservation {
                instruction: instruction_id,
                place: place_id(1),
                byte_offset: 8 * index,
            },
        ));
    }
    for destination_pointer in [1u32, 2u32] {
        for index in 0..value_count {
            body.store_word(8 * index, destination_pointer, first_value_register + index);
        }
    }
    let byte_size = 8 * value_count;
    let slots = slots_ids
        .into_iter()
        .map(|id| make_slot(id, byte_size, 8))
        .collect();
    let selected = fixture.single_block(slots, registers, body, Vec::new());

    let initial_err = fixture.assign(&selected).unwrap_err();
    assert!(matches!(
        initial_err,
        RegisterHomeError::NoCompatibleHome { function: 0, .. }
    ));

    let victim = VirtualRegisterId(first_value_register);
    let (per_use_spilled, _) = fixture
        .spill_with_policy(&selected, victim, RuntimeSpillSpanPolicy::PerUse)
        .unwrap();
    let spill_loads = per_use_spilled.selected_plan().functions[0].blocks[0]
        .instructions
        .iter()
        .filter(|inst| {
            matches!(
                inst.kind,
                Kind::Load64Frame {
                    slot: packed,
                    ..
                } if matches!(packed.expand(), selected_instructions::FrameStorageSlotId::Local(LocalStorageSlotId::Spill {register}) if register == victim)
            )
        })
        .count();
    assert_eq!(spill_loads, 2, "expected one dedicated reload per use");

    let recovered = fixture.recover_after_failure(selected, initial_err);
    assert!(
        recovered.is_ok(),
        "expected PerUse fallback recovery to succeed on AArch64, got: {:?}",
        recovered.err()
    );
}

#[test]
fn abi_transport_and_scratch_materialize_i64_rematerialize_unless_memory_access_present() {
    let fixture = SpillFixture::linux_x64();
    let slot = inlined_slot(0);
    let build_case = |origin: VirtualRegisterOrigin, with_access: bool| -> SelectedProgram {
        let mut body = fixture.body();
        body.local_address(slot, 0, 0);
        let immediate_instruction = body.materialize_u64(24, 1);
        body.store_word(0, 0, 1);
        body.store_word(8, 0, 1);
        body.load64(0, 0, 2);
        let registers = vec![
            fixture.gpr_scratch(0),
            plain_virtual_register(
                VirtualRegisterId(1),
                unsigned(64),
                fixture.gpr_class,
                origin,
            ),
            fixture.gpr_scratch(2),
        ];
        let accesses = with_access
            .then(|| {
                memory_access(
                    immediate_instruction,
                    SelectedMemoryAccessRole::ReadPlace,
                    SelectedMemoryAccessOrigin::Operation(operation_id(1)),
                    place_id(1),
                    0,
                    8,
                )
            })
            .into_iter()
            .collect();
        fixture.single_block(vec![make_slot(slot, 16, 8)], registers, body, accesses)
    };

    let abi_origin = VirtualRegisterOrigin::AbiTransport {
        instruction: SelectedInstructionId(1),
        place: place_id(1),
        byte_offset: 0,
    };
    let remat_abi = fixture.rematerialize(&build_case(abi_origin, false), VirtualRegisterId(1));
    assert!(
        remat_abi.is_ok(),
        "expected AbiTransport MaterializeI64 to rematerialize, got: {:?}",
        remat_abi.err()
    );

    let remat_scratch = fixture.rematerialize(
        &build_case(scratch_origin(SelectedInstructionId(1), 0), false),
        VirtualRegisterId(1),
    );
    assert!(
        remat_scratch.is_ok(),
        "expected InstructionScratch MaterializeI64 to rematerialize, got: {:?}",
        remat_scratch.err()
    );

    assert_eq!(
        fixture
            .rematerialize(&build_case(abi_origin, true), VirtualRegisterId(1))
            .unwrap_err(),
        RuntimeRematerializationError::UnsupportedValue
    );
}

#[test]
fn materialize_i64_rematerializes_across_fixed_view_uses() {
    let fixture = SpillFixture::linux_x64();
    let physical = fixture.environment.physical().model();
    let allocatable_views: Vec<_> = physical
        .classes
        .iter()
        .find(|row| row.id == fixture.gpr_class)
        .unwrap()
        .views
        .iter()
        .copied()
        .filter(|view_id| {
            physical
                .views
                .get(usize::from(view_id.0))
                .is_some_and(|view| view.allocatable)
        })
        .take(2)
        .collect();
    assert_eq!(allocatable_views.len(), 2);

    let immediate_register = 0u32;
    let mut body = fixture.body();
    body.materialize_u64(1u128 << 26, immediate_register);
    body.store_word(0, immediate_register, immediate_register);
    body.instructions[1].operands[0].fixed_view = Some(allocatable_views[0]);
    body.instructions[1].operands[1].fixed_view = Some(allocatable_views[1]);
    body.store_word(8, immediate_register, immediate_register);
    body.instructions[2].operands[0].fixed_view = Some(allocatable_views[0]);
    body.instructions[2].operands[1].fixed_view = Some(allocatable_views[0]);

    let selected = fixture.single_block(
        Vec::new(),
        vec![fixture.gpr_scratch(immediate_register)],
        body,
        Vec::new(),
    );
    let remat = fixture
        .rematerialize(&selected, VirtualRegisterId(immediate_register))
        .expect("MaterializeI64 with fixed_view uses must rematerialize");

    let stores: Vec<_> = remat.transformed().functions[0].blocks[0]
        .instructions
        .iter()
        .filter(|inst| matches!(inst.kind, Kind::Store { .. }))
        .collect();
    assert_eq!(stores.len(), 2);
    assert_ne!(
        stores[0].operands[0].virtual_register,
        VirtualRegisterId(immediate_register)
    );
    assert_ne!(
        stores[0].operands[1].virtual_register,
        VirtualRegisterId(immediate_register)
    );
    assert_ne!(
        stores[0].operands[0].virtual_register,
        stores[0].operands[1].virtual_register
    );
    assert_ne!(
        stores[1].operands[0].virtual_register,
        VirtualRegisterId(immediate_register)
    );
    assert_eq!(
        stores[1].operands[0].virtual_register,
        stores[1].operands[1].virtual_register
    );
}

#[test]
fn materialize_i64_rematerializes_across_edge_transfer_arguments() {
    use selected_instructions::SelectedValueTransport;

    let fixture = SpillFixture::linux_x64();
    let imm_reg = VirtualRegisterId(0);
    let parameter_register = VirtualRegisterId(1);

    let build_edge_prog = |arg_value: ValueId| -> SelectedProgram {
        let blocks = vec![
            source_block(
                0,
                1,
                vec![fixture.materialize_u64(0, 1u128 << 30, imm_reg)],
                fixture.jump_terminator(
                    1,
                    continuation_successor(
                        1,
                        1,
                        2,
                        vec![register_binding(
                            arg_value,
                            value_id(2),
                            unsigned(64),
                            imm_reg,
                            parameter_register,
                        )],
                    ),
                ),
            ),
            source_block(1, 2, Vec::new(), fixture.return_terminator(2, 2)),
        ];
        let registers = vec![
            fixture.gpr_node_result(imm_reg, 0, 1, 1, 0),
            fixture.gpr_parameter(parameter_register, 2, 1, 0, 2),
        ];
        fixture.program_from_blocks(Vec::new(), registers, Vec::new(), blocks)
    };

    let remat = fixture
        .rematerialize(&build_edge_prog(value_id(1)), imm_reg)
        .expect("MaterializeI64 passed in edge transfer must rematerialize");
    let b0 = &remat.transformed().functions[0].blocks[0];
    assert_eq!(b0.instructions.len(), 2);
    let SelectedTerminator::Jump { successor, .. } = &b0.terminator else {
        panic!("expected Jump terminator");
    };
    let SelectedValueTransport::Registers { argument, .. } = successor.bindings[0].transport else {
        panic!("expected Registers transport");
    };
    assert_ne!(argument, imm_reg);
    assert_eq!(b0.instructions[1].operands[0].virtual_register, argument);

    assert_eq!(
        fixture
            .rematerialize(&build_edge_prog(value_id(99)), imm_reg)
            .unwrap_err(),
        RuntimeRematerializationError::UnsupportedUse
    );
}

#[test]
fn flag_only_clobbers_preserve_gpr_shared_reload_while_gpr_clobber_closes_span() {
    let fixture = SpillFixture::linux_x64();
    let mul_key = fixture.keys.multiply_i64;
    let mul_row = fixture.row(mul_key);
    assert!(
        !mul_row.implicit_defs.is_empty() || !mul_row.clobbers.is_empty(),
        "expected x86-64 WrappingMultiplyI64 to record flag writes"
    );

    let slot = inlined_slot(0);
    let build_prog = |clobber_gpr: bool| -> SelectedProgram {
        let mut body = fixture.body();
        body.local_address(slot, 0, 0);
        body.load64(0, 0, 1);
        body.load64(8, 0, 2);
        body.store_word(16, 0, 1);
        body.push(Kind::WrappingMultiplyI64, mul_key, &[2, 2, 3]);
        if clobber_gpr {
            let physical = fixture.environment.physical().model();
            let gpr_unit = physical
                .classes
                .iter()
                .find(|class| class.id == fixture.gpr_class)
                .and_then(|class| class.views.first())
                .and_then(|view| physical.views.get(usize::from(view.0)))
                .and_then(|view| view.units.first().copied())
                .unwrap();
            body.instructions
                .last_mut()
                .unwrap()
                .clobbers
                .push(gpr_unit);
        }
        body.store_word(24, 0, 1);
        let registers = vec![
            fixture.gpr_scratch(0),
            plain_virtual_register(
                VirtualRegisterId(1),
                unsigned(64),
                fixture.gpr_class,
                VirtualRegisterOrigin::StructuralObservation {
                    instruction: SelectedInstructionId(1),
                    place: place_id(1),
                    byte_offset: 0,
                },
            ),
            fixture.gpr_scratch(2),
            fixture.gpr_scratch(3),
        ];
        fixture.single_block(vec![make_slot(slot, 32, 8)], registers, body, Vec::new())
    };

    let spilled_shared = fixture
        .spill(&build_prog(false), VirtualRegisterId(1))
        .unwrap();
    assert_eq!(
        count_load64_frame(&spilled_shared.selected_plan().functions[0].blocks[0]),
        1,
        "flag-only intervening op must not break GPR shared reload span"
    );

    let spilled_split = fixture
        .spill(&build_prog(true), VirtualRegisterId(1))
        .unwrap();
    assert_eq!(
        count_load64_frame(&spilled_split.selected_plan().functions[0].blocks[0]),
        2,
        "intervening GPR unit clobber must close shared reload span under UnitWriteBounded"
    );
}

#[test]
fn pre_legality_no_candidate_views_recovers_packed_vector_and_refuses_unspillable_scratch() {
    use crate::RegisterAllocationError;
    use crate::allocation::analyses::{
        AllocationLegalityError, AllocatorAvailabilityRequirement,
        OptimizedAllocationLegalityCustodyError, SelectedOptimizationInput,
        SelectedOptimizationRecord, stage_optimized_allocation_legality,
        stage_optimized_live_ranges, stage_optimized_liveness,
    };
    use crate::allocation::assignment::recovery::recover_without_candidate_views;
    use crate::allocation::assignment::runtime_spill::RuntimeSpillAllocationError;
    use crate::allocation::output::StagedAllocation;
    use crate::allocation::publication_validation;
    use optimization_core::OptimizationSelections;
    use selected_instructions::{SelectedCallTarget, StagedOptimizedCustodyCore};

    let build_ranges = |vector_type: ScalarType, machines: u64| {
        let fixture = SpillFixture::linux_x64();
        let load = fixture.keys.packed_load_128.unwrap();
        let store = fixture.keys.packed_store_128.unwrap();
        let frame_address = fixture.keys.frame_address.unwrap();
        let vector_class = fixture.row(load).operands[1].class;
        let pointer_class = fixture.row(frame_address).operands[0].class;
        let array = inlined_slot(0);
        let mut body = fixture.body();
        body.local_address(array, 0, 1);
        body.push(Kind::PackedLoad128 { byte_offset: 0 }, load, &[1, 0]);
        body.push(Kind::PackedStore128 { byte_offset: 0 }, store, &[1, 0]);
        body.push(
            Kind::CallUnit {
                target: SelectedCallTarget::Machine(machine_id(1)),
            },
            fixture.keys.call_unit[0],
            &[],
        );
        body.local_address(array, 16, 2);
        body.push(Kind::PackedStore128 { byte_offset: 16 }, store, &[2, 0]);
        let registers = vec![
            scratch_at(0, vector_class, vector_type, SelectedInstructionId(1), 1),
            scratch_at(1, pointer_class, unsigned(64), SelectedInstructionId(0), 0),
            scratch_at(2, pointer_class, unsigned(64), SelectedInstructionId(4), 0),
        ];
        let mut selected =
            fixture.single_block(vec![make_slot(array, 32, 16)], registers, body, Vec::new());
        let template = &selected.plan.functions[0];
        let functions: Vec<_> = (1..=machines)
            .map(|identity| {
                let mut function = template.clone();
                Arc::make_mut(&mut function.contracts).machine = machine_id(identity);
                function
            })
            .collect();
        Arc::make_mut(&mut selected.plan).functions = functions.into();
        let selections = OptimizationSelections::default();
        let custody = StagedOptimizedCustodyCore {
            psi: selected.plan().psi,
            target: selected.plan().target,
            entry: selected.plan().entry,
            selection: selections.identity(),
            budget_per_pass: budget(),
            optimization_unit: selected.optimization_unit,
            work_schedule: selected.work_schedule,
            register_environment: fixture.environment.identity(),
        };
        let input = SelectedOptimizationInput {
            program: selected,
            custody,
            register_environment: fixture.environment.clone(),
            selections,
            budget_per_pass: budget(),
            record: SelectedOptimizationRecord::default(),
        };
        let liveness = stage_optimized_liveness(input).unwrap();
        let ranges = stage_optimized_live_ranges(liveness).unwrap();
        let availability = allocator_availability(&fixture.environment);
        (ranges, availability)
    };

    let (strict_ranges, _) = build_ranges(unsigned(128), 1);
    assert!(matches!(
        stage_optimized_allocation_legality(
            strict_ranges,
            AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews,
        ),
        Err(OptimizedAllocationLegalityCustodyError::Analysis(
            AllocationLegalityError::NoCandidateViews {
                function: 0,
                register: 0,
                ..
            }
        ))
    ));

    let (pos_ranges, pos_availability) = build_ranges(unsigned(128), 1);
    let staged = recover_without_candidate_views(
        pos_ranges,
        pos_availability,
        Vec::new(),
        Default::default(),
        true,
    )
    .unwrap();
    let StagedAllocation::RuntimeSpill(alloc) = staged else {
        panic!("expected RuntimeSpill allocation");
    };
    assert_eq!(
        publication_validation::validate(&alloc.project_allocation(), &[]),
        Ok(())
    );
    let recovered_fn = &alloc.last.rewrite.transformed().functions[0];
    assert!(
        recovered_fn
            .local_storage_slots
            .iter()
            .any(|slot| slot.id == spill_slot(VirtualRegisterId(0)))
    );
    assert!(
        recovered_fn.blocks[0]
            .instructions
            .iter()
            .any(|inst| { matches!(inst.kind, Kind::PackedLoad128Frame { byte_offset: 0, .. }) }),
        "expected PackedLoad128Frame reload after clobbering CallUnit"
    );

    let recover_batch = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let (ranges, availability) = build_ranges(unsigned(128), 8);
                let staged = recover_without_candidate_views(
                    ranges,
                    availability,
                    Vec::new(),
                    Default::default(),
                    true,
                )
                .unwrap();
                let StagedAllocation::RuntimeSpill(allocation) = staged else {
                    panic!("expected runtime spill recovery");
                };
                publication_validation::validate(&allocation.project_allocation(), &[]).unwrap();
                allocation.homes.plan().clone()
            })
    };
    assert_eq!(recover_batch(1), recover_batch(3));

    let (neg_ranges, neg_availability) =
        build_ranges(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64), 1);
    let error = recover_without_candidate_views(
        neg_ranges,
        neg_availability,
        Vec::new(),
        Default::default(),
        true,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        RegisterAllocationError::RuntimeSpill(RuntimeSpillAllocationError::Legality(
            AllocationLegalityError::NoCandidateViews {
                function: 0,
                register: 0,
                ..
            }
        ))
    ));
}

/// Local structural-case edge transfers emit a target `FrameAddress` whose
/// `implicit_uses` (stack pointer) and `clobbers` (x86-64 condition flags)
/// come from the target register environment, followed by width-matched loads
/// (`Load8` for `Boolean`, `Load8` + `SignExtendI8` for `i8`, `Load64` for `u64`).
/// Spilling any resulting block parameter must accept those real target
/// constraints (even after the incoming case-payload load was itself spilled),
/// while refusing mismatched `FrameAddress` clobbers or load widths.
#[test]
fn local_structural_case_payload_parameters_spill_across_widths_and_refuse_mismatched_producer() {
    use selected_instructions::{
        SelectedCaseDispatchSource, SelectedCasePayloadBinding, SelectedCasePayloadTransport,
        SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        SelectedStructuralCaseEdge,
    };
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, StructuralCaseId, StructuralFieldId,
    };
    use target_vocabulary::{LegalizedStructuralCasePayload, LegalizedValueDefinition};

    let signed8 = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
    let closed_i8 =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 8).unwrap());
    let closed_u64 =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let fixture = SpillFixture::for_target(target);
        let frame_address = fixture.keys.frame_address.unwrap();
        let load8 = fixture.keys.load8.unwrap();
        let load64 = fixture.keys.load64.unwrap();

        let edge = edge_id(2);
        let target_block_id = block_id(2);
        let place = place_id(1);
        let case_slot = structural_slot(3, 1);
        let sink_slot = inlined_slot(0);
        let edge_prov = || {
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                edges: vec![edge],
                ..Default::default()
            })
        };
        let edge_inst = |id, kind, key, regs: &[VirtualRegisterId]| {
            fixture.instruction_with_provenance(id, kind, key, regs, edge_prov())
        };
        let payload_binding =
            |field: u64,
             offset: u32,
             value: u64,
             scalar_type: ClosedScalarType,
             position: u16,
             argument: VirtualRegisterId,
             parameter: VirtualRegisterId| SelectedCasePayloadBinding {
                semantic: LegalizedStructuralCasePayload {
                    field: StructuralFieldId::new(field).unwrap(),
                    field_byte_offset: offset,
                    parameter: LegalizedValueDefinition {
                        value: value_id(value),
                        scalar_type,
                        definition_site: ValueDefinitionSite::BlockParameter {
                            block: target_block_id,
                            position: position.into(),
                        },
                    },
                },
                transport: SelectedCasePayloadTransport::Registers {
                    argument,
                    parameter,
                },
            };

        let boolean_parameter = VirtualRegisterId(0);
        let i8_param = VirtualRegisterId(1);
        let u64_param = VirtualRegisterId(2);
        let boolean_address = VirtualRegisterId(3);
        let bool_load = VirtualRegisterId(4);
        let i8_addr = VirtualRegisterId(5);
        let i8_raw = VirtualRegisterId(6);
        let i8_ext = VirtualRegisterId(7);
        let u64_addr = VirtualRegisterId(8);
        let u64_load = VirtualRegisterId(9);
        let sink_address = VirtualRegisterId(10);

        let build_program = |corrupt_frame_clobber: bool, corrupt_bool_load_width: bool| {
            let case_fa = |id, dest| {
                edge_inst(
                    id,
                    Kind::FrameAddress {
                        slot: slot_of(case_slot).into(),
                        byte_offset: 0,
                    },
                    frame_address,
                    &[dest],
                )
            };
            let mut fa_bool = case_fa(1, boolean_address);
            if corrupt_frame_clobber {
                let extra_unit = fixture.environment.physical().model().units[0].id;
                if !fa_bool.clobbers.contains(&extra_unit) {
                    fa_bool.clobbers.push(extra_unit);
                }
            }
            let (bool_load_kind, bool_load_key) = if corrupt_bool_load_width {
                (
                    Kind::Load32 { byte_offset: 8 },
                    fixture.keys.load32.unwrap(),
                )
            } else {
                (Kind::Load8 { byte_offset: 8 }, load8)
            };
            let mut continuation = continuation_successor(2, 2, 2, Vec::new());
            continuation.structural_case = Some(SelectedStructuralCaseEdge {
                source: SelectedCaseDispatchSource::Local { slot: case_slot },
                case: StructuralCaseId::new(1).unwrap(),
                case_tag: 0,
                payloads: vec![
                    payload_binding(
                        1,
                        8,
                        59,
                        ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        0,
                        bool_load,
                        boolean_parameter,
                    ),
                    payload_binding(2, 9, 60, closed_i8, 1, i8_ext, i8_param),
                    payload_binding(3, 16, 61, closed_u64, 2, u64_load, u64_param),
                ],
                cleanup_actions: Vec::new(),
            });

            let blocks = vec![
                source_block(
                    0,
                    1,
                    Vec::new(),
                    fixture.jump_terminator(
                        0,
                        semantic_successor(
                            Some(edge),
                            SelectedBlockId(1),
                            target_block_id,
                            Vec::new(),
                        ),
                    ),
                ),
                edge_transfer_block(
                    1,
                    2,
                    2,
                    vec![
                        fa_bool,
                        edge_inst(
                            2,
                            bool_load_kind,
                            bool_load_key,
                            &[boolean_address, bool_load],
                        ),
                        case_fa(3, i8_addr),
                        edge_inst(4, Kind::Load8 { byte_offset: 9 }, load8, &[i8_addr, i8_raw]),
                        edge_inst(
                            5,
                            Kind::SignExtendI8,
                            fixture.keys.copy_i64,
                            &[i8_raw, i8_ext],
                        ),
                        case_fa(6, u64_addr),
                        edge_inst(
                            7,
                            Kind::Load64 { byte_offset: 16 },
                            load64,
                            &[u64_addr, u64_load],
                        ),
                    ],
                    fixture.jump_terminator(8, continuation),
                ),
                source_block(
                    2,
                    2,
                    vec![
                        fixture.frame_address(9, sink_slot, 0, sink_address),
                        fixture.store_bytes(10, 0, 1, sink_address, boolean_parameter),
                        fixture.store_bytes(11, 1, 1, sink_address, i8_param),
                        fixture.store_bytes(12, 8, 8, sink_address, u64_param),
                    ],
                    fixture.return_terminator(13, 9),
                ),
            ];
            let abi_transport = |reg, scalar_type, inst_id, byte_offset| {
                fixture.abi_transport_gpr(reg, scalar_type, inst_id, place, byte_offset, None)
            };
            let struct_obs = |reg, scalar_type, inst_id, byte_offset| {
                plain_virtual_register(
                    reg,
                    scalar_type,
                    fixture.gpr_class,
                    VirtualRegisterOrigin::StructuralObservation {
                        instruction: SelectedInstructionId(inst_id),
                        place,
                        byte_offset,
                    },
                )
            };
            let virtual_registers = vec![
                fixture.gpr_parameter_typed(
                    boolean_parameter,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    59,
                    2,
                    0,
                    2,
                ),
                fixture.gpr_parameter_typed(i8_param, signed8, 60, 2, 1, 2),
                fixture.gpr_parameter(u64_param, 61, 2, 2, 2),
                abi_transport(boolean_address, unsigned(64), 1, 0),
                struct_obs(
                    bool_load,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    2,
                    8,
                ),
                abi_transport(i8_addr, unsigned(64), 3, 0),
                struct_obs(i8_raw, signed8, 4, 9),
                abi_transport(i8_ext, signed8, 5, 9),
                abi_transport(u64_addr, unsigned(64), 6, 0),
                struct_obs(u64_load, unsigned(64), 7, 16),
                fixture.gpr_scratch_at(sink_address, 9, 0),
            ];
            let memory_accesses = vec![
                memory_access(
                    SelectedInstructionId(2),
                    SelectedMemoryAccessRole::ReadPlace,
                    SelectedMemoryAccessOrigin::Edge(edge),
                    place,
                    8,
                    1,
                ),
                memory_access(
                    SelectedInstructionId(4),
                    SelectedMemoryAccessRole::ReadPlace,
                    SelectedMemoryAccessOrigin::Edge(edge),
                    place,
                    9,
                    1,
                ),
                memory_access(
                    SelectedInstructionId(7),
                    SelectedMemoryAccessRole::ReadPlace,
                    SelectedMemoryAccessOrigin::Edge(edge),
                    place,
                    16,
                    8,
                ),
            ];
            fixture.program_from_blocks(
                vec![make_slot(case_slot, 32, 8), make_slot(sink_slot, 16, 8)],
                virtual_registers,
                memory_accesses,
                blocks,
            )
        };

        let base = build_program(false, false);
        for victim in [boolean_parameter, i8_param, u64_param] {
            let spilled = fixture.spill(&base, victim).unwrap();
            fixture.assign(&spilled).unwrap();
        }

        let argument_spilled = fixture.spill(&base, bool_load).unwrap();
        let parameter_after_argument = fixture.spill(&argument_spilled, boolean_parameter).unwrap();
        fixture.assign(&parameter_after_argument).unwrap();

        assert_eq!(
            fixture
                .spill(&build_program(true, false), boolean_parameter)
                .err(),
            Some(RuntimeSpillError::UnsupportedUse)
        );
        assert_eq!(
            fixture
                .spill(&build_program(false, true), boolean_parameter)
                .err(),
            Some(RuntimeSpillError::UnsupportedValue)
        );
    }
}

#[test]
fn frame_address_spill_retains_the_initializing_byte_destination() {
    let fixture = SpillFixture::linux_x64();
    for (kind, key, destination_operand) in [
        (Kind::CopyBytes, fixture.keys.copy_bytes.unwrap(), 1),
        (
            Kind::VectorCopyBytes,
            fixture.keys.vector_copy_bytes.unwrap(),
            1,
        ),
        (Kind::StreamingCopy, fixture.keys.streaming_copy.unwrap(), 1),
        (Kind::ZeroBytes, fixture.keys.zero_bytes.unwrap(), 0),
        (
            Kind::VectorZeroBytes,
            fixture.keys.vector_zero_bytes.unwrap(),
            0,
        ),
    ] {
        check_initializing_byte_destination(kind, key, destination_operand);
    }
}

fn check_initializing_byte_destination(
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    destination_operand: usize,
) {
    let fixture = SpillFixture::linux_x64();
    let operation = operation_id(1);
    let place = place_id(1);
    let destination_slot = structural_slot(1, 1);
    let source_slot = inlined_slot(0);
    let victim = VirtualRegisterId(0);
    for destination in [true, false] {
        let mut body = fixture.body();
        let address = body.local_address(destination_slot, 0, victim.0);
        body.local_address(source_slot, 0, 1);
        body.materialize_u64(64, 2);
        let mut operands = if destination_operand == 1 {
            vec![1, victim.0, 2, 3, 4]
        } else {
            vec![victim.0, 2, 3]
        };
        if !destination {
            operands.swap(0, 1);
        }
        let initializer = body.push(kind, key, &operands);
        let late_store = body.store_word(0, victim.0, 2);
        let mut registers: Vec<_> = (0..4 + destination_operand as u32)
            .map(|register| fixture.gpr_scratch(register))
            .collect();
        registers[0].origin = VirtualRegisterOrigin::AbiTransport {
            instruction: address,
            place,
            byte_offset: 0,
        };
        for (operand, &register) in operands.iter().enumerate().skip(2 + destination_operand) {
            registers[register as usize].origin = scratch_origin(initializer, operand as u16);
        }
        let slots = [destination_slot, source_slot]
            .into_iter()
            .map(|id| make_slot(id, 64, 8))
            .collect();
        let write = memory_access(
            initializer,
            SelectedMemoryAccessRole::WritePlace,
            SelectedMemoryAccessOrigin::Operation(operation),
            place,
            0,
            64,
        );
        let evidence = vec![
            SelectedMemoryAccess {
                instruction: address,
                role: SelectedMemoryAccessRole::AddressLocal {
                    slot: destination_slot,
                },
                ..write
            },
            write,
        ];
        let selected = fixture.single_block(slots, registers, body, evidence);
        let result = fixture.spill(&selected, victim);
        if !destination {
            assert!(matches!(result, Err(RuntimeSpillError::UnsupportedUse)));
            continue;
        }
        let rewrite = result.unwrap();
        let function = &rewrite.transformed().functions[0];
        assert_eq!(
            function.memory_accesses,
            selected.plan.functions[0].memory_accesses
        );
        let instructions = &function.blocks[0].instructions;
        let rewritten_initializer = instructions
            .iter()
            .find(|inst| inst.id == initializer)
            .unwrap();
        let rewritten_store = instructions
            .iter()
            .find(|inst| inst.id == late_store)
            .unwrap();
        assert_eq!(
            rewritten_initializer.operands[destination_operand].virtual_register,
            victim
        );
        assert_ne!(rewritten_store.operands[0].virtual_register, victim);
        fixture.assign(&rewrite).unwrap();
    }
}

fn build_batched_local_addresses(
    fixture: &SpillFixture,
    count: u32,
    seed_immediate: u128,
    duplicate_first_write: bool,
) -> SelectedProgram {
    let mut body = fixture.body();
    let mut slots = Vec::new();
    let mut registers = vec![fixture.gpr_scratch(0)];
    let mut evidence = Vec::new();
    body.materialize_u64(seed_immediate, 0);
    for register in 1..=count {
        let operation = OperationId::new(u64::from(register)).unwrap();
        let place = PlaceId::new(u64::from(register)).unwrap();
        let slot = structural_slot(u64::from(register), u64::from(register));
        slots.push(make_slot(slot, 8, 8));
        let address = body.local_address(slot, 0, register);
        registers.push(plain_virtual_register(
            VirtualRegisterId(register),
            unsigned(64),
            fixture.gpr_class,
            VirtualRegisterOrigin::AbiTransport {
                instruction: address,
                place,
                byte_offset: 0,
            },
        ));
        let store_instruction = body.store_word(0, register, 0);
        let write = memory_access(
            store_instruction,
            SelectedMemoryAccessRole::WritePlace,
            SelectedMemoryAccessOrigin::Operation(operation),
            place,
            0,
            8,
        );
        evidence.push(SelectedMemoryAccess {
            instruction: address,
            role: SelectedMemoryAccessRole::AddressLocal { slot },
            ..write
        });
        evidence.push(write.clone());
        if duplicate_first_write && register == 1 {
            evidence.push(write);
        }
    }
    for register in 1..=count {
        body.store_word(0, register, 0);
    }
    fixture.single_block(slots, registers, body, evidence)
}

#[test]
fn batched_local_addresses_keep_their_initializing_stores_and_require_unique_evidence() {
    let fixture = SpillFixture::linux_x64();
    for duplicate_write in [false, true] {
        let selected = build_batched_local_addresses(&fixture, 2, 17, duplicate_write);
        let function = &selected.plan.functions[0];
        let dominance_tree = BlockDominance::of_function(0, function).unwrap();
        let result = super::runtime_rematerialization::rewrite::rematerialize_local_batch(
            &selected,
            0,
            [VirtualRegisterId(1), VirtualRegisterId(2)].into_iter(),
            &fixture.environment,
            budget(),
            &dominance_tree,
        );
        if duplicate_write {
            assert!(result.is_none());
            continue;
        }
        let (rewrite, victims) = result.unwrap();
        assert_eq!(victims, [VirtualRegisterId(1), VirtualRegisterId(2)]);
        let rewritten = &rewrite.transformed().functions[0];
        assert_eq!(rewritten.memory_accesses, function.memory_accesses);
        let instructions = &rewritten.blocks[0].instructions;
        assert_eq!(&instructions[..5], &function.blocks[0].instructions[..5]);
        for (index, register) in [1, 2].into_iter().enumerate() {
            let address = &instructions[5 + index * 2];
            let store = &instructions[6 + index * 2];
            assert_eq!(
                address.kind,
                function.blocks[0].instructions[register * 2 - 1].kind
            );
            assert_eq!(store.id, function.blocks[0].instructions[5 + index].id);
            assert_eq!(
                address.operands[0].virtual_register,
                store.operands[0].virtual_register
            );
            assert_ne!(
                store.operands[0].virtual_register,
                VirtualRegisterId(register as u32)
            );
        }
        fixture.assign(&rewrite).unwrap();
    }
}

#[test]
fn batched_local_addresses_admit_bounded_headroom_and_skip_duplicates() {
    let fixture = SpillFixture::linux_x64();
    let selected = build_batched_local_addresses(&fixture, 4, 7, false);
    let dominance_tree = dominance(&selected);
    let (rewrite, victims) =
        super::runtime_rematerialization::rewrite::rematerialize_local_batch_with_headroom(
            &selected,
            0,
            [VirtualRegisterId(1), VirtualRegisterId(2)].into_iter(),
            [
                VirtualRegisterId(2),
                VirtualRegisterId(0),
                VirtualRegisterId(3),
                VirtualRegisterId(4),
            ]
            .into_iter(),
            1,
            &fixture.environment,
            budget(),
            &dominance_tree,
        )
        .expect("batch with headroom must admit primary + 1 headroom address");
    assert_eq!(
        victims,
        [
            VirtualRegisterId(1),
            VirtualRegisterId(2),
            VirtualRegisterId(3)
        ]
    );
    fixture.assign(&rewrite).unwrap();
}

#[test]
fn block_parameter_spill_elides_self_passing_back_edge_reload_and_store() {
    use selected_instructions::SelectedValueTransport;

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let fixture = SpillFixture::for_target(target);
        let v_init = VirtualRegisterId(0);
        let v_init_copy = VirtualRegisterId(1);
        let v_param = VirtualRegisterId(2);
        let v_use = VirtualRegisterId(3);
        let v_snap = VirtualRegisterId(4);
        let v_back = VirtualRegisterId(5);

        let build_loop = |unchanged_back_edge: bool| -> SelectedProgram {
            let back_value = if unchanged_back_edge { 2 } else { 5 };
            let back_instructions = if unchanged_back_edge {
                vec![
                    fixture.copy_i64(6, v_param, v_snap),
                    fixture.copy_i64(7, v_snap, v_back),
                ]
            } else {
                vec![fixture.materialize_u64(7, 99, v_back)]
            };
            let blocks = vec![
                source_block(
                    0,
                    1,
                    vec![fixture.materialize_u64(0, 42, v_init)],
                    fixture.jump_terminator(
                        1,
                        semantic_edge_with_bindings(1, 1, 2, vec![unused_u64_binding(1, 2)]),
                    ),
                ),
                edge_transfer_block(
                    1,
                    1,
                    2,
                    vec![fixture.copy_i64(2, v_init, v_init_copy)],
                    fixture.jump_terminator(
                        3,
                        continuation_successor(
                            1,
                            2,
                            2,
                            vec![gpr_binding(1, 2, v_init_copy, v_param)],
                        ),
                    ),
                ),
                source_block(
                    2,
                    2,
                    vec![
                        fixture.copy_i64(4, v_param, v_use),
                        fixture.compare_zero(10, v_use),
                    ],
                    fixture.branch_zero_terminator(
                        5,
                        semantic_edge(3, 4, 3),
                        semantic_edge_with_bindings(
                            2,
                            3,
                            2,
                            vec![unused_u64_binding(back_value, 2)],
                        ),
                    ),
                ),
                edge_transfer_block(
                    3,
                    2,
                    2,
                    back_instructions,
                    fixture.jump_terminator(
                        8,
                        continuation_successor(
                            2,
                            2,
                            2,
                            vec![gpr_binding(back_value, 2, v_back, v_param)],
                        ),
                    ),
                ),
                source_block(4, 3, Vec::new(), fixture.return_terminator(9, 4)),
            ];
            let registers = vec![
                fixture.gpr_node_result(v_init, 0, 1, 1, 0),
                fixture.gpr_node_result(v_init_copy, 2, 1, 1, 0),
                fixture.gpr_parameter(v_param, 2, 2, 0, 2),
                fixture.gpr_node_result(v_use, 4, 3, 2, 0),
                fixture.gpr_result(v_snap, 6, 2, param_site(block_id(2), 0)),
                fixture.gpr_result(
                    v_back,
                    7,
                    back_value,
                    if unchanged_back_edge {
                        param_site(block_id(2), 0)
                    } else {
                        node_site(block_id(2), 1)
                    },
                ),
            ];
            fixture.program_from_blocks(Vec::new(), registers, Vec::new(), blocks)
        };

        // Positive: unchanged back-edge elides reload+copy+store on B3 while initializing on B1.
        let param_slot = spill_slot(v_param);
        let spilled = fixture
            .spill(&build_loop(true), v_param)
            .expect("unchanged back-edge block parameter spill succeeds");
        fixture
            .assign(&spilled)
            .expect("allocation succeeds after back-edge spill elision");
        let func = &spilled.transformed().functions[0];
        assert!(
            has_store64_to_slot(&func.blocks[1], param_slot),
            "pre-header B1 must initialize spill slot"
        );
        assert!(
            func.blocks[3].instructions.is_empty(),
            "unchanged back-edge B3 must emit zero copy/reload/store instructions, got {:?}",
            func.blocks[3].instructions
        );
        let SelectedTerminator::Jump { successor, .. } = &func.blocks[3].terminator else {
            panic!("expected Jump terminator on B3");
        };
        assert_eq!(
            successor.bindings[0].transport,
            SelectedValueTransport::Registers {
                argument: v_param,
                parameter: v_param
            }
        );

        // Negative twin: a back-edge passing a new value still emits a Store64 on B3.
        let spilled_mod = fixture
            .spill(&build_loop(false), v_param)
            .expect("modified back-edge block parameter spill succeeds");
        fixture
            .assign(&spilled_mod)
            .expect("allocation succeeds on modified back-edge");
        assert!(
            has_store64_to_slot(
                &spilled_mod.transformed().functions[0].blocks[3],
                param_slot
            ),
            "modified back-edge B3 must still store the updated value into the spill slot"
        );

        // B0 can also branch directly to B2, bypassing the B1 transfer.
        let mut branched = build_loop(true);
        let entry = &mut Arc::make_mut(&mut branched.plan).functions[0].blocks[0];
        let SelectedTerminator::Jump { successor, .. } = &entry.terminator else {
            panic!("expected Jump terminator");
        };
        let mut direct = successor.clone();
        direct.psi_edge = Some(edge_id(5));
        direct.block = SelectedBlockId(2);
        direct.bindings[0].transport = SelectedValueTransport::Registers {
            argument: v_init,
            parameter: v_param,
        };
        entry.instructions.push(fixture.compare_zero(11, v_init));
        entry.terminator = fixture.branch_zero_terminator(1, direct, successor.clone());

        let spilled_branched = fixture
            .spill(&branched, v_param)
            .expect("spill parameter after conditional transfer");
        fixture
            .assign(&spilled_branched)
            .expect("allocate after conditional parameter spill");
        let blocks = &spilled_branched.transformed().functions[0].blocks;
        let stores: Vec<_> = blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .filter(|inst| {
                matches!(
                    inst.kind,
                    Kind::Store64 { slot, .. } if slot == slot_of(param_slot).into()
                )
            })
            .collect();
        assert_eq!(stores, [&blocks[2].instructions[0]]);
        assert!(
            stores[0]
                .operands
                .iter()
                .any(|op| op.virtual_register == v_param && op.access == RegisterOperandAccess::Use)
        );
        assert!(
            blocks[3]
                .instructions
                .iter()
                .any(|inst| inst.id == SelectedInstructionId(7))
        );

        let entry = &mut Arc::make_mut(&mut branched.plan).functions[0].blocks[0];
        let SelectedTerminator::ConditionalBranchZero { when_zero, .. } = &mut entry.terminator
        else {
            panic!("expected ConditionalBranchZero terminator");
        };
        when_zero.bindings[0].transport = SelectedValueTransport::Unused;
        assert!(matches!(
            fixture.spill(&branched, v_param),
            Err(RuntimeSpillError::UnsupportedUse)
        ));
    }
}

#[test]
fn x86_frame_address_alignment_1_rematerializes_across_live_flags_while_overaligned_rejects() {
    let fixture = SpillFixture::linux_x64();
    let place = place_id(1);
    let slot = structural_slot(1, 1);

    let build = |alignment: u16| -> SelectedProgram {
        let mut body = fixture.body();
        let fa_id = body.local_address(slot, 0, 0);
        body.materialize_u64(42, 1);
        body.compare_immediate_zero(1);
        body.store_word(0, 0, 1);
        body.push(
            Kind::MaterializeBooleanEqual,
            fixture.keys.materialize_boolean,
            &[2],
        );
        let registers = vec![
            plain_virtual_register(
                VirtualRegisterId(0),
                unsigned(64),
                fixture.gpr_class,
                VirtualRegisterOrigin::AbiTransport {
                    instruction: fa_id,
                    place,
                    byte_offset: 0,
                },
            ),
            fixture.gpr_scratch(1),
            fixture.gpr_scratch(2),
        ];
        let accesses = vec![memory_access(
            fa_id,
            SelectedMemoryAccessRole::AddressLocal { slot },
            SelectedMemoryAccessOrigin::Block(block_id(1)),
            place,
            0,
            8,
        )];
        fixture.single_block(
            vec![make_slot(slot, 32, alignment)],
            registers,
            body,
            accesses,
        )
    };

    assert!(
        fixture
            .rematerialize(&build(8), VirtualRegisterId(0))
            .is_ok(),
        "alignment <= 16 FrameAddress on x86_64 must rematerialize across live RFLAGS"
    );
    assert_eq!(
        fixture
            .rematerialize(&build(32), VirtualRegisterId(0))
            .err(),
        Some(RuntimeRematerializationError::UnsupportedUse)
    );
}

#[test]
fn entry_result_pointer_tracks_its_surviving_spill_instruction() {
    let fixture = SpillFixture::linux_x64();
    let place = place_id(1);
    let pointer = VirtualRegisterId(0);
    let slot = spill_slot(VirtualRegisterId(1));
    let view = fixture.view_named("rdi");
    let transport = |instruction| VirtualRegisterOrigin::AbiTransport {
        instruction,
        place,
        byte_offset: 0,
    };

    for keep_copy in [false, true] {
        let mut body = fixture.body();
        let copy = body.copy_i64(0, 1);
        let direct_store = Kind::Store64 {
            slot: slot_of(slot).into(),
            byte_offset: 0,
        };
        let store = body.push(direct_store, fixture.keys.store64.unwrap(), &[1, 2]);
        let mut registers = vec![
            virtual_register(
                pointer,
                unsigned(64),
                fixture.gpr_class,
                transport(copy),
                None,
                Some(view),
            ),
            fixture.gpr_scratch_from(1, copy, 1),
            fixture.gpr_scratch_from(2, store, 1),
        ];
        if keep_copy {
            let other = body.copy_i64(1, 3);
            registers.push(fixture.gpr_scratch_from(3, other, 1));
        }
        let mut selected =
            fixture.single_block(vec![make_slot(slot, 8, 8)], registers, body, Vec::new());
        let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
        Arc::make_mut(&mut function.contracts).structural =
            Some(target_vocabulary::LegalizedStructuralContract {
                result: Some(terminal_psi::StructuralResultDeclaration {
                    place,
                    structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    reference_sources: Vec::new().into(),
                }),
                structural_types: Default::default(),
                parameters: Arc::from([]),
                structural_places: Arc::from([]),
                entry_claims: Arc::from([]),
                block_entry_claims: Arc::from([]),
                published_service_ceiling: Arc::from([]),
            });
        selected_instructions::verify_selected_function_invariants(function).unwrap();
        let spilled = fixture.spill(&selected, pointer).unwrap();
        let result = &spilled.transformed().functions[0];
        selected_instructions::verify_selected_function_invariants(result).unwrap();
        let instructions = &result.blocks[0].instructions;
        assert_eq!(instructions.iter().any(|inst| inst.id == copy), keep_copy);
        let entry = result.virtual_register(pointer).unwrap();
        assert!(result.is_entry_register(entry));
        assert_eq!(entry.entry_fixed_view, Some(view));
        let anchor = if keep_copy {
            copy
        } else {
            let [direct] = instructions.as_slice() else {
                panic!("expected one direct entry store: {instructions:?}")
            };
            assert_eq!(direct.operands[0].virtual_register, pointer);
            assert_eq!(direct.kind, direct_store);
            direct.id
        };
        assert_eq!(entry.origin, transport(anchor));
        fixture.assign(&spilled).unwrap();
    }
}

#[test]
fn direction_a_same_slot_elision_preserves_other_surviving_origin() {
    let fixture = SpillFixture::linux_x64();
    let place = place_id(1);
    let victim = VirtualRegisterId(0);
    let slot = spill_slot(VirtualRegisterId(1));
    let view = fixture.view_named("rdi");
    for anchor_to_copy in [false, true] {
        let mut body = fixture.body();
        let copy = body.copy_i64(0, 1);
        let store = body.push(
            Kind::Store64 {
                slot: slot_of(slot).into(),
                byte_offset: 0,
            },
            fixture.keys.store64.unwrap(),
            &[1, 2],
        );
        let use_other = body.copy_i64(3, 4);
        let other_anchor = if anchor_to_copy { copy } else { use_other };
        let registers = vec![
            virtual_register(
                victim,
                unsigned(64),
                fixture.gpr_class,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: value_id(1),
                    parameter_index: 0,
                },
                Some(ValueDefinitionSite::FunctionParameter(0)),
                None,
            ),
            fixture.gpr_scratch_from(1, copy, 1),
            fixture.gpr_scratch_from(2, store, 1),
            fixture.abi_transport_gpr(
                VirtualRegisterId(3),
                unsigned(64),
                other_anchor.0,
                place,
                0,
                Some(view),
            ),
            fixture.gpr_scratch_from(4, use_other, 1),
        ];
        let selected =
            fixture.single_block(vec![make_slot(slot, 8, 8)], registers, body, Vec::new());
        selected_instructions::verify_selected_function_invariants(&selected.plan.functions[0])
            .unwrap();
        let spilled = fixture.spill(&selected, victim).unwrap();
        let result = &spilled.transformed().functions[0];
        selected_instructions::verify_selected_function_invariants(result).unwrap();
        assert_eq!(
            result.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.id == copy),
            anchor_to_copy,
            "Direction A must elide unanchored copy and preserve copy anchored by another surviving register"
        );
        fixture.assign(&spilled).unwrap();
    }
}

#[test]
fn direction_b_backward_load_chain_and_self_copy_chain_preserve_other_surviving_origins() {
    let fixture = SpillFixture::linux_x64();
    let view_b = fixture.view_named("rdi");
    let view_self = fixture.view_named("rsi");
    let place = place_id(1);
    let slot_reuse = spill_slot(VirtualRegisterId(99));

    let v_entry_load = VirtualRegisterId(0);
    let entry_argument_register = VirtualRegisterId(1);
    let v_param = VirtualRegisterId(2);
    let v_use = VirtualRegisterId(3);
    let v_snap = VirtualRegisterId(4);
    let v_back = VirtualRegisterId(5);
    let v_other_b = VirtualRegisterId(6);
    let v_other_self = VirtualRegisterId(7);
    let v_sink_b = VirtualRegisterId(8);
    let v_sink_self = VirtualRegisterId(9);
    let v_init_src = VirtualRegisterId(10);

    let blocks = vec![
        source_block(
            0,
            1,
            vec![
                fixture.load64_frame(0, slot_reuse, &[v_entry_load]),
                fixture.copy_i64(1, v_entry_load, entry_argument_register),
                fixture.copy_i64(12, v_init_src, v_init_src),
            ],
            fixture.jump_terminator(
                2,
                semantic_edge_with_bindings(
                    1,
                    1,
                    2,
                    vec![gpr_binding(1, 2, entry_argument_register, v_param)],
                ),
            ),
        ),
        source_block(
            1,
            2,
            vec![
                fixture.copy_i64(3, v_param, v_use),
                fixture.compare_zero(4, v_use),
            ],
            fixture.branch_zero_terminator(
                11,
                semantic_edge(3, 3, 3),
                semantic_edge_with_bindings(2, 2, 2, vec![unused_u64_binding(2, 2)]),
            ),
        ),
        edge_transfer_block(
            2,
            2,
            2,
            vec![
                fixture.copy_i64(5, v_param, v_snap),
                fixture.copy_i64(6, v_snap, v_back),
            ],
            fixture.jump_terminator(
                7,
                continuation_successor(2, 1, 2, vec![gpr_binding(2, 2, v_back, v_param)]),
            ),
        ),
        source_block(
            3,
            3,
            vec![
                fixture.copy_i64(8, v_other_b, v_sink_b),
                fixture.copy_i64(9, v_other_self, v_sink_self),
            ],
            fixture.return_terminator(10, 4),
        ),
    ];
    let registers = vec![
        fixture.gpr_node_result(v_entry_load, 0, 1, 1, 0),
        fixture.gpr_node_result(entry_argument_register, 1, 1, 1, 1),
        fixture.gpr_parameter(v_param, 2, 1, 0, 2),
        fixture.gpr_result(v_use, 3, 3, None),
        fixture.gpr_result(v_snap, 5, 2, None),
        fixture.gpr_result(v_back, 6, 2, None),
        fixture.abi_transport_gpr(v_other_b, unsigned(64), 0, place, 0, Some(view_b)),
        fixture.abi_transport_gpr(v_other_self, unsigned(64), 5, place, 8, Some(view_self)),
        fixture.gpr_scratch_at(v_sink_b, 8, 1),
        fixture.gpr_scratch_at(v_sink_self, 9, 1),
        fixture.entry_gpr(v_init_src, 0, 1),
    ];
    let selected = fixture.program_from_blocks(
        vec![make_slot(slot_reuse, 8, 8)],
        registers,
        Vec::new(),
        blocks,
    );
    selected_instructions::verify_selected_function_invariants(&selected.plan.functions[0])
        .unwrap();

    let spilled = fixture.spill(&selected, v_param).unwrap();
    let result = &spilled.transformed().functions[0];
    selected_instructions::verify_selected_function_invariants(result).unwrap();
    assert!(
        result.blocks[0]
            .instructions
            .iter()
            .any(|inst| inst.id == SelectedInstructionId(0)),
        "Direction B elision must preserve Load64Frame anchored by another surviving register"
    );
    assert!(
        result.blocks[2]
            .instructions
            .iter()
            .any(|inst| inst.id == SelectedInstructionId(5)),
        "pure_self_copy_chain must preserve CopyI64 anchored by another surviving register"
    );
    fixture.assign(&spilled).unwrap();
}

#[test]
fn spill_coalesces_into_store64_target_slot_and_elides_same_slot_copy() {
    for target in [NativeTarget::macos_x64(), NativeTarget::macos_arm64()] {
        let fixture = SpillFixture::for_target(target);
        let v_other_owner = VirtualRegisterId(0);
        let v_target_owner = VirtualRegisterId(1);
        let v_next = VirtualRegisterId(2);
        let v_read = VirtualRegisterId(3);
        let v_init_scratch = VirtualRegisterId(4);
        let v_back_scratch = VirtualRegisterId(5);
        let v_late_read = VirtualRegisterId(6);
        let slot_other = spill_slot(v_other_owner);
        let slot_target = spill_slot(v_target_owner);

        let build = |overlap_target_after_def: bool| -> SelectedProgram {
            let mut b1_insts = vec![
                fixture.load64_frame(3, slot_target, &[v_read]),
                fixture.materialize_u64(4, 99, v_next),
            ];
            if overlap_target_after_def {
                b1_insts.push(fixture.load64_frame(5, slot_target, &[v_late_read]));
                b1_insts.push(fixture.compare_zero(6, v_late_read));
            } else {
                b1_insts.push(fixture.compare_zero(6, v_read));
            }
            let blocks = vec![
                source_block(
                    0,
                    1,
                    vec![
                        fixture.materialize_u64(0, 1, v_target_owner),
                        fixture.store64(1, slot_target, &[v_target_owner, v_init_scratch]),
                    ],
                    fixture.jump_terminator(2, semantic_edge(1, 1, 2)),
                ),
                source_block(
                    1,
                    2,
                    b1_insts,
                    fixture.branch_zero_terminator(
                        7,
                        semantic_edge(3, 3, 3),
                        semantic_edge(2, 2, 2),
                    ),
                ),
                edge_transfer_block(
                    2,
                    2,
                    2,
                    vec![fixture.store64(8, slot_target, &[v_next, v_back_scratch])],
                    fixture.jump_terminator(
                        9,
                        continuation_successor(2, 1, 2, vec![unused_u64_binding(2, 2)]),
                    ),
                ),
                source_block(3, 3, Vec::new(), fixture.return_terminator(10, 4)),
            ];
            let mut registers = vec![
                fixture.gpr_scratch_at(v_other_owner, 99, 0),
                fixture.gpr_node_result(v_target_owner, 0, 1, 1, 0),
                fixture.gpr_node_result(v_next, 4, 2, 2, 0),
                fixture.gpr_node_result(v_read, 3, 3, 2, 1),
                fixture.gpr_scratch_at(v_init_scratch, 1, 1),
                fixture.gpr_scratch_at(v_back_scratch, 8, 1),
            ];
            if overlap_target_after_def {
                registers.push(fixture.gpr_node_result(v_late_read, 5, 4, 2, 2));
            }
            fixture.program_from_blocks(
                vec![make_slot(slot_other, 8, 8), make_slot(slot_target, 8, 8)],
                registers,
                Vec::new(),
                blocks,
            )
        };

        // Positive: `v_next` coalesces into `slot_target` and elides back-edge B2 reload+store.
        let coalesced = fixture
            .spill(&build(false), v_next)
            .expect("coalesced spill succeeds");
        fixture
            .assign(&coalesced)
            .expect("allocation succeeds after same-slot elision");
        let coalesced_fn = &coalesced.transformed().functions[0];
        assert_eq!(
            coalesced_fn.local_storage_slots.len(),
            2,
            "coalesced spill must not allocate a third slot"
        );
        assert!(
            has_store64_to_slot(&coalesced_fn.blocks[1], slot_target),
            "v_next must spill into slot_target in B1"
        );
        assert!(
            coalesced_fn.blocks[2].instructions.is_empty(),
            "redundant reload+Store64 on back-edge B2 must be elided, got {:?}",
            coalesced_fn.blocks[2].instructions
        );

        // Negative twin: live `slot_target` forces fallback to `slot_other` and keeps Store64(slot_target) in B2.
        let separate = fixture
            .spill(&build(true), v_next)
            .expect("overlapping spill falls back to slot_other");
        fixture
            .assign(&separate)
            .expect("allocation succeeds on overlapping fallback");
        let separate_fn = &separate.transformed().functions[0];
        assert!(
            has_store64_to_slot(&separate_fn.blocks[1], slot_other),
            "overlapping v_next must use slot_other"
        );
        assert!(
            has_store64_to_slot(&separate_fn.blocks[2], slot_target),
            "back-edge B2 must retain Store64(slot_target)"
        );
    }
}

#[test]
fn block_parameter_spill_prefers_loop_back_edge_slot_over_entry_slot() {
    for target in [NativeTarget::macos_x64(), NativeTarget::macos_arm64()] {
        let fixture = SpillFixture::for_target(target);
        let v_init = VirtualRegisterId(0);
        let v_next = VirtualRegisterId(1);
        let v_param = VirtualRegisterId(2);
        let v_entry_load = VirtualRegisterId(3);
        let v_entry_snap = VirtualRegisterId(4);
        let entry_argument_register = VirtualRegisterId(5);
        let v_back_load = VirtualRegisterId(6);
        let v_back_snap = VirtualRegisterId(7);
        let back_edge_argument_register = VirtualRegisterId(8);
        let v_entry_scratch = VirtualRegisterId(9);
        let v_back_scratch = VirtualRegisterId(10);
        let v_conflict_use = VirtualRegisterId(11);
        let slot_entry = spill_slot(v_init);
        let slot_back = spill_slot(v_next);

        let build = |overlap_back_slot: bool| -> SelectedProgram {
            let mut b2_insts = Vec::new();
            if !overlap_back_slot {
                b2_insts.push(fixture.compare_zero(6, v_param));
            }
            b2_insts.push(fixture.materialize_u64(7, 2, v_next));
            b2_insts.push(fixture.store64(8, slot_back, &[v_next, v_back_scratch]));
            if overlap_back_slot {
                b2_insts.push(fixture.copy_i64(9, v_param, v_conflict_use));
                b2_insts.push(fixture.compare_zero(10, v_conflict_use));
            }
            let blocks = vec![
                source_block(
                    0,
                    1,
                    vec![
                        fixture.materialize_u64(0, 1, v_init),
                        fixture.store64(1, slot_entry, &[v_init, v_entry_scratch]),
                    ],
                    fixture.jump_terminator(
                        17,
                        semantic_edge_with_bindings(1, 1, 2, vec![unused_u64_binding(1, 3)]),
                    ),
                ),
                edge_transfer_block(
                    1,
                    1,
                    2,
                    vec![
                        fixture.load64_frame(2, slot_entry, &[v_entry_load]),
                        fixture.copy_i64(3, v_entry_load, v_entry_snap),
                        fixture.copy_i64(4, v_entry_snap, entry_argument_register),
                    ],
                    fixture.jump_terminator(
                        5,
                        continuation_successor(
                            1,
                            2,
                            2,
                            vec![gpr_binding(1, 3, entry_argument_register, v_param)],
                        ),
                    ),
                ),
                source_block(
                    2,
                    2,
                    b2_insts,
                    fixture.branch_zero_terminator(
                        11,
                        semantic_edge(2, 4, 3),
                        semantic_edge_with_bindings(3, 3, 2, vec![unused_u64_binding(2, 3)]),
                    ),
                ),
                edge_transfer_block(
                    3,
                    3,
                    2,
                    vec![
                        fixture.load64_frame(12, slot_back, &[v_back_load]),
                        fixture.copy_i64(13, v_back_load, v_back_snap),
                        fixture.copy_i64(14, v_back_snap, back_edge_argument_register),
                    ],
                    fixture.jump_terminator(
                        15,
                        continuation_successor(
                            3,
                            2,
                            2,
                            vec![gpr_binding(2, 3, back_edge_argument_register, v_param)],
                        ),
                    ),
                ),
                source_block(4, 3, Vec::new(), fixture.return_terminator(16, 4)),
            ];
            let mut registers = vec![
                fixture.gpr_node_result(v_init, 0, 1, 1, 0),
                fixture.gpr_node_result(v_next, 7, 2, 2, 0),
                fixture.gpr_parameter(v_param, 3, 2, 0, 2),
                fixture.gpr_node_result(v_entry_load, 2, 1, 1, 0),
                fixture.gpr_node_result(v_entry_snap, 3, 1, 1, 0),
                fixture.gpr_node_result(entry_argument_register, 4, 1, 1, 0),
                fixture.gpr_node_result(v_back_load, 12, 2, 2, 0),
                fixture.gpr_node_result(v_back_snap, 13, 2, 2, 0),
                fixture.gpr_node_result(back_edge_argument_register, 14, 2, 2, 0),
                fixture.gpr_scratch_at(v_entry_scratch, 1, 1),
                fixture.gpr_scratch_at(v_back_scratch, 8, 1),
            ];
            if overlap_back_slot {
                registers.push(fixture.gpr_node_result(v_conflict_use, 9, 4, 2, 1));
            }
            fixture.program_from_blocks(
                vec![make_slot(slot_entry, 8, 8), make_slot(slot_back, 8, 8)],
                registers,
                Vec::new(),
                blocks,
            )
        };

        // Positive: `v_param` prefers `slot_back` over `slot_entry` and elides back-edge B3.
        let coalesced = fixture
            .spill(&build(false), v_param)
            .expect("back-edge coalesced spill succeeds");
        fixture
            .assign(&coalesced)
            .expect("allocation succeeds after back-edge elision");
        let coalesced_fn = &coalesced.transformed().functions[0];
        assert_eq!(coalesced_fn.local_storage_slots.len(), 2);
        assert!(
            coalesced_fn.blocks[3].instructions.is_empty(),
            "back-edge B3 reload+copy+store chain must be elided, got {:?}",
            coalesced_fn.blocks[3].instructions
        );
        assert!(
            has_store64_to_slot(&coalesced_fn.blocks[1], slot_back),
            "cold entry B1 must store into slot_back"
        );

        // Negative twin: interference with `slot_back` falls back to `slot_entry` and retains Store64 on B3.
        let separate = fixture
            .spill(&build(true), v_param)
            .expect("overlapping back-edge falls back to slot_entry");
        fixture
            .assign(&separate)
            .expect("allocation succeeds on fallback to slot_entry");
        assert!(
            has_store64_to_slot(&separate.transformed().functions[0].blocks[3], slot_entry),
            "overlapping back-edge B3 must retain Store64(slot_entry)"
        );
    }
}

#[test]
fn non_back_edge_immediate_same_slot_spill_store_is_elided_and_different_slot_retained() {
    for target in [NativeTarget::macos_x64(), NativeTarget::macos_arm64()] {
        let fixture = SpillFixture::for_target(target);
        let load_frame_row =
            fixture.row(fixture.keys.load64_frame.expect("target has load64_frame"));
        let store64_row = fixture.row(fixture.keys.store64.unwrap());

        let v_init = VirtualRegisterId(0);
        let v_cond = VirtualRegisterId(1);
        let v_param = VirtualRegisterId(2);
        let v_arm1_arg = VirtualRegisterId(3);
        let v_loaded = VirtualRegisterId(4);
        let v_arm2_arg = VirtualRegisterId(5);
        let v_use = VirtualRegisterId(6);
        let v_init2 = VirtualRegisterId(7);
        let slot_target = spill_slot(v_init);
        let slot_other = spill_slot(v_cond);

        let build = |use_other_slot: bool| -> SelectedProgram {
            let load_slot = if use_other_slot {
                slot_other
            } else {
                slot_target
            };
            let mut next_scratch = 8u32;
            let mut alloc_scratch = |needed: bool| {
                needed.then(|| {
                    let register = VirtualRegisterId(next_scratch);
                    next_scratch += 1;
                    register
                })
            };
            let v_init2_scratch = alloc_scratch(store64_row.operands.len() == 2);
            let v_load_scratch = alloc_scratch(load_frame_row.operands.len() == 2);
            let v_store_scratch = alloc_scratch(use_other_slot && store64_row.operands.len() == 2);
            let pair_or_single = |primary: VirtualRegisterId, extra: Option<VirtualRegisterId>| {
                extra.map_or_else(|| vec![primary], |scratch_reg| vec![primary, scratch_reg])
            };
            let join_succ = |edge_number: u64, argument: VirtualRegisterId, source_value: u64| {
                continuation_successor(
                    edge_number,
                    3,
                    2,
                    vec![gpr_binding(source_value, 3, argument, v_param)],
                )
            };

            let mut b3_insts = Vec::new();
            if use_other_slot {
                b3_insts.push(fixture.store64(
                    11,
                    slot_other,
                    &pair_or_single(v_init, v_store_scratch),
                ));
            }
            b3_insts.push(fixture.copy_i64(9, v_param, v_use));

            let blocks = vec![
                source_block(
                    0,
                    1,
                    vec![
                        fixture.materialize_u64(0, 7, v_init),
                        fixture.materialize_u64(12, 9, v_init2),
                        fixture.store64(13, load_slot, &pair_or_single(v_init2, v_init2_scratch)),
                        fixture.materialize_u64(1, 1, v_cond),
                        fixture.compare_zero(2, v_cond),
                    ],
                    fixture.branch_zero_terminator(
                        3,
                        semantic_edge_with_bindings(1, 1, 2, vec![unused_u64_binding(1, 3)]),
                        semantic_edge_with_bindings(2, 2, 2, vec![unused_u64_binding(2, 3)]),
                    ),
                ),
                edge_transfer_block(
                    1,
                    1,
                    2,
                    vec![fixture.copy_i64(4, v_init, v_arm1_arg)],
                    fixture.jump_terminator(5, join_succ(1, v_arm1_arg, 1)),
                ),
                edge_transfer_block(
                    2,
                    2,
                    2,
                    vec![
                        fixture.load64_frame(
                            6,
                            load_slot,
                            &pair_or_single(v_loaded, v_load_scratch),
                        ),
                        fixture.copy_i64(7, v_loaded, v_arm2_arg),
                    ],
                    fixture.jump_terminator(8, join_succ(2, v_arm2_arg, 2)),
                ),
                source_block(3, 2, b3_insts, fixture.return_terminator(10, 3)),
            ];

            let mut registers = vec![
                fixture.gpr_node_result(v_init, 0, 1, 1, 0),
                fixture.gpr_node_result(v_cond, 1, 4, 1, 1),
                fixture.gpr_parameter(v_param, 3, 3, 0, 2),
                fixture.gpr_node_result(v_arm1_arg, 4, 1, 1, 0),
                fixture.gpr_node_result(v_loaded, 6, 2, 1, 2),
                fixture.gpr_node_result(v_arm2_arg, 7, 2, 1, 2),
                fixture.gpr_node_result(v_use, 9, 5, 2, 0),
                fixture.gpr_node_result(v_init2, 12, 2, 1, 2),
            ];
            for (scratch_reg, inst_id) in [
                (v_init2_scratch, 13u32),
                (v_load_scratch, 6u32),
                (v_store_scratch, 11u32),
            ] {
                if let Some(register) = scratch_reg {
                    registers.push(fixture.gpr_scratch_at(register, inst_id, 1));
                }
            }
            registers.sort_by_key(|reg| reg.id);
            let mut slots = vec![make_slot(slot_target, 8, 8)];
            if use_other_slot {
                slots.push(make_slot(slot_other, 8, 8));
            }
            fixture.program_from_blocks(slots, registers, Vec::new(), blocks)
        };

        // Positive twin: same-slot join B2 elides redundant Store64(slot_target).
        let spilled_same = fixture
            .spill(&build(false), v_param)
            .expect("same-slot non-back-edge join spill succeeds");
        fixture
            .assign(&spilled_same)
            .expect("allocation succeeds after self-copy elision");
        let b2_same = &spilled_same.transformed().functions[0].blocks[2];
        assert!(
            !has_store64_to_slot(b2_same, slot_target),
            "{target:?}: non-back-edge join B2 must elide same-slot Store64(slot_target), got {:?}",
            b2_same.instructions
        );

        // Negative twin: loading from `slot_other` retains Store64(slot_target) in B2.
        let spilled_diff = fixture
            .spill(&build(true), v_param)
            .expect("different-slot non-back-edge join spill succeeds");
        fixture
            .assign(&spilled_diff)
            .expect("allocation succeeds with distinct spill slot");
        let b2_diff = &spilled_diff.transformed().functions[0].blocks[2];
        assert!(
            has_store64_to_slot(b2_diff, slot_target),
            "{target:?}: non-back-edge join B2 must retain Store64(slot_target), got {:?}",
            b2_diff.instructions
        );
    }
}

#[test]
fn runtime_spill_retains_immediate_post_def_use_unless_per_use_or_sole_use() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let fixture = SpillFixture::for_target(target);
        let v_victim = VirtualRegisterId(0);
        let v_copy_dst = VirtualRegisterId(1);

        let build = |include_second_use: bool| -> SelectedProgram {
            let mut registers = vec![fixture.gpr_node_result(v_victim, 0, 1, 1, 0)];
            let mut b1_insts = Vec::new();
            if include_second_use {
                registers.push(fixture.gpr_result(v_copy_dst, 3, 2, None));
                b1_insts.push(fixture.copy_i64(3, v_victim, v_copy_dst));
            }
            let blocks = vec![
                source_block(
                    0,
                    1,
                    vec![
                        fixture.materialize_u64(0, 42, v_victim),
                        fixture.compare_zero(1, v_victim),
                    ],
                    fixture.jump_terminator(2, semantic_edge(1, 1, 2)),
                ),
                source_block(1, 2, b1_insts, fixture.return_terminator(4, 2)),
            ];
            fixture.program_from_blocks(Vec::new(), registers, Vec::new(), blocks)
        };
        let has_frame_load = |block: &SelectedBlock| {
            block
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, Kind::Load64Frame { .. } | Kind::Load64 { .. }))
        };

        // Positive twin: UnitWriteBounded with later use retains immediate post-def use in B0.
        let two_use_plan = build(true);
        let (spilled_bounded, _) = fixture
            .spill_with_policy(
                &two_use_plan,
                v_victim,
                RuntimeSpillSpanPolicy::UnitWriteBounded,
            )
            .expect("bounded spill with immediate post-def use succeeds");
        fixture
            .assign(&spilled_bounded)
            .expect("allocation succeeds after immediate retain");
        assert!(
            !has_frame_load(&spilled_bounded.transformed().functions[0].blocks[0]),
            "{target:?}: B0 must retain immediate use"
        );
        assert!(
            has_frame_load(&spilled_bounded.transformed().functions[0].blocks[1]),
            "{target:?}: B1 must reload v_victim"
        );

        // Negative twin 1: PerUse fallback emits a reload in B0.
        let (spilled_per_use, _) = fixture
            .spill_with_policy(&two_use_plan, v_victim, RuntimeSpillSpanPolicy::PerUse)
            .expect("per-use spill succeeds");
        fixture
            .assign(&spilled_per_use)
            .expect("allocation succeeds under PerUse");
        assert!(
            has_frame_load(&spilled_per_use.transformed().functions[0].blocks[0]),
            "{target:?}: PerUse must reload in B0"
        );

        // Negative twin 2: sole immediate use must not be retained.
        let (spilled_sole, _) = fixture
            .spill_with_policy(
                &build(false),
                v_victim,
                RuntimeSpillSpanPolicy::UnitWriteBounded,
            )
            .expect("sole-use spill succeeds");
        fixture
            .assign(&spilled_sole)
            .expect("allocation succeeds on sole-use spill");
        assert!(
            has_frame_load(&spilled_sole.transformed().functions[0].blocks[0]),
            "{target:?}: sole use must reload"
        );
    }
}

#[test]
fn runtime_spill_retained_immediate_use_does_not_alias_slot_overwritten_before_later_reload() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let fixture = SpillFixture::for_target(target);
        let v_victim = VirtualRegisterId(0);
        let v_other = VirtualRegisterId(1);
        let v_copy_dst = VirtualRegisterId(2);
        let v_other_reload = VirtualRegisterId(3);
        let existing_slot = spill_slot(v_other);

        let build = |store_before_later_use: bool, restore_slot: bool| -> SelectedProgram {
            let mut b0_insts = vec![
                fixture.materialize_u64(0, 42, v_victim),
                fixture.compare_zero(1, v_victim),
                fixture.materialize_u64(2, 99, v_other),
            ];
            let store_other = fixture.store64(3, existing_slot, &[v_other]);
            let later_victim_use = fixture.copy_i64(4, v_victim, v_copy_dst);
            if restore_slot {
                b0_insts.swap(1, 2);
                b0_insts.push(later_victim_use);
                let restore = fixture.store64(8, existing_slot, &[v_victim]);
                if store_before_later_use {
                    b0_insts.extend([store_other, restore]);
                } else {
                    b0_insts.extend([restore, store_other]);
                }
            } else if store_before_later_use {
                b0_insts.extend([store_other, later_victim_use]);
            } else {
                b0_insts.extend([later_victim_use, store_other]);
            }
            let blocks = vec![
                source_block(
                    0,
                    1,
                    b0_insts,
                    fixture.jump_terminator(5, semantic_edge(1, 1, 2)),
                ),
                source_block(
                    1,
                    2,
                    vec![fixture.load64_frame(6, existing_slot, &[v_other_reload])],
                    fixture.return_terminator(7, 2),
                ),
            ];
            let registers = vec![
                fixture.gpr_node_result(v_victim, 0, 1, 1, 0),
                fixture.gpr_result(v_other, 2, 2, None),
                fixture.gpr_result(v_copy_dst, 4, 3, None),
                fixture.gpr_result(v_other_reload, 6, 4, None),
            ];
            fixture.program_from_blocks(
                vec![make_slot(existing_slot, 8, 8)],
                registers,
                Vec::new(),
                blocks,
            )
        };
        let b0_reload_slots =
            |spilled: &crate::allocation::ValidatedRuntimeSpill| -> Vec<LocalStorageSlotId> {
                spilled.transformed().functions[0].blocks[0]
                    .instructions
                    .iter()
                    .filter_map(|inst| {
                        if let Kind::Load64Frame {
                            slot: packed_slot, ..
                        } = inst.kind
                            && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                        {
                            Some(slot)
                        } else {
                            None
                        }
                    })
                    .collect()
            };

        // Negative twin: existing_slot overwritten before later reload -> private slot required.
        let (spilled_interfering, _) = fixture
            .spill_with_policy(
                &build(true, false),
                v_victim,
                RuntimeSpillSpanPolicy::UnitWriteBounded,
            )
            .expect("interfering spill succeeds");
        fixture
            .assign(&spilled_interfering)
            .expect("allocation succeeds after non-aliasing spill");
        assert_eq!(
            b0_reload_slots(&spilled_interfering),
            vec![spill_slot(v_victim)],
            "{target:?}: v_victim reload must use a private slot instead of aliased existing_slot"
        );

        // Positive twin: existing_slot written AFTER later reload -> safe to reuse existing_slot.
        let (spilled_disjoint, _) = fixture
            .spill_with_policy(
                &build(false, false),
                v_victim,
                RuntimeSpillSpanPolicy::UnitWriteBounded,
            )
            .expect("disjoint spill succeeds");
        fixture
            .assign(&spilled_disjoint)
            .expect("allocation succeeds after disjoint slot reuse");
        assert_eq!(
            b0_reload_slots(&spilled_disjoint),
            vec![existing_slot],
            "{target:?}: disjoint v_victim reload should still reuse existing_slot"
        );

        // Shared reload across intervening overwrite restores only when overwritten.
        for overwritten in [true, false] {
            let (spilled, _) = fixture
                .spill_with_policy(
                    &build(overwritten, true),
                    v_victim,
                    RuntimeSpillSpanPolicy::UnitWriteBounded,
                )
                .expect("shared reload spill succeeds");
            fixture
                .assign(&spilled)
                .expect("shared spill remains allocatable");
            let block = &spilled.transformed().functions[0].blocks[0];
            assert!(
                has_load64_from_slot(block, existing_slot),
                "{target:?}: disjoint reload should reuse the existing slot"
            );
            assert_eq!(
                block
                    .instructions
                    .iter()
                    .any(|inst| inst.id == SelectedInstructionId(8)),
                overwritten,
                "{target:?}: restore only after an intervening write"
            );
        }
    }
}

#[test]
fn x86_word_and_packed_spills_preserve_live_flags() {
    let fixture = SpillFixture::linux_x64();
    let place = place_id(1);
    let local_slot = structural_slot(1, 1);

    // Positive twin 1: 64-bit Word spill (alignment 8 <= 16) across live condition_flags.
    {
        let mut body = fixture.body();
        let fa_id = body.local_address(local_slot, 0, 0);
        let definition_id = body.materialize_u64(99, 1);
        body.compare_immediate_zero(0);
        body.store_word(0, 0, 1);
        body.push(
            Kind::MaterializeBooleanEqual,
            fixture.keys.materialize_boolean,
            &[2],
        );
        let registers = vec![
            fixture.gpr_scratch_from(0, fa_id, 0),
            fixture.gpr_node_result(VirtualRegisterId(1), definition_id.0, 1, 1, 0),
            fixture.gpr_scratch(2),
        ];
        let selected = fixture.single_block(
            vec![make_slot(local_slot, 32, 16)],
            registers,
            body,
            Vec::new(),
        );
        let spilled = fixture
            .spill(&selected, VirtualRegisterId(1))
            .expect("x86-64 8-byte spill slot (alignment <= 16) preserves RFLAGS");
        fixture
            .assign(&spilled)
            .expect("home assignment succeeds after Word spill");
    }

    // Positive twins 2 & 3: 128-bit Packed128 and 256-bit Packed256 direct frame spills preserve RFLAGS.
    for (bits, load_kind, load_key, store_kind, store_key, slot_size, slot_align, label) in [
        (
            128u16,
            Kind::PackedLoad128 { byte_offset: 0 },
            fixture.keys.packed_load_128.unwrap(),
            Kind::PackedStore128 { byte_offset: 16 },
            fixture.keys.packed_store_128.unwrap(),
            32u32,
            16u16,
            "Packed128",
        ),
        (
            256u16,
            Kind::PackedLoad256 { byte_offset: 0 },
            fixture.keys.packed_load_256.unwrap(),
            Kind::PackedStore256 { byte_offset: 32 },
            fixture.keys.packed_store_256.unwrap(),
            64u32,
            32u16,
            "Packed256",
        ),
    ] {
        let vector_class = fixture.row(load_key).operands[1].class;
        let mut body = fixture.body();
        let fa_id = body.local_address(local_slot, 0, 0);
        let load_id = body.push(load_kind, load_key, &[0, 1]);
        body.compare_immediate_zero(0);
        body.push(store_kind, store_key, &[0, 1]);
        body.push(
            Kind::MaterializeBooleanEqual,
            fixture.keys.materialize_boolean,
            &[2],
        );
        let registers = vec![
            fixture.gpr_scratch_from(0, fa_id, 0),
            plain_virtual_register(
                VirtualRegisterId(1),
                unsigned(bits),
                vector_class,
                VirtualRegisterOrigin::AbiTransport {
                    instruction: load_id,
                    place,
                    byte_offset: 0,
                },
            ),
            fixture.gpr_scratch(2),
        ];
        let selected = fixture.single_block(
            vec![make_slot(local_slot, slot_size, slot_align)],
            registers,
            body,
            Vec::new(),
        );
        let spilled = fixture
            .spill(&selected, VirtualRegisterId(1))
            .unwrap_or_else(|err| panic!("x86-64 {label} spill preserves RFLAGS: {err:?}"));
        fixture
            .assign(&spilled)
            .unwrap_or_else(|err| panic!("home assignment succeeds after {label} spill: {err:?}"));
    }
}

#[test]
fn synthetic_instruction_result_without_definition_site_admits_spill_and_rematerialization() {
    let fixture = SpillFixture::linux_x64();

    // Positive twin: synthetic InstructionResult with definition_site: None admits spill & remat.
    let mut body = fixture.body();
    let definition_id = body.materialize_u64(123, 0);
    body.copy_i64(0, 1);
    let registers = vec![
        fixture.gpr_result(VirtualRegisterId(0), definition_id.0, 1, None),
        fixture.gpr_scratch(1),
    ];
    let selected = fixture.single_block(Vec::new(), registers, body, Vec::new());

    let spilled = fixture
        .spill(&selected, VirtualRegisterId(0))
        .expect("synthetic InstructionResult with definition_site: None must admit spill");
    fixture
        .assign(&spilled)
        .expect("home assignment succeeds after synthetic spill");

    let remat = fixture
        .rematerialize(&selected, VirtualRegisterId(0))
        .expect(
            "synthetic InstructionResult with definition_site: None must admit rematerialization",
        );
    fixture
        .assign(&remat)
        .expect("home assignment succeeds after synthetic remat");

    // Negative twin: BlockParameter without definition_site still refuses.
    let mut bad_body = fixture.body();
    bad_body.copy_i64(0, 1);
    let bad_registers = vec![
        plain_virtual_register(
            VirtualRegisterId(0),
            unsigned(64),
            fixture.gpr_class,
            parameter_origin(value_id(1), SelectedBlockId(0), 0),
        ),
        fixture.gpr_scratch(1),
    ];
    let bad_selected = fixture.single_block(Vec::new(), bad_registers, bad_body, Vec::new());
    assert_eq!(
        fixture.spill(&bad_selected, VirtualRegisterId(0)).err(),
        Some(RuntimeSpillError::UnsupportedValue),
        "BlockParameter with missing definition_site must still refuse"
    );
}

#[test]
fn unreachable_block_uses_admit_spill_while_unreachable_def_to_reachable_use_rejects() {
    let fixture = SpillFixture::linux_x64();
    let v0 = VirtualRegisterId(0);
    let v1 = VirtualRegisterId(1);
    let blocks = vec![
        source_block(0, 1, Vec::new(), fixture.return_terminator(0, 1)),
        source_block(
            1,
            2,
            vec![
                fixture.materialize_u64(1, 77, v0),
                fixture.copy_i64(2, v0, v1),
            ],
            fixture.return_terminator(3, 2),
        ),
    ];
    let registers = vec![
        fixture.gpr_node_result(v0, 1, 1, 2, 0),
        fixture.gpr_scratch(1),
    ];
    let selected = fixture.program_from_blocks(Vec::new(), registers, Vec::new(), blocks);

    let dom = dominance(&selected);
    assert!(dom.is_reachable(0));
    assert!(!dom.is_reachable(1));
    assert!(!dom.dominates(1, 1));
    assert!(
        super::runtime_spill::require_dominated_uses(
            &dom,
            0,
            &selected.plan().functions[0],
            1,
            &[1]
        )
        .is_ok()
    );
    assert!(
        super::runtime_spill::require_dominated_uses(
            &dom,
            0,
            &selected.plan().functions[0],
            0,
            &[0, 1]
        )
        .is_ok()
    );
    assert_eq!(
        super::runtime_spill::require_dominated_uses(
            &dom,
            0,
            &selected.plan().functions[0],
            1,
            &[0]
        ),
        Err(RuntimeSpillError::UnsupportedUse)
    );

    let spilled =
        spill_selected_runtime_value(&selected, 0, v0, &fixture.environment, budget(), &dom)
            .expect("value defined and used inside an unreachable block must admit spill");
    fixture
        .assign(&spilled)
        .expect("home assignment succeeds after unreachable-block spill");
}

#[test]
fn deferred_spill_store_across_live_flags_admits_when_safe_and_refuses_on_early_use() {
    let fixture = SpillFixture::linux_x64();
    let load256_key = fixture.keys.packed_load_256.unwrap();
    let store256_key = fixture.keys.packed_store_256.unwrap();
    let vec256_class = fixture.row(load256_key).operands[1].class;
    let place = place_id(1);
    let local_slot = structural_slot(1, 1);

    let build_single_block = |use_before_flag_end: bool| {
        let mut body = fixture.body();
        let fa_id = body.local_address(local_slot, 0, 0);
        body.compare_immediate_zero(0);
        let load_id = body.push(Kind::PackedLoad256 { byte_offset: 0 }, load256_key, &[0, 1]);
        let mat_bool_id = if use_before_flag_end {
            body.push(
                Kind::PackedStore256 { byte_offset: 32 },
                store256_key,
                &[0, 1],
            );
            body.push(
                Kind::MaterializeBooleanEqual,
                fixture.keys.materialize_boolean,
                &[2],
            )
        } else {
            let mat = body.push(
                Kind::MaterializeBooleanEqual,
                fixture.keys.materialize_boolean,
                &[2],
            );
            body.push(
                Kind::PackedStore256 { byte_offset: 32 },
                store256_key,
                &[0, 1],
            );
            mat
        };
        let registers = vec![
            fixture.gpr_scratch_from(0, fa_id, 0),
            plain_virtual_register(
                VirtualRegisterId(1),
                unsigned(256),
                vec256_class,
                VirtualRegisterOrigin::AbiTransport {
                    instruction: load_id,
                    place,
                    byte_offset: 0,
                },
            ),
            fixture.gpr_scratch(2),
        ];
        (
            fixture.single_block(
                vec![make_slot(local_slot, 64, 32)],
                registers,
                body,
                Vec::new(),
            ),
            mat_bool_id,
        )
    };

    // Case 1: Packed256 defined inside live flags, used after MaterializeBooleanEqual.
    let (deferred_program, mat_bool_id) = build_single_block(false);
    let spilled = fixture
        .spill(&deferred_program, VirtualRegisterId(1))
        .expect("Packed256 definition inside live flags must defer its spill store past flag end");
    let instructions = &spilled.selected_plan().functions[0].blocks[0].instructions;
    assert!(
        instructions.iter().any(|inst| inst.id == mat_bool_id),
        "MaterializeBooleanEqual remains in block"
    );
    assert!(
        instructions.iter().any(|inst| {
            matches!(inst.kind, Kind::PackedStore256Frame { byte_offset: 0, .. })
                && inst
                    .operands
                    .iter()
                    .any(|operand| operand.virtual_register == VirtualRegisterId(1))
        }),
        "PackedStore256 spill store must be emitted"
    );
    fixture
        .assign(&spilled)
        .expect("home assignment succeeds after 16-byte aligned Packed256 spill store");

    // Case 2: v1 read before flags die (16-byte aligned direct Packed256 spill preserves RFLAGS).
    let (early_use_program, _) = build_single_block(true);
    let spilled_early = fixture
        .spill(&early_use_program, VirtualRegisterId(1))
        .expect("16-byte aligned Packed256 spill does not clobber RFLAGS even with early use");
    fixture
        .assign(&spilled_early)
        .expect("home assignment succeeds after 16-byte aligned Packed256 spill");

    // Case 3: flags stay live until the block's conditional branch terminator.
    let v0 = VirtualRegisterId(0);
    let v1 = VirtualRegisterId(1);
    let succ = |edge: u64| semantic_edge(edge, 1, 2);
    let blocks = vec![
        source_block(
            0,
            1,
            vec![
                fixture.frame_address(0, local_slot, 0, v0),
                fixture.instruction(
                    1,
                    Kind::CompareI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::unsigned(0),
                    },
                    fixture.keys.compare_i64_immediate,
                    &[v0],
                ),
                fixture.instruction(
                    2,
                    Kind::PackedLoad256 { byte_offset: 0 },
                    load256_key,
                    &[v0, v1],
                ),
            ],
            SelectedTerminator::ConditionalBranch {
                instruction: fixture.instruction(
                    3,
                    Kind::ConditionalBranchNonZero,
                    fixture.keys.conditional_branch,
                    &[],
                ),
                when_nonzero: succ(1),
                when_zero: succ(2),
            },
        ),
        source_block(
            1,
            2,
            vec![fixture.instruction(
                4,
                Kind::PackedStore256 { byte_offset: 32 },
                store256_key,
                &[v0, v1],
            )],
            fixture.return_terminator(5, 3),
        ),
    ];
    let registers = vec![
        fixture.gpr_scratch_at(v0, 0, 0),
        plain_virtual_register(
            v1,
            unsigned(256),
            vec256_class,
            VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(2),
                place,
                byte_offset: 0,
            },
        ),
    ];
    let branch_program = fixture.program_from_blocks(
        vec![make_slot(local_slot, 64, 32)],
        registers,
        Vec::new(),
        blocks,
    );
    let spilled_branch = fixture
        .spill(&branch_program, v1)
        .expect("16-byte aligned Packed256 spill preserves live flags across conditional branch");
    fixture
        .assign(&spilled_branch)
        .expect("home assignment succeeds after 16-byte aligned Packed256 spill");
}

#[test]
fn forty_live_scalar_float_scratch_registers_recover_via_direct_float_frame_spills() {
    const COUNT: u32 = 40;
    let add_form = selected_instructions::IeeeFloatArithmeticForm {
        operation: selected_instructions::IeeeFloatArithmeticOperation::Add,
        format: IeeeFloatFormat::Binary64,
    };
    let float_type = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SpillFixture::for_target(target);
        let fadd = fixture.keys.scalar_float_binary_reg.unwrap();
        let float_class = fixture.row(fadd).operands[0].class;
        let out_slot = inlined_slot(0);

        let mut body = fixture.body();
        body.materialize_u64(0x3ff0_0000_0000_0000, 0);
        body.push(
            Kind::BitsToFloat64,
            fixture.keys.bits_to_float64.unwrap(),
            &[0, 1],
        );
        let mut registers = vec![fixture.gpr_scratch(0), scratch(1, float_class, float_type)];

        let first_val = 2u32;
        for offset in 0..COUNT {
            let destination = first_val + offset;
            let left_operand = if offset == 0 { 1 } else { destination - 1 };
            body.push(
                Kind::ScalarFloatBinaryReg { form: add_form },
                fadd,
                &[left_operand, 1, destination],
            );
            registers.push(scratch(destination, float_class, float_type));
        }
        let mut accumulator = first_val + COUNT - 1;
        let mut next_register = first_val + COUNT;
        for offset in (0..COUNT - 1).rev() {
            let sum_register = next_register;
            next_register += 1;
            body.push(
                Kind::ScalarFloatBinaryReg { form: add_form },
                fadd,
                &[accumulator, first_val + offset, sum_register],
            );
            registers.push(scratch(sum_register, float_class, float_type));
            accumulator = sum_register;
        }
        let bits_register = next_register;
        let pointer_register = next_register + 1;
        body.push(
            Kind::Float64ToBits,
            fixture.keys.float64_to_bits.unwrap(),
            &[accumulator, bits_register],
        );
        body.local_address(out_slot, 0, pointer_register);
        body.store_word(0, pointer_register, bits_register);
        registers.push(fixture.gpr_scratch(bits_register));
        registers.push(fixture.gpr_scratch(pointer_register));

        let selected =
            fixture.single_block(vec![make_slot(out_slot, 8, 8)], registers, body, Vec::new());
        let initial_err = fixture.assign(&selected).unwrap_err();
        assert!(
            matches!(
                initial_err,
                RegisterHomeError::NoCompatibleHome { function: 0, .. }
            ),
            "{target:?}: expected initial NoCompatibleHome for 40 live floats, got {initial_err:?}"
        );
        let recovered = fixture
            .recover_after_failure(selected, initial_err)
            .unwrap_or_else(|err| {
                panic!(
                    "{target:?}: 40 live scalar float scratch registers must recover, got {err:?}"
                )
            });

        let function = &recovered.function;
        let instructions = &function.blocks[0].instructions;
        let float_stores = instructions
            .iter()
            .filter(|inst| matches!(inst.kind, Kind::StoreFloat64Frame { .. }))
            .count();
        let float_loads = instructions
            .iter()
            .filter(|inst| matches!(inst.kind, Kind::LoadFloat64Frame { .. }))
            .count();
        assert!(
            float_stores > 0 && float_loads > 0,
            "{target:?}: expected direct StoreFloat64Frame/LoadFloat64Frame spills (stores={float_stores}, loads={float_loads})"
        );
        let to_bits_count = instructions
            .iter()
            .filter(|inst| matches!(inst.kind, Kind::Float64ToBits))
            .count();
        assert_eq!(
            to_bits_count, 1,
            "{target:?}: direct float spilling must not emit Float64ToBits round-trips"
        );
        for slot in &function.local_storage_slots {
            if matches!(slot.id, LocalStorageSlotId::Spill { .. }) {
                assert_eq!(
                    (slot.byte_size, slot.alignment),
                    (8, 8),
                    "{target:?}: scalar float spill slot must be 8-byte aligned 8-byte storage"
                );
            }
        }
        fixture.verify_recovered_homes(&recovered);
    }
}

#[test]
fn packed_zero_pressure_recovers_without_frame_spills() {
    check_packed_pressure(true);
}

#[test]
fn packed_load_pressure_recovers_via_aligned_frame_spills() {
    check_packed_pressure(false);
}

fn check_packed_pressure(zeros: bool) {
    const COUNT: u32 = 40;
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SpillFixture::for_target(target);
        let zero = fixture.keys.packed_materialize_zero.unwrap();
        let store = fixture.keys.packed_store_128.unwrap();
        let frame_address = fixture.keys.frame_address.unwrap();
        let vector_class = fixture.row(zero).operands[0].class;
        let pointer_class = fixture.row(frame_address).operands[0].class;
        let array = inlined_slot(0);

        let mut body = fixture.body();
        body.local_address(array, 0, 0);
        let mut registers = vec![scratch(0, pointer_class, unsigned(64))];
        for vector in 1..=COUNT {
            if zeros {
                body.push(Kind::PackedMaterializeZero, zero, &[vector]);
            } else {
                body.push(
                    Kind::PackedLoad128 {
                        byte_offset: 16 * (vector - 1),
                    },
                    fixture.keys.packed_load_128.unwrap(),
                    &[0, vector],
                );
            }
            registers.push(scratch(vector, vector_class, unsigned(128)));
        }
        for vector in (1..=COUNT).rev() {
            body.push(
                Kind::PackedStore128 {
                    byte_offset: 16 * (vector - 1),
                },
                store,
                &[0, vector],
            );
        }
        let selected = fixture.single_block(
            vec![make_slot(array, 16 * COUNT, 16)],
            registers,
            body,
            Vec::new(),
        );
        let initial_err = fixture.assign(&selected).unwrap_err();
        assert!(
            matches!(
                initial_err,
                RegisterHomeError::NoCompatibleHome { function: 0, .. }
            ),
            "{target:?}: expected initial NoCompatibleHome for 40 live Vector128s, got {initial_err:?}"
        );
        let recovered = fixture
            .recover_after_failure(selected, initial_err)
            .unwrap_or_else(|err| {
                panic!("{target:?}: 40 live Vector128 registers must recover cleanly, got {err:?}")
            });

        let function = &recovered.function;
        let instructions = &function.blocks[0].instructions;
        let stores = instructions
            .iter()
            .filter(|inst| matches!(inst.kind, Kind::PackedStore128Frame { .. }))
            .count();
        let loads = instructions
            .iter()
            .filter(|inst| matches!(inst.kind, Kind::PackedLoad128Frame { .. }))
            .count();
        let spill_slots = function
            .local_storage_slots
            .iter()
            .filter(|slot| matches!(slot.id, LocalStorageSlotId::Spill { .. }))
            .count();
        assert_eq!(
            instructions
                .iter()
                .filter(|inst| matches!(inst.kind, Kind::PackedStore128 { .. }))
                .count(),
            COUNT as usize
        );
        if zeros {
            assert_eq!(
                (stores, loads, spill_slots),
                (0, 0, 0),
                "{target:?}: packed zero recovery"
            );
        } else {
            assert!(
                stores > 0 && loads > 0 && spill_slots > 0,
                "{target:?}: loaded vectors must spill"
            );
        }
        for slot in &function.local_storage_slots {
            if matches!(slot.id, LocalStorageSlotId::Spill { .. }) {
                assert_eq!(
                    (slot.byte_size, slot.alignment),
                    (16, 16),
                    "{target:?}: Vector128 spill slot must be 16-byte aligned 16-byte storage"
                );
            }
        }
        fixture.verify_recovered_homes(&recovered);
    }
}

fn recover_full_pressure(
    environment: &ValidatedTargetRegisterEnvironment,
    selected: &SelectedProgram,
) -> (
    usize,
    crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecovered,
) {
    use crate::allocation::assignment::runtime_spill::recovery::recover_single_function;
    use crate::allocation::home_assignment::compute::compute_function;
    use selected_instruction_analyses::UnsealedRecoveryFacts;

    let (availability, liveness, ranges, legality) = analyze_for_allocation(environment, selected);
    let mut pressure = vec![];
    let failure = compute_function(
        0,
        &legality.plan().functions[0],
        &ranges.plan().functions[0],
        Some(&selected.plan.functions[0]),
        environment.physical(),
        Some(&mut pressure),
    )
    .unwrap_err();
    let failure_count = pressure.len();
    pressure.reverse();
    pressure.pop();
    let facts = UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &legality);
    let recovered = recover_single_function(
        crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
            function_index: 0,
            initial_program: selected.clone(),
            initial_facts: facts,
            initial_failure: failure,
            pending_pressure: pressure,
            environment,
            availability: &availability,
            budget: budget(),
        },
    )
    .unwrap();
    (failure_count, recovered)
}

#[test]
fn direct_spill_batch_does_not_evict_extra_call_survivors() {
    check_call_pressure(false);
}

#[test]
fn short_lived_constants_do_not_disrupt_spilling_call_survivors() {
    check_call_pressure(true);
}

fn check_call_pressure(with_constants: bool) {
    use selected_instructions::SelectedCallTarget;

    let fixture = SpillFixture::for_target(NativeTarget::windows_x64());
    let mut body = fixture.body();
    let call = |machine| Kind::CallScalar {
        target: SelectedCallTarget::Machine(machine_id(machine)),
    };
    let result = |id, instruction| fixture.gpr_scratch_from(id, instruction, 1);

    body.push(call(2), fixture.keys.call_scalar[0], &[0]);
    body.copy_i64(0, 1);
    let mut registers = vec![fixture.gpr_scratch(0), result(1, SelectedInstructionId(1))];
    let mut held_results = Vec::new();
    for call_index in 0..24 {
        let constant = registers.len() as u32;
        if with_constants {
            let instruction = body.materialize_u64(call_index + 1, constant);
            registers.push(fixture.gpr_scratch_from(constant, instruction, 0));
        }
        let argument = registers.len() as u32;
        let returned = argument + 1;
        let held = argument + 2;
        let copy_argument = body.copy_i64(1, argument);
        let invoke = body.push(call(3), fixture.keys.call_scalar[1], &[argument, returned]);
        let copy_result = body.copy_i64(returned, held);
        registers.extend([
            result(argument, copy_argument),
            result(returned, invoke),
            result(held, copy_result),
        ]);
        if with_constants {
            body.compare_zero(constant);
        }
        held_results.push(held);
    }
    for held in held_results {
        body.compare_zero(held);
    }
    let selected = fixture.single_block(vec![], registers, body, vec![]);
    let (failure_count, recovered) = recover_full_pressure(&fixture.environment, &selected);
    assert_eq!(failure_count, if with_constants { 34 } else { 16 });
    fixture.verify_recovered_homes(&recovered);

    let mut constants = 0;
    let mut stores = 0;
    let mut reloads = 0;
    for row in &recovered.function.blocks[0].instructions {
        if matches!(row.kind, Kind::MaterializeI64 { .. }) {
            constants += 1;
        } else if let Kind::Store64 {
            slot: packed_slot, ..
        } = row.kind
            && let FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }) =
                packed_slot.expand()
        {
            assert_ne!(register, VirtualRegisterId(1), "keep the seed resident");
            stores += 1;
        } else if matches!(
                    row.kind,
                    Kind::Load64Frame {
        slot,
                        ..
                    } if matches!(slot.expand(), FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }))
                )
        {
            reloads += 1;
        }
    }
    if with_constants {
        assert!(constants <= 26, "unnecessary constant copies: {constants}");
    }
    assert_eq!((stores, reloads), (16, 16));
}

#[test]
fn loop_pressure_spills_the_vector_used_only_after_exit() {
    let (env, mut selected) = seventeen_live_vectors(unsigned(128));
    let keys = env.selected_keys();
    let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
    let entry = &mut function.blocks[0];
    let mut stores = entry.instructions.split_off((VECTORS + 1) as usize);
    let pointer = entry.instructions.pop().unwrap();
    let load = |id: u32| {
        crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            Kind::PackedLoad128 {
                byte_offset: 16 * id,
            },
            env.constraint(keys.packed_load_128.unwrap()).unwrap(),
            &[VirtualRegisterId(VECTORS), VirtualRegisterId(id)],
        )
    };
    let local_vector = load(entry.instructions.pop().unwrap().id.0);
    let loaded_vectors: Vec<_> = entry
        .instructions
        .iter()
        .map(|row| load(row.id.0))
        .collect();
    entry.instructions = std::iter::once(pointer).chain(loaded_vectors).collect();
    let exit_use = stores.pop().unwrap();
    let successor =
        |id: u32, edge: u64| semantic_edge_with_bindings(edge, id, u64::from(id) + 1, vec![]);
    let inst = |id, kind, key, regs: &[VirtualRegisterId]| {
        row_instruction(id, kind, env.constraint(key).unwrap(), regs)
    };
    let ret = std::mem::replace(
        &mut entry.terminator,
        jump_terminator(inst(100, Kind::Jump, keys.jump, &[]), successor(1, 2)),
    );
    let branch = |id, block, edge| {
        branch_zero_terminator(
            inst(
                id,
                Kind::ConditionalBranchZero,
                keys.conditional_branch,
                &[],
            ),
            successor(block + 1, edge + 1),
            successor(block, edge),
        )
    };
    let compare = |id| {
        inst(
            id,
            Kind::CompareI64Zero,
            keys.compare_i64_zero,
            &[VirtualRegisterId(VECTORS)],
        )
    };
    let mut body = vec![local_vector];
    body.extend(stores);
    body.push(compare(101));
    let mut later = vec![exit_use.clone()];
    for id in 103..111 {
        let mut row = exit_use.clone();
        row.id = SelectedInstructionId(id);
        later.push(row);
    }
    later.push(compare(111));
    for (id, instructions, terminator) in [
        (1, body, branch(102, 1, 3)),
        (2, later, branch(112, 2, 5)),
        (3, vec![], ret),
    ] {
        function.blocks.push(source_block(
            id,
            u64::from(id) + 1,
            instructions,
            terminator,
        ));
    }
    let (_, recovered) = recover_full_pressure(&env, &selected);
    let traffic: Vec<_> = recovered
        .function
        .blocks
        .iter()
        .map(|block| {
            block
                .instructions
                .iter()
                .filter_map(|row| {
                    if let Kind::PackedLoad128Frame {
                        slot: packed_slot, ..
                    } = row.kind
                        && let FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }) =
                            packed_slot.expand()
                    {
                        Some(("reload", register.0))
                    } else if let Kind::PackedStore128Frame {
                        slot: packed_slot, ..
                    } = row.kind
                        && let FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }) =
                            packed_slot.expand()
                    {
                        Some(("store", register.0))
                    } else {
                        None
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect();

    assert_eq!(
        traffic,
        [vec![("store", 0)], vec![], vec![("reload", 0)], vec![]]
    );
    Arc::make_mut(&mut selected.plan)
        .functions
        .replace_shared(0, recovered.function);
    assign(&env, &selected).expect("the rewritten program assigns all 17 vector homes");
}

#[test]
fn x86_incoming_stack_arg_load_rematerializes_without_spill_slot_across_live_flags() {
    let fixture = SpillFixture::linux_x64();
    let incoming_slot = FrameStorageSlotId::Incoming {
        parameter_index: 6,
        abi_stack_byte_offset: 0,
    };
    let load_kind = Kind::Load64Frame {
        slot: incoming_slot.into(),
        byte_offset: 0,
    };
    let mut body = fixture.body();
    let load_id = body.push(load_kind, fixture.keys.load64_frame.unwrap(), &[0]);
    body.compare_immediate_zero(0);
    body.push(
        Kind::WrappingAddI64Immediate { offset: 1 },
        fixture.keys.add_i64_immediate,
        &[0, 1],
    );
    body.push(
        Kind::MaterializeBooleanEqual,
        fixture.keys.materialize_boolean,
        &[2],
    );
    let registers = vec![
        fixture.gpr_scratch_from(0, load_id, 0),
        fixture.gpr_scratch(1),
        fixture.gpr_scratch(2),
    ];
    let selected = fixture.single_block(Vec::new(), registers, body, Vec::new());
    let remat = fixture
        .rematerialize(&selected, VirtualRegisterId(0))
        .expect("incoming stack-arg Load64Frame must rematerialize cleanly across live flags");
    assert!(
        remat.selected_plan().functions[0]
            .contracts
            .local_storage_slots
            .is_empty(),
        "rematerializing an incoming stack arg must not allocate a local spill slot"
    );
    let incoming_loads = remat.selected_plan().functions[0].blocks[0]
        .instructions
        .iter()
        .filter(|inst| inst.kind == load_kind)
        .count();
    assert!(
        incoming_loads >= 3,
        "expected incoming stack-arg load rematerialized before uses, got {incoming_loads}"
    );
    fixture
        .assign(&remat)
        .expect("home assignment succeeds after incoming arg remat");
}

#[test]
fn x86_byte_literal_image_address_and_incoming_frame_address_rematerialize() {
    let fixture = SpillFixture::linux_x64();
    let incoming_slot = FrameStorageSlotId::Incoming {
        parameter_index: 6,
        abi_stack_byte_offset: 0,
    };
    let mut images = selected_instructions::SelectedPayloads::default();
    for (def_kind, def_key, with_flags, label) in [
        (
            Kind::ImageAddress {
                reference: images.push_image(
                    selected_instructions::SelectedImageAddressReference::ByteLiteral {
                        operation: operation_id(1),
                        place: place_id(1),
                    },
                ),
            },
            fixture.keys.byte_literal_image_address.unwrap(),
            false,
            "ByteLiteral ImageAddress",
        ),
        (
            Kind::FrameAddress {
                slot: incoming_slot.into(),
                byte_offset: 0,
            },
            fixture.keys.frame_address.unwrap(),
            true,
            "Incoming FrameAddress",
        ),
    ] {
        let mut body = fixture.body();
        let definition = body.push(def_kind, def_key, &[0]);
        if with_flags {
            body.compare_immediate_zero(0);
            body.push(
                Kind::WrappingAddI64Immediate { offset: 1 },
                fixture.keys.add_i64_immediate,
                &[0, 1],
            );
            body.push(
                Kind::MaterializeBooleanEqual,
                fixture.keys.materialize_boolean,
                &[2],
            );
        } else {
            body.push(
                Kind::WrappingAddI64Immediate { offset: 4 },
                fixture.keys.add_i64_immediate,
                &[0, 1],
            );
            body.push(
                Kind::WrappingAddI64Immediate { offset: 8 },
                fixture.keys.add_i64_immediate,
                &[0, 2],
            );
        }
        let registers = vec![
            fixture.gpr_scratch_from(0, definition, 0),
            fixture.gpr_scratch(1),
            fixture.gpr_scratch(2),
        ];
        let mut selected = fixture.single_block(Vec::new(), registers, body, Vec::new());
        Arc::make_mut(&mut selected.plan).functions[0].payloads = images.clone();
        let remat = fixture
            .rematerialize(&selected, VirtualRegisterId(0))
            .unwrap_or_else(|err| panic!("{label} must rematerialize cleanly: {err:?}"));
        assert!(
            remat.selected_plan().functions[0]
                .contracts
                .local_storage_slots
                .is_empty(),
            "rematerializing {label} must not allocate a spill slot"
        );
        fixture
            .assign(&remat)
            .unwrap_or_else(|err| panic!("home assignment succeeds after {label} remat: {err:?}"));
    }
}

#[test]
fn x86_call_boundary_split_and_call_free_loop_preheader_hoist_eliminate_loop_reloads() {
    let fixture = SpillFixture::linux_x64();
    let call_key = fixture.keys.call_unit[0];
    let v0 = VirtualRegisterId(0);
    let v1 = VirtualRegisterId(1);
    let v2 = VirtualRegisterId(2);
    let v3 = VirtualRegisterId(3);
    let succ = |id: u32, edge: u64| semantic_edge(edge, id, u64::from(id) + 1);
    let add_imm = |id: u32, offset: i32, src: VirtualRegisterId, dst: VirtualRegisterId| {
        fixture.instruction(
            id,
            Kind::WrappingAddI64Immediate { offset },
            fixture.keys.add_i64_immediate,
            &[src, dst],
        )
    };
    let call_unit = |id: u32| {
        fixture.instruction(
            id,
            Kind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(machine_id(2)),
            },
            call_key,
            &[],
        )
    };
    let entry_registers = |include_v3: bool| {
        let mut registers = vec![
            fixture.gpr_scratch_at(v0, 0, 1),
            fixture.entry_gpr(v1, 0, 1),
            fixture.gpr_scratch(2),
        ];
        if include_v3 {
            registers.push(fixture.gpr_scratch(3));
        }
        registers
    };
    let make_loop_block =
        |block_number: u32, first_inst_id: u32, exit_block: u32, back_edge: u64, exit_edge: u64| {
            source_block(
                block_number,
                u64::from(block_number) + 1,
                vec![
                    add_imm(first_inst_id, 1, v0, v2),
                    fixture.compare_zero(first_inst_id + 1, v2),
                ],
                fixture.branch_zero_terminator(
                    first_inst_id + 2,
                    semantic_edge(exit_edge, exit_block, u64::from(exit_block) + 1),
                    semantic_edge(back_edge, block_number, u64::from(block_number) + 1),
                ),
            )
        };

    // Case 1: `B0 (def v0) -> B1 (call-free loop using v0) -> B2 (call; use v0; ret)`.
    {
        let blocks = vec![
            source_block(
                0,
                1,
                vec![add_imm(0, 7, v1, v0)],
                fixture.jump_terminator(100, succ(1, 2)),
            ),
            make_loop_block(1, 101, 2, 3, 4),
            source_block(
                2,
                3,
                vec![call_unit(104), add_imm(105, 2, v0, v3)],
                fixture.return_terminator(106, 1),
            ),
        ];
        let selected =
            fixture.program_from_blocks(Vec::new(), entry_registers(true), Vec::new(), blocks);
        let spilled = fixture
            .spill(&selected, v0)
            .expect("call-boundary split spill succeeds");
        let function = &spilled.selected_plan().functions[0];
        assert_eq!(
            count_load64_frame(&function.blocks[1]),
            0,
            "hot call-free loop B1 must have ZERO stack reloads"
        );
        assert_eq!(
            count_load64_frame(&function.blocks[2]),
            1,
            "cold post-call block B2 must reload v0 once"
        );
        fixture
            .assign(&spilled)
            .expect("home assignment succeeds after call-boundary split");
    }

    // Case 2: `B0 (def v0; call; jmp B1) -> B1 (call-free loop using v0) -> B2 (ret)`.
    {
        let blocks = vec![
            source_block(
                0,
                1,
                vec![add_imm(0, 7, v1, v0), call_unit(1)],
                fixture.jump_terminator(100, succ(1, 2)),
            ),
            make_loop_block(1, 101, 2, 3, 4),
            source_block(2, 3, Vec::new(), fixture.return_terminator(106, 1)),
        ];
        let selected =
            fixture.program_from_blocks(Vec::new(), entry_registers(false), Vec::new(), blocks);
        let spilled = fixture
            .spill(&selected, v0)
            .expect("call-free loop preheader hoist spill succeeds");
        let function = &spilled.selected_plan().functions[0];
        assert_eq!(
            count_load64_frame(&function.blocks[0]),
            1,
            "preheader B0 must hoist 1 Load64Frame"
        );
        assert_eq!(
            count_load64_frame(&function.blocks[1]),
            0,
            "hot call-free loop B1 must have ZERO reloads"
        );
        fixture
            .assign(&spilled)
            .expect("home assignment succeeds after preheader hoist");
    }

    // Case 3: Leaf function with multi-predecessor loop entry diamond: B0 -> {B1, B2} -> B3 (loop) -> B4 (ret).
    {
        let blocks = vec![
            source_block(
                0,
                1,
                vec![add_imm(0, 7, v1, v0), fixture.compare_zero(1, v1)],
                fixture.branch_zero_terminator(100, succ(2, 3), succ(1, 2)),
            ),
            source_block(1, 2, Vec::new(), fixture.jump_terminator(101, succ(3, 4))),
            source_block(2, 3, Vec::new(), fixture.jump_terminator(102, succ(3, 5))),
            make_loop_block(3, 103, 4, 6, 7),
            source_block(4, 5, Vec::new(), fixture.return_terminator(106, 1)),
        ];
        let selected =
            fixture.program_from_blocks(Vec::new(), entry_registers(false), Vec::new(), blocks);
        let spilled = fixture
            .spill(&selected, v0)
            .expect("leaf multi-predecessor loop idom hoist spill succeeds");
        let function = &spilled.selected_plan().functions[0];
        assert_eq!(
            count_load64_frame(&function.blocks[0]),
            1,
            "idom(B3)==B0 must hoist 1 Load64Frame"
        );
        assert_eq!(
            count_load64_frame(&function.blocks[3]),
            0,
            "multi-predecessor loop B3 must have ZERO reloads"
        );
        fixture
            .assign(&spilled)
            .expect("home assignment succeeds after idom hoist");
    }
}

fn shared_borrow(selected: &mut SelectedProgram, shared_place: PlaceId) {
    let structure_type = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
    let plan = std::sync::Arc::make_mut(&mut selected.plan);
    let contracts = std::sync::Arc::make_mut(&mut plan.functions[0].contracts);
    contracts.structural = Some(target_vocabulary::LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        parameters: std::sync::Arc::from([target_vocabulary::LegalizedCallUnitParameter {
            semantic: terminal_psi::StructuralParameterDeclaration {
                place: shared_place,
                position: 0,
                structural_type: structure_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                access: terminal_psi::StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
            target: target_vocabulary::TargetStructuralParameter {
                place: shared_place,
                structural_type: structure_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                access: terminal_psi::StructuralAccess::SharedBorrow,
                projected_qualifications: std::sync::Arc::from([]),
                shape: calling_conventions::ValueShape::integer(8, 8),
                placement: calling_conventions::ValuePlacement {
                    shape: calling_conventions::ValueShape::integer(8, 8),
                    locations: Vec::new(),
                },
            },
        }]),
        structural_places: std::sync::Arc::from([]),
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
    });
}

fn build_readonly_packed_load256(
    fixture: &SpillFixture,
    byte_offset: u32,
    use_shared_borrow: bool,
    second_add: bool,
    extra_materialize: Option<(u32, u128)>,
    provenance: selected_instructions::SelectedInstructionProvenance,
    memory_accesses: Vec<SelectedMemoryAccess>,
) -> SelectedProgram {
    let load256_key = fixture.keys.packed_load_256.unwrap();
    let add_key = fixture
        .keys
        .for_semantic(selected_instructions::MachineSemanticKind::PackedAddI16x16Reg)
        .unwrap();
    let vector_class = fixture.row(load256_key).operands[1].class;
    let vector_type = unsigned(256);
    let shared_place = place_id(1);

    let mut body = fixture.body();
    let load_def = body.push(Kind::PackedLoad256 { byte_offset }, load256_key, &[0, 1]);
    body.instructions[0].provenance = provenance;
    if let Some((reg, immediate)) = extra_materialize {
        body.materialize_u64(immediate, reg);
    }
    body.push(Kind::PackedAddI16x16Reg, add_key, &[1, 1, 2]);
    if second_add {
        body.push(Kind::PackedAddI16x16Reg, add_key, &[1, 2, 3]);
    }

    let base_origin = if use_shared_borrow {
        VirtualRegisterOrigin::StructuralParameter {
            parameter_index: 0,
            place: shared_place,
        }
    } else {
        VirtualRegisterOrigin::EntryParameter {
            parameter_index: 0,
            source_value: value_id(1),
        }
    };
    let mut registers = vec![
        plain_virtual_register(
            VirtualRegisterId(0),
            unsigned(64),
            fixture.gpr_class,
            base_origin,
        ),
        scratch_at(1, vector_class, vector_type, load_def, 1),
        scratch(2, vector_class, vector_type),
    ];
    if second_add {
        registers.push(scratch(3, vector_class, vector_type));
    }
    if let Some((reg, _)) = extra_materialize {
        registers.push(fixture.gpr_scratch(reg));
    }
    let mut selected = fixture.single_block(Vec::new(), registers, body, memory_accesses);
    if use_shared_borrow {
        shared_borrow(&mut selected, shared_place);
    }
    selected
}

fn operation_work_provenance(
    operation_number: u64,
) -> selected_instructions::SelectedInstructionProvenance {
    let operation = operation_id(operation_number);
    selected_instructions::SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![operation],
            work: vec![operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(operation),
                units: 1,
            }],
            ..Default::default()
        },
    )
}

#[test]
fn packed_broadcast_requires_a_stable_scalar_and_load_requires_a_shared_base() {
    let fixture = SpillFixture::linux_x64();
    let keys = &fixture.keys;
    for (kind, key, store, store_key, bits) in [
        (
            Kind::PackedBroadcastGpr {
                lane_bytes: 4,
                half_width: false,
            },
            keys.packed_broadcast_gpr.unwrap(),
            Kind::PackedStore128 { byte_offset: 0 },
            keys.packed_store_128.unwrap(),
            128,
        ),
        (
            Kind::PackedBroadcastGpr256 { lane_bytes: 4 },
            keys.packed_load_256.unwrap(),
            Kind::PackedStore256 { byte_offset: 0 },
            keys.packed_store_256.unwrap(),
            256,
        ),
        (
            Kind::PackedBroadcastGpr512 { lane_bytes: 4 },
            keys.packed_load_512.unwrap(),
            Kind::PackedStore512 { byte_offset: 0 },
            keys.packed_store_512.unwrap(),
            512,
        ),
        (
            Kind::PackedLoad512 { byte_offset: 64 },
            keys.packed_load_512.unwrap(),
            Kind::PackedStore512 { byte_offset: 0 },
            keys.packed_store_512.unwrap(),
            512,
        ),
    ] {
        let vector_class = fixture.row(key).operands[1].class;
        for redefine in [false, true] {
            let mut body = fixture.body();
            body.materialize_u64(7, 0);
            body.push(kind, key, &[0, 1]);
            body.materialize_u64(9, if redefine { 0 } else { 2 });
            body.push(store, store_key, &[0, 1]);
            let mut registers = vec![
                fixture.gpr_scratch(0),
                scratch_at(1, vector_class, unsigned(bits), SelectedInstructionId(1), 1),
            ];
            if !redefine {
                registers.push(fixture.gpr_scratch(2));
            }
            let selected = fixture.single_block(Vec::new(), registers, body, Vec::new());
            let result = fixture.rematerialize(&selected, VirtualRegisterId(1));
            if redefine || matches!(kind, Kind::PackedLoad512 { .. }) {
                assert!(matches!(
                    result,
                    Err(RuntimeRematerializationError::UnsupportedValue)
                ));
            } else {
                let rematerialized = result.unwrap();
                let regenerated =
                    &rematerialized.selected_plan().functions[0].blocks[0].instructions[3];
                assert_eq!(regenerated.kind, kind);
                assert_eq!(
                    regenerated.operands[0].virtual_register,
                    VirtualRegisterId(0)
                );
            }
        }
    }
}

#[test]
fn zmm_pressure_rematerializes_without_spill_slots() {
    let fixture = SpillFixture::linux_x64();
    let load = fixture.keys.packed_load_512.unwrap();
    let vector_class = fixture.row(load).operands[1].class;
    let scalar_class = fixture.row(load).operands[0].class;
    assert_eq!(homes_in(&fixture.environment, vector_class), 32);
    for (kind, key) in [
        (
            Kind::PackedMaterializeZero512,
            fixture.keys.packed_materialize_zero_512.unwrap(),
        ),
        (Kind::PackedLoad512 { byte_offset: 64 }, load),
        (Kind::PackedBroadcastGpr512 { lane_bytes: 4 }, load),
    ] {
        let mut body = fixture.body();
        let place = place_id(1);
        let mut registers = vec![scratch(0, scalar_class, unsigned(64))];
        if matches!(kind, Kind::PackedLoad512 { .. }) {
            registers[0].origin = VirtualRegisterOrigin::StructuralParameter {
                parameter_index: 0,
                place,
            };
        } else {
            body.materialize_u64(7, 0);
        }
        for vector in 1..=33 {
            let operands = [0, vector];
            let first = usize::from(kind == Kind::PackedMaterializeZero512);
            let instruction = body.push(kind, key, &operands[first..]);
            registers.push(scratch_at(
                vector,
                vector_class,
                unsigned(512),
                instruction,
                (1 - first) as u16,
            ));
        }
        let output = inlined_slot(0);
        let address_instruction = body.local_address(output, 0, 34);
        registers.push(scratch_at(
            34,
            scalar_class,
            unsigned(64),
            address_instruction,
            0,
        ));
        for vector in (1..=33).rev() {
            body.push(
                Kind::PackedStore512 {
                    byte_offset: (vector - 1) * 64,
                },
                fixture.keys.packed_store_512.unwrap(),
                &[34, vector],
            );
        }
        let mut selected = fixture.single_block(
            vec![make_slot(output, 33 * 64, 16)],
            registers,
            body,
            Vec::new(),
        );
        if matches!(kind, Kind::PackedLoad512 { .. }) {
            shared_borrow(&mut selected, place);
        }
        with_x86_feature(&mut selected, target::X86TargetFeature::Avx512f);
        let initial_err = fixture.assign(&selected).unwrap_err();
        assert!(matches!(
            initial_err,
            RegisterHomeError::NoCompatibleHome { .. }
        ));
        let recovered = fixture
            .recover_after_failure(selected, initial_err)
            .unwrap();
        let function = &recovered.function;
        assert_eq!(function.local_storage_slots.len(), 1, "{kind:?} spilled");
        assert_eq!(function.local_storage_slots[0].id, output);
        assert!(
            function.blocks[0].instructions.windows(2).any(|pair| {
                pair[0].kind == kind
                    && matches!(pair[1].kind, Kind::PackedStore512 { .. })
                    && pair[0].operands.last().unwrap().virtual_register
                        == pair[1].operands[1].virtual_register
            }),
            "{kind:?} was not regenerated"
        );
    }
}

#[test]
fn x86_readonly_packed_load256_rematerializes_without_spill_slot_while_unknown_base_rejects() {
    let fixture = SpillFixture::linux_x64();

    // 1. Positive: PackedLoad256 from a SharedBorrow structural parameter rematerializes cleanly.
    let shared_program = build_readonly_packed_load256(
        &fixture,
        32,
        true,
        true,
        None,
        Default::default(),
        Vec::new(),
    );
    let remat = fixture
        .rematerialize(&shared_program, VirtualRegisterId(1))
        .expect("read-only SharedBorrow PackedLoad256 must rematerialize cleanly");
    assert!(
        remat.selected_plan().functions[0]
            .contracts
            .local_storage_slots
            .is_empty(),
        "rematerializing read-only PackedLoad256 must not allocate a spill slot"
    );
    fixture
        .assign(&remat)
        .expect("home assignment succeeds after PackedLoad256 remat");

    // 2. Negative: PackedLoad256 from an unknown EntryParameter pointer (not SharedBorrow) rejects.
    let unknown_program = build_readonly_packed_load256(
        &fixture,
        0,
        false,
        false,
        None,
        Default::default(),
        Vec::new(),
    );
    assert!(
        fixture
            .rematerialize(&unknown_program, VirtualRegisterId(1))
            .is_err(),
        "PackedLoad256 from non-proven-readonly base must NOT rematerialize"
    );
}

#[test]
fn runtime_spill_and_rematerialization_refuse_borrowed_case_dispatch_pointer() {
    let fixture = SpillFixture::linux_x64();
    let build_program = |attach_borrowed_case: bool| {
        let structural_case =
            attach_borrowed_case.then(|| selected_instructions::SelectedStructuralCaseEdge {
                source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    place: place_id(1),
                    pointer: VirtualRegisterId(0),
                    byte_size: 16,
                },
                case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                case_tag: 0,
                payloads: Vec::new(),
                cleanup_actions: Vec::new(),
            });
        let mut jump_successor = semantic_edge(1, 1, 2);
        jump_successor.structural_case = structural_case;
        let blocks = vec![
            source_block(
                0,
                1,
                vec![
                    fixture.materialize_u64(0, 42, VirtualRegisterId(0)),
                    fixture.copy_i64(1, VirtualRegisterId(0), VirtualRegisterId(1)),
                ],
                fixture.jump_terminator(10, jump_successor),
            ),
            source_block(1, 2, Vec::new(), fixture.return_terminator(11, 2)),
        ];
        let registers = vec![
            fixture.gpr_scratch_at(VirtualRegisterId(0), 0, 0),
            fixture.gpr_scratch(1),
        ];
        fixture.program_from_blocks(Vec::new(), registers, Vec::new(), blocks)
    };

    // Positive control without Borrowed case dispatch pointer: both rematerialization and spill succeed.
    let without_case = build_program(false);
    assert!(
        fixture
            .rematerialize(&without_case, VirtualRegisterId(0))
            .is_ok(),
        "control constant v0 without Borrowed case pointer should rematerialize"
    );
    assert!(
        fixture.spill(&without_case, VirtualRegisterId(0)).is_ok(),
        "control constant v0 without Borrowed case pointer should spill"
    );

    // With Borrowed { pointer: v0 }: rematerialization still fails closed, while
    // runtime spill admits v0 by emitting an end-of-block reload and rewriting
    // `structural_case.source.pointer` to the reloaded register.
    let with_case = build_program(true);
    assert!(matches!(
        fixture.rematerialize(&with_case, VirtualRegisterId(0)),
        Err(RuntimeRematerializationError::UnsupportedUse)
    ));
    let spilled = fixture
        .spill(&with_case, VirtualRegisterId(0))
        .expect("runtime spill should reload and rewrite Borrowed case dispatch pointer");
    let rewritten_fn = &spilled.transformed().functions[0];
    let SelectedTerminator::Jump { successor, .. } = &rewritten_fn.blocks[0].terminator else {
        panic!("expected Jump terminator");
    };
    let case = successor
        .structural_case
        .as_ref()
        .expect("expected preserved structural_case");
    let selected_instructions::SelectedCaseDispatchSource::Borrowed {
        pointer: rewritten_pointer,
        ..
    } = case.source
    else {
        panic!("expected Borrowed case dispatch source");
    };
    assert_ne!(
        rewritten_pointer,
        VirtualRegisterId(0),
        "Borrowed case dispatch pointer must be rewritten to the reloaded register"
    );
    assert!(
        rewritten_fn.blocks[0].instructions.iter().any(|inst| {
            inst.operands.iter().any(|operand| {
                operand.virtual_register == rewritten_pointer
                    && operand.access == RegisterOperandAccess::Def
            })
        }),
        "reloaded Borrowed case dispatch pointer must be defined in the block"
    );
}

#[test]
fn multi_def_instruction_result_with_pre_origin_use_admits_spill_and_refuses_undefined_path() {
    let fixture = SpillFixture::macos_arm64();
    let v0 = VirtualRegisterId(0);
    let v1 = VirtualRegisterId(1);
    let v2 = VirtualRegisterId(2);
    let v3 = VirtualRegisterId(3);
    let v4 = VirtualRegisterId(4);
    let v5 = VirtualRegisterId(5);

    // CFG: b0 (optionally defines v0) -> b1 (uses v0) -> b2 (uses v0 before origin def, redefines v0, uses v0 after).
    let build_program = |define_in_preheader: bool| {
        let mut b0_insts = vec![
            fixture.materialize_u64(1, 11, v1),
            fixture.materialize_u64(2, 22, v4),
        ];
        if define_in_preheader {
            b0_insts.push(fixture.copy_i64(3, v1, v0));
        }
        let origin_def_id = 6;
        let blocks = vec![
            source_block(
                0,
                1,
                b0_insts,
                fixture.jump_terminator(100, semantic_edge(1, 1, 2)),
            ),
            source_block(
                1,
                2,
                vec![fixture.copy_i64(4, v0, v2)],
                fixture.jump_terminator(101, semantic_edge(2, 2, 3)),
            ),
            source_block(
                2,
                3,
                vec![
                    fixture.copy_i64(5, v0, v3),
                    fixture.copy_i64(origin_def_id, v4, v0),
                    fixture.copy_i64(7, v0, v5),
                ],
                fixture.return_terminator(102, 3),
            ),
        ];
        let registers = vec![
            fixture.gpr_result(v0, origin_def_id, 1, None),
            fixture.gpr_scratch(1),
            fixture.gpr_scratch(2),
            fixture.gpr_scratch(3),
            fixture.gpr_scratch(4),
            fixture.gpr_scratch(5),
        ];
        fixture.program_from_blocks(Vec::new(), registers, Vec::new(), blocks)
    };

    // Positive: preheader defines v0 before any use in b1 or b2.
    let valid = build_program(true);
    let spilled = fixture
        .spill(&valid, v0)
        .expect("multi-def InstructionResult defined on all paths must admit spill");
    fixture
        .assign(&spilled)
        .expect("home assignment succeeds after multi-def spill");

    let transformed_fn = &spilled.transformed().functions[0];
    let spill_store_count = |block: &SelectedBlock| {
        block
            .instructions
            .iter()
            .filter(|inst| {
                matches!(
                    inst.kind,
                    Kind::Store64 {
slot,
                        ..
                    } if matches!(slot.expand(), FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }))
                )
            })
            .count()
    };
    assert_eq!(
        spill_store_count(&transformed_fn.blocks[0]),
        1,
        "preheader def must emit a spill store"
    );
    assert_eq!(
        spill_store_count(&transformed_fn.blocks[2]),
        1,
        "origin def in b2 must emit a spill store"
    );
    assert!(
        count_load64_frame(&transformed_fn.blocks[2]) >= 1,
        "pre-origin use in b2 must reload from the spill slot"
    );

    // Negative twin: without the preheader def, b1 and b2 use v0 before any definition.
    let invalid = build_program(false);
    assert_eq!(
        fixture.spill(&invalid, v0).err(),
        Some(RuntimeSpillError::UnsupportedUse),
        "single-def InstructionResult with use-before-def must still fail closed"
    );
}

#[test]
fn read_only_packed_load_refuses_loaded_abi_transport_pointer_and_duplicate_work() {
    let fixture = SpillFixture::linux_x64();
    let load256_key = fixture.keys.packed_load_256.unwrap();
    let add_key = fixture
        .keys
        .for_semantic(selected_instructions::MachineSemanticKind::PackedAddI16x16Reg)
        .unwrap();
    let vec256_class = fixture.row(load256_key).operands[1].class;
    let vec256_type = unsigned(256);
    let shared_place = place_id(1);

    // 1. Negative: an `AbiTransport` produced by `Load64` from a SharedBorrow struct may point to mutable memory.
    {
        let mut body = fixture.body();
        let ptr_load = body.load64(0, 0, 1);
        let load_def = body.push(Kind::PackedLoad256 { byte_offset: 0 }, load256_key, &[1, 2]);
        body.push(Kind::PackedAddI16x16Reg, add_key, &[2, 2, 3]);
        body.push(Kind::PackedAddI16x16Reg, add_key, &[2, 3, 4]);
        let registers = vec![
            plain_virtual_register(
                VirtualRegisterId(0),
                unsigned(64),
                fixture.gpr_class,
                VirtualRegisterOrigin::StructuralParameter {
                    parameter_index: 0,
                    place: shared_place,
                },
            ),
            plain_virtual_register(
                VirtualRegisterId(1),
                unsigned(64),
                fixture.gpr_class,
                VirtualRegisterOrigin::AbiTransport {
                    instruction: ptr_load,
                    place: shared_place,
                    byte_offset: 0,
                },
            ),
            scratch_at(2, vec256_class, vec256_type, load_def, 1),
            scratch(3, vec256_class, vec256_type),
            scratch(4, vec256_class, vec256_type),
        ];
        let mut selected = fixture.single_block(Vec::new(), registers, body, Vec::new());
        shared_borrow(&mut selected, shared_place);
        assert!(
            fixture
                .rematerialize(&selected, VirtualRegisterId(2))
                .is_err(),
            "PackedLoad256 off a Load64-defined AbiTransport pointer must be refused"
        );
    }

    // 2. Negative: a multi-use `ReadOnlyPackedLoad` carrying a `WorkSettlement` must be refused.
    let work_program = build_readonly_packed_load256(
        &fixture,
        0,
        true,
        true,
        None,
        operation_work_provenance(1),
        Vec::new(),
    );
    assert!(
        fixture
            .rematerialize(&work_program, VirtualRegisterId(1))
            .is_err(),
        "multi-use non-constant rematerialization with provenance.work must be refused"
    );
}

#[test]
fn remat_and_spill_preserve_terminator_claim_completion_and_hosted_exit_anchors() {
    use selected_instructions::{SelectedBoundarySettlement, SelectedBoundarySettlementPayload};

    let fixture = SpillFixture::linux_x64();
    let exit_row = fixture.row(fixture.keys.hosted_exit_process_i32.unwrap());
    let exit_edge = edge_id(9);
    let exit_value = value_id(5);
    let claim_operation = operation_id(11);
    let boundary = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();

    let claim_settlement = |instruction_index: u32| SelectedBoundarySettlement {
        block: SelectedBlockId(0),
        instruction_index,
        settlement: SelectedBoundarySettlementPayload::ClaimCompletion(
            target_vocabulary::LegalizedBoundarySettlement {
                operation: claim_operation,
                boundary,
                provider_execution:
                    target_vocabulary::ProviderExecutionBinding::from_execution_record(
                        target_vocabulary::ProviderPlanReportIdentity::new(1).unwrap(),
                        1,
                        2,
                        3,
                        4,
                    )
                    .unwrap(),
                realization: target_vocabulary::ClaimCompletionOnlyRealization,
                arguments: Arc::from([]),
                completion_claim_sources: Arc::from([]),
                completion_receipts: Arc::from([]),
                work: Arc::from([]),
                effect: operation_evidence::provenance::EffectLink {
                    input: 1,
                    output: 2,
                },
                ownership: Arc::from([]),
            },
        ),
    };
    let hosted_exit_settlement = |instruction_index: u32| SelectedBoundarySettlement {
        block: SelectedBlockId(0),
        instruction_index,
        settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
            edge: exit_edge,
            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            boundary,
            source: exit_value,
        },
    };
    let build_exit_program = |body: Body<'_>, regs: Vec<VirtualRegister>, exit_vreg: u32| {
        let old_len = body.instructions.len() as u32;
        let mut selected = fixture.single_block(Vec::new(), regs, body, Vec::new());
        let func = &mut Arc::make_mut(&mut selected.plan).functions[0];
        let mut exit_instruction = crate::allocation::rewrites::instruction(
            SelectedInstructionId(old_len),
            Kind::HostedExitProcessI32,
            exit_row,
            &[VirtualRegisterId(exit_vreg)],
        );
        exit_instruction.provenance =
            selected_instructions::SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    edges: vec![exit_edge],
                    values: vec![exit_value],
                    ..Default::default()
                },
            );
        func.blocks.replace_block_contents(
            0,
            func.blocks[0].instructions.clone(),
            SelectedTerminator::HostedExitProcess {
                instruction: exit_instruction,
                completion_edge: exit_edge,
            },
        );
        Arc::make_mut(&mut func.contracts).boundary_settlements =
            vec![claim_settlement(old_len), hosted_exit_settlement(old_len)];
        selected
    };
    let assert_exit_anchors =
        |function: &SelectedFunction, expected_claim: u32, expected_exit: u32, label: &str| {
            assert_eq!(
                function.boundary_settlements[0].instruction_index, expected_claim,
                "{label} claim index"
            );
            assert_eq!(
                function.boundary_settlements[1].instruction_index, expected_exit,
                "{label} exit index"
            );
            crate::boundary_settlements::capture_function(function).unwrap_or_else(|err| {
                panic!("captured settlements after {label} must validate: {err:?}")
            });
        };

    // 1. Runtime rematerialization at terminator keeps ClaimCompletion before pre-terminator materialization.
    {
        let mut body = fixture.body();
        let definition_id = body.materialize_u64(42, 0);
        body.materialize_u64(99, 1);
        let regs = vec![
            fixture.gpr_result(VirtualRegisterId(0), definition_id.0, 5, None),
            fixture.gpr_scratch(1),
        ];
        let selected = build_exit_program(body, regs, 0);
        let rewritten = fixture
            .rematerialize(&selected, VirtualRegisterId(0))
            .expect("terminator rematerialization must succeed");
        let func = &rewritten.selected_plan().functions[0];
        assert_eq!(func.blocks[0].instructions.len(), 3);
        assert_exit_anchors(func, 2, 3, "remat");
    }

    // 2. Single runtime spill and batch runtime spill at terminator preserve anchor ordering.
    let build_spill_case = || {
        let mut body = fixture.body();
        let def0 = body.materialize_u64(7, 0);
        let def1 = body.materialize_u64(11, 1);
        body.copy_i64(1, 2);
        let regs = vec![
            fixture.gpr_result(VirtualRegisterId(0), def0.0, 5, None),
            fixture.gpr_result(VirtualRegisterId(1), def1.0, 6, None),
            fixture.gpr_scratch(2),
        ];
        build_exit_program(body, regs, 0)
    };

    let single_spilled = fixture
        .spill(&build_spill_case(), VirtualRegisterId(0))
        .expect("single terminator spill must succeed");
    let single_fn = &single_spilled.selected_plan().functions[0];
    let single_len = single_fn.blocks[0].instructions.len() as u32;
    assert!(single_len > 3);
    assert_exit_anchors(single_fn, single_len - 1, single_len, "single spill");

    let batched = apply_bounded_spill_batch(
        &build_spill_case(),
        &[VirtualRegisterId(0), VirtualRegisterId(1)],
        &fixture.environment,
    );
    let batch_fn = &batched.functions[0];
    let batch_len = batch_fn.blocks[0].instructions.len() as u32;
    assert_exit_anchors(batch_fn, batch_len - 1, batch_len, "batch spill");
}

#[test]
fn runtime_spill_single_and_batch_dedup_duplicate_fixed_view_uses_on_same_instruction() {
    let fixture = SpillFixture::linux_x64();
    let rax_view = fixture.view_named("rax");
    let add_key = fixture
        .keys
        .for_semantic(selected_instructions::MachineSemanticKind::WrappingAddI64)
        .unwrap();

    let build_case = || {
        let mut body = fixture.body();
        let def0 = body.materialize_u64(5, 0);
        let def1 = body.materialize_u64(9, 1);
        body.copy_i64(1, 3);
        let use_id = body.push(Kind::WrappingAddI64, add_key, &[0, 0, 2]);
        let use_inst = body
            .instructions
            .iter_mut()
            .find(|inst| inst.id == use_id)
            .unwrap();
        use_inst.operands[0].fixed_view = Some(rax_view);
        use_inst.operands[1].fixed_view = Some(rax_view);
        use_inst.operands[2].tied_to = None;

        let registers = vec![
            fixture.gpr_result(VirtualRegisterId(0), def0.0, 1, None),
            fixture.gpr_result(VirtualRegisterId(1), def1.0, 2, None),
            fixture.gpr_scratch(2),
            fixture.gpr_scratch(3),
        ];
        (
            fixture.single_block(Vec::new(), registers, body, Vec::new()),
            use_id,
        )
    };

    let (single_selected, use_id) = build_case();
    let single_spilled = fixture
        .spill(&single_selected, VirtualRegisterId(0))
        .expect("single spill with duplicate fixed_view must succeed");
    let (batch_selected, _) = build_case();
    let batched = apply_bounded_spill_batch(
        &batch_selected,
        &[VirtualRegisterId(0), VirtualRegisterId(1)],
        &fixture.environment,
    );
    for (label, plan) in [
        ("single", single_spilled.selected_plan()),
        ("batch", &batched),
    ] {
        let rewritten = plan.functions[0].blocks[0]
            .instructions
            .iter()
            .find(|inst| inst.id == use_id)
            .unwrap();
        assert_eq!(
            rewritten.operands[0].virtual_register, rewritten.operands[1].virtual_register,
            "{label} spill must reuse one reload for duplicate fixed_view uses on one instruction"
        );
        assert_ne!(rewritten.operands[0].virtual_register, VirtualRegisterId(0));
    }
}

#[test]
fn apply_runtime_spills_batch_rejects_clobbered_shared_spill_slot_reload() {
    let fixture = SpillFixture::linux_x64();
    let shared_slot = spill_slot(VirtualRegisterId(99));

    let mut body = fixture.body();
    let def0 = body.materialize_u64(1, 0);
    let def1 = body.materialize_u64(2, 1);
    body.push(
        Kind::Store64 {
            slot: slot_of(shared_slot).into(),
            byte_offset: 0,
        },
        fixture.keys.store64.unwrap(),
        &[2, 3],
    );
    body.copy_i64(0, 4);
    body.copy_i64(1, 5);
    let registers = vec![
        fixture.gpr_result(VirtualRegisterId(0), def0.0, 1, None),
        fixture.gpr_result(VirtualRegisterId(1), def1.0, 2, None),
        fixture.gpr_scratch(2),
        fixture.gpr_scratch(3),
        fixture.gpr_scratch(4),
        fixture.gpr_scratch(5),
    ];
    let selected = fixture.single_block(
        vec![make_slot(shared_slot, 8, 8)],
        registers,
        body,
        Vec::new(),
    );
    let dominance_tree = dominance(&selected);
    let mut derived_first = derive_bounded_spill(
        &selected,
        VirtualRegisterId(0),
        &fixture.environment,
        &dominance_tree,
    );
    let derived_second = derive_bounded_spill(
        &selected,
        VirtualRegisterId(1),
        &fixture.environment,
        &dominance_tree,
    );
    derived_first.assignment.stores.fill(shared_slot);
    derived_first.assignment.fill_load_slots(shared_slot);
    let result = crate::allocation::rewrites::runtime_spill::rewrite::apply_runtime_spills_batch(
        selected.selected_plan().clone(),
        0,
        vec![
            (VirtualRegisterId(0), derived_first),
            (VirtualRegisterId(1), derived_second),
        ],
    );
    assert_eq!(
        result.err(),
        Some(RuntimeSpillError::ClobberedSpillReload),
        "batch runtime spill must verify shared-slot reloads against clobbering stores"
    );
}

#[test]
fn read_only_packed_load_refuses_non_write_place_writes_and_single_use_work_settlement() {
    let fixture = SpillFixture::linux_x64();
    let shared_place = place_id(1);

    // 1. Negative: a `WriteBacking` access on `shared_place` disqualifies ReadOnlyPackedLoad.
    let write_backing_program = build_readonly_packed_load256(
        &fixture,
        0,
        true,
        true,
        Some((4, 0)),
        Default::default(),
        vec![memory_access(
            SelectedInstructionId(1),
            SelectedMemoryAccessRole::WriteBacking,
            SelectedMemoryAccessOrigin::Operation(operation_id(1)),
            shared_place,
            0,
            32,
        )],
    );
    assert!(
        fixture
            .rematerialize(&write_backing_program, VirtualRegisterId(1))
            .is_err(),
        "ReadOnlyPackedLoad must refuse places written by non-WritePlace roles"
    );

    // 2. Negative: single-use ReadOnlyPackedLoad carrying work or direct/inlined obligations refuses.
    let single_use_work = build_readonly_packed_load256(
        &fixture,
        0,
        true,
        false,
        Some((3, 99)),
        operation_work_provenance(1),
        Vec::new(),
    );
    assert!(
        fixture
            .rematerialize(&single_use_work, VirtualRegisterId(1))
            .is_err(),
        "single-use non-constant rematerialization with provenance.work must be refused"
    );

    let with_provenance = |provenance| {
        let mut mutated = single_use_work.clone();
        Arc::make_mut(&mut mutated.plan).functions[0].blocks[0].instructions[0].provenance =
            provenance;
        mutated
    };
    let direct_obligation = selected_instructions::SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            obligations: vec![semantic_vocabulary::ObligationId::new(1).unwrap()],
            ..Default::default()
        },
    );
    assert_eq!(
        fixture
            .rematerialize(&with_provenance(direct_obligation), VirtualRegisterId(1))
            .err(),
        Some(RuntimeRematerializationError::UnsupportedValue),
        "non-constant rematerialization with direct obligations must be refused"
    );

    let mut inlined_obligation = selected_instructions::SelectedInstructionProvenance::default();
    inlined_obligation.push_inlined_obligation(
        machine_id(9),
        semantic_vocabulary::ObligationId::new(2).unwrap(),
    );
    assert_eq!(
        fixture
            .rematerialize(&with_provenance(inlined_obligation), VirtualRegisterId(1))
            .err(),
        Some(RuntimeRematerializationError::UnsupportedValue),
        "non-constant rematerialization with inlined obligations must be refused"
    );

    // Positive twin: clearing provenance obligations/work admits the same rematerialization.
    let clean = with_provenance(Default::default());
    assert!(
        fixture.rematerialize(&clean, VirtualRegisterId(1)).is_ok(),
        "clean non-constant rematerialization without work or obligations should succeed"
    );
}

#[test]
fn foreign_register_arguments_follow_fixed_splits_and_spill_reloads() {
    use crate::allocation::ValidatedRuntimeSplit;
    use selected_instructions::calls::normalized_foreign::ScalarArgumentTransport;
    use semantic_vocabulary::BoundaryMachineId;
    use target_vocabulary::{
        TargetUnitScalarArgumentSource, TargetUnitScalarCallArgument,
        TargetUnitScalarHomeRequirement,
    };

    let target = target::TargetProfile::WindowsX64;
    let fixture = SpillFixture::for_target(target.native_target());
    let shape = calling_conventions::ValueShape::integer(8, 8);
    let call_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        calling_conventions::CallingPolicy::native_for_target(target.native_target()),
        &calling_conventions::CallSignature {
            parameters: vec![shape; 2],
            result: None,
        },
    )
    .unwrap()
    .plan()
    .clone();
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::PeByName {
            library: b"fixture.dll".to_vec(),
            export: b"take_pair".to_vec(),
        },
        target,
    )
    .unwrap();
    let mut body = fixture.body();
    let mut registers = Vec::new();
    let mut arguments = Vec::new();
    let mut transports = Vec::new();
    for index in 0..2u32 {
        let source_value = value_id(u64::from(index) + 1);
        let def = body.materialize_u64(11, index * 2);
        let copy = body.copy_i64(index * 2, index * 2 + 1);
        for instruction in [def, copy] {
            registers.push(fixture.gpr_result(
                VirtualRegisterId(instruction.0),
                instruction.0,
                u64::from(index) + 1,
                None,
            ));
        }
        arguments.push(TargetUnitScalarCallArgument {
            parameter_index: index,
            source: TargetUnitScalarArgumentSource::Home(TargetUnitScalarHomeRequirement {
                defining_operation: OperationId::new(u64::from(index) + 1).unwrap(),
                source_value,
                scalar_type: unsigned(64),
                shape,
            }),
            placement: call_plan.call.parameters[index as usize].clone(),
        });
        transports.push(ScalarArgumentTransport::Register(copy));
    }
    let boundary = BoundaryMachineId::new(1).unwrap();
    let call = build_normalized_foreign_call(
        boundary,
        call_plan,
        locator,
        "Foreign::take_pair",
        arguments,
    );
    let constraint = fixture
        .keys
        .call_normalized_foreign
        .iter()
        .find_map(|key| {
            selected_instructions::calls::constraints::instantiate_foreign_call_constraint(
                &call,
                fixture.environment.constraint(*key)?,
                fixture.environment.physical(),
                |register| fixture.environment.fixed_register_view(register),
            )
        })
        .unwrap();
    let call_instruction = SelectedInstructionId(4);
    body.instructions
        .push(crate::allocation::rewrites::instruction(
            call_instruction,
            Kind::NormalizedForeignCall {
                boundary,
                ordinal: 0,
            },
            &constraint,
            &[VirtualRegisterId(1), VirtualRegisterId(3)],
        ));
    let mut selected = fixture.single_block(Vec::new(), registers, body, Vec::new());
    attach_normalized_foreign_call(&mut selected, call_instruction, transports, 3, call);
    let victim = VirtualRegisterId(1);
    let split = ValidatedRuntimeSplit::before_fixed_use(
        &selected,
        0,
        victim,
        &fixture.environment,
        budget(),
    )
    .unwrap();
    let spill = fixture.spill(&selected, victim).unwrap();
    let batch = apply_bounded_spill_batch(
        &selected,
        &[victim, VirtualRegisterId(3)],
        &fixture.environment,
    );
    let mut stale = Vec::new();
    for (kind, plan) in [
        ("split", split.selected_plan()),
        ("spill", spill.selected_plan()),
        ("batch", &batch),
    ] {
        let function = &plan.functions[0];
        let record = &function.normalized_foreign_calls[0];
        let consumer = function.blocks[0]
            .instructions
            .iter()
            .find(|op| op.id == call_instruction)
            .unwrap();
        assert_ne!(consumer.operands[0].virtual_register, victim, "{kind}");
        for (index, operand) in consumer.operands.iter().enumerate() {
            let VirtualRegisterOrigin::InstructionResult {
                instruction: producer,
                source_value,
            } = function
                .virtual_register(operand.virtual_register)
                .unwrap()
                .origin
            else {
                panic!("missing {kind} argument producer");
            };
            assert_eq!(
                source_value,
                record.call.scalar_arguments[index].source_value()
            );
            let recorded = record.transport.scalar_arguments[index];
            if recorded != ScalarArgumentTransport::Register(producer) {
                stale.push((kind, index, recorded, producer));
            }
        }
    }
    assert!(
        stale.is_empty(),
        "stale foreign argument producers: {stale:?}"
    );

    // A fresh copy must not certify an already mismatched input.
    let record = &mut Arc::make_mut(&mut selected.plan).functions[0].normalized_foreign_calls[0];
    record.transport.scalar_arguments[0] = record.transport.scalar_arguments[1];
    assert!(matches!(
        ValidatedRuntimeSplit::before_fixed_use(
            &selected,
            0,
            victim,
            &fixture.environment,
            budget()
        ),
        Err(crate::allocation::RuntimeSplitError::SourceMismatch)
    ));
}

#[test]
fn runtime_split_before_fixed_use_rebinds_duplicate_same_view_and_refuses_usedef_conflict() {
    use crate::allocation::{RuntimeSplitError, ValidatedRuntimeSplit};

    let fixture = SpillFixture::linux_x64();
    let rax_view = fixture.view_named("rax");
    let add_key = fixture
        .keys
        .for_semantic(selected_instructions::MachineSemanticKind::WrappingAddI64)
        .unwrap();

    let build_fixed_use = |second_is_use_def: bool| {
        let mut body = fixture.body();
        let def0 = body.materialize_u64(5, 0);
        let use_id = body.push(Kind::WrappingAddI64, add_key, &[0, 0, 1]);
        let use_inst = body
            .instructions
            .iter_mut()
            .find(|inst| inst.id == use_id)
            .unwrap();
        use_inst.operands[0].fixed_view = Some(rax_view);
        use_inst.operands[1].fixed_view = Some(rax_view);
        if second_is_use_def {
            use_inst.operands[1].access = RegisterOperandAccess::UseDef;
        }
        use_inst.operands[2].tied_to = None;
        let registers = vec![
            fixture.gpr_result(VirtualRegisterId(0), def0.0, 1, None),
            fixture.gpr_scratch(1),
        ];
        (
            fixture.single_block(Vec::new(), registers, body, Vec::new()),
            use_id,
        )
    };

    // 1. Positive: two untied uses of `v0` pinned to `rax` rebind to the single fresh split register.
    let (positive_program, use_id) = build_fixed_use(false);
    let split = ValidatedRuntimeSplit::before_fixed_use(
        &positive_program,
        0,
        VirtualRegisterId(0),
        &fixture.environment,
        budget(),
    )
    .expect("splitting duplicate untied same-fixed-view uses must succeed");
    let rewritten = split.selected_plan().functions[0].blocks[0]
        .instructions
        .iter()
        .find(|inst| inst.id == use_id)
        .unwrap();
    assert_eq!(
        rewritten.operands[0].virtual_register, rewritten.operands[1].virtual_register,
        "both uses sharing fixed_view must be rebound to the same split register"
    );
    assert_ne!(rewritten.operands[0].virtual_register, VirtualRegisterId(0));

    // 2. Negative: a `Use` and `UseDef` of `v0` sharing `rax` on one instruction must be refused.
    let (negative_program, _) = build_fixed_use(true);
    assert_eq!(
        ValidatedRuntimeSplit::before_fixed_use(
            &negative_program,
            0,
            VirtualRegisterId(0),
            &fixture.environment,
            budget(),
        )
        .err(),
        Some(RuntimeSplitError::UnsupportedUse),
        "before_fixed_use must refuse splitting when a non-rebindable operand shares the same fixed_view"
    );
}

#[test]
fn x86_loop_state_survives_heavy_exit_use() {
    check_loop_state(false);
}

#[test]
fn x86_loop_state_prefers_local_updates_to_sparse_inputs() {
    check_loop_state(true);
}

fn check_loop_state(local: bool) {
    let env = environment();
    let keys = env.selected_keys();
    let class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    // The live output pointer occupies one of the 15 allocatable views.
    assert_eq!(homes_in(&env, class) - 1, 14);
    let mut body = Body::new(&env);
    let mut registers = vec![VirtualRegister {
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index: 0,
            source_value: value_id(1),
        },
        ..scratch(0, class, unsigned(64))
    }];
    // Five values live through the loop, eleven inputs and one counter.
    for register in 1..=17 {
        let instruction = body.load64(register * 8, 0, register);
        // In the local variant only the five sparse inputs and counter seed
        // are defined in the entry block. The other loads start the loop.
        let (block, node) = if local && (6..=16).contains(&register) {
            (2, register - 6)
        } else if local && register == 17 {
            (1, 5)
        } else {
            (1, register - 1)
        };
        registers.push(VirtualRegister {
            origin: result_origin(instruction, ValueId::new(u64::from(register) + 1).unwrap()),
            definition_site: node_site(block_id(block), node),
            ..scratch(register, class, unsigned(64))
        });
    }
    body.push(Kind::Jump, keys.jump, &[]);
    // Emit every store before the counter update, compare and branch.
    let sparse_inputs = if local { 5 } else { 0 };
    for input in (6..=16).chain(1..=sparse_inputs) {
        body.store_word(input * 8, 0, input);
    }
    let update = body.push(
        Kind::WrappingAddI64Immediate { offset: 1 },
        keys.add_i64_immediate,
        &[18, 19],
    );
    registers.push(VirtualRegister {
        origin: parameter_origin(value_id(19), SelectedBlockId(1), 0),
        definition_site: param_site(block_id(2), 0),
        ..scratch(18, class, unsigned(64))
    });
    registers.push(VirtualRegister {
        origin: result_origin(update, value_id(20)),
        definition_site: node_site(block_id(2), if local { 27 } else { 11 }),
        ..scratch(19, class, unsigned(64))
    });
    body.compare_zero(19);
    body.push(Kind::ConditionalBranchZero, keys.conditional_branch, &[]);
    let exit_start = body.instructions.len();
    for register in 1..=5 {
        for _ in 0..40 {
            body.compare_zero(register);
        }
    }
    let successor = |block: u32, edge, argument: Option<u32>| {
        semantic_successor(
            Some(edge_id(edge)),
            SelectedBlockId(block),
            BlockId::new(u64::from(block) + 1).unwrap(),
            argument
                .into_iter()
                .map(|register| {
                    register_binding(
                        ValueId::new(u64::from(register) + 1).unwrap(),
                        value_id(19),
                        unsigned(64),
                        VirtualRegisterId(register),
                        VirtualRegisterId(18),
                    )
                })
                .collect(),
        )
    };
    let mut selected = program(&env, vec![], registers, body, vec![]);
    let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
    let entry = &mut function.blocks[0];
    let exit = entry.instructions.split_off(exit_start);
    let mut inner = entry.instructions.split_off(18);
    if local {
        inner.splice(0..0, entry.instructions.drain(5..16));
    }
    let ret = std::mem::replace(
        &mut entry.terminator,
        jump_terminator(entry.instructions.pop().unwrap(), successor(1, 2, Some(17))),
    );
    assert!(matches!(
        inner.last().unwrap().kind,
        Kind::ConditionalBranchZero
    ));
    assert!(matches!(inner[inner.len() - 2].kind, Kind::CompareI64Zero));
    let branch = branch_zero_terminator(
        inner.pop().unwrap(),
        successor(2, 4, None),
        successor(1, 3, Some(19)),
    );
    for (block, instructions, terminator) in [(1, inner, branch), (2, exit, ret)] {
        function.blocks.push(make_block(
            SelectedBlockId(block),
            SelectedBlockOrigin::Source(BlockId::new(u64::from(block) + 1).unwrap()),
            instructions,
            terminator,
        ));
    }
    for register in &function.virtual_registers {
        if let (
            VirtualRegisterOrigin::InstructionResult { instruction, .. },
            Some(ValueDefinitionSite::Node { block, .. }),
        ) = (register.origin, register.definition_site)
        {
            let owner = function.blocks.instruction_block(instruction).unwrap();
            assert_eq!(function.blocks[owner].source_block(), block);
        }
    }
    let (_, recovered) = recover_full_pressure(&env, &selected);
    let traffic: Vec<_> = recovered
        .function
        .blocks
        .iter()
        .map(|block| {
            block
                .instructions
                .iter()
                .filter(|row| matches!(row.kind, Kind::Load64Frame { .. } | Kind::Store64 { .. }))
                .count()
        })
        .collect();
    eprintln!("{traffic:?}");
    for block in &recovered.function.blocks {
        for row in &block.instructions {
            if let Some((FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }), ..)) =
                row.kind.direct_frame_access()
            {
                assert!(register.0 <= 5, "hot spill {register:?} {traffic:?}");
            }
        }
    }
    assert_eq!(traffic[1], if local { 3 } else { 0 }, "{traffic:?}");
    assert!(traffic[0] >= 3 && traffic[2] >= 3, "{traffic:?}");
}

#[test]
fn non_constant_rematerialization_refuses_foreign_scalar_home_producer_and_admits_non_foreign() {
    use selected_instructions::calls::normalized_foreign::ScalarArgumentTransport;
    use semantic_vocabulary::BoundaryMachineId;
    use target_vocabulary::{
        TargetUnitScalarArgumentSource, TargetUnitScalarCallArgument,
        TargetUnitScalarHomeRequirement,
    };

    let target = target::TargetProfile::LinuxArm64;
    let fixture = SpillFixture::for_target(target.native_target());
    let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let f64_class = fixture
        .environment
        .constraint(fixture.keys.float64_to_bits.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let gpr_class = fixture
        .environment
        .constraint(fixture.keys.float64_to_bits.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let home_operation = operation_id(125);
    let home_value = value_id(141);
    let shape = calling_conventions::ValueShape::float(8);
    let call_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        calling_conventions::CallingPolicy::native_for_target(target.native_target()),
        &calling_conventions::CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap()
    .plan()
    .clone();
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::ElfVersioned {
            object: b"libc.so.6".to_vec(),
            symbol: b"take_f64".to_vec(),
            version: b"GLIBC_2.17".to_vec(),
        },
        target,
    )
    .unwrap();

    // v0 (float64) -> Float64ToBits -> v1 (gpr64, InstructionResult { instruction: 1, source_value: 141 })
    // with provenance.operations = [OperationId(125)], read by an unrelated instruction (v2 = CopyI64(v1)).
    let mut body = fixture.body();
    let mat_f64 = body.push(
        Kind::MaterializeScalarFloatImmediate {
            format: IeeeFloatFormat::Binary64,
            bits: 1.5_f64.to_bits(),
        },
        fixture.keys.materialize_scalar_float_immediate.unwrap(),
        &[0],
    );
    let to_bits = body.push(
        Kind::Float64ToBits,
        fixture.keys.float64_to_bits.unwrap(),
        &[0, 1],
    );
    // Intervene an instruction so `consumer` is not immediately adjacent to `to_bits`
    // (runtime rematerialization rejects adjacent-use no-ops via `body_use`).
    body.compare_zero(1);
    let consumer = body.copy_i64(1, 2);
    // Keep v0 live past `consumer` so `read_at_or_after` admits CheapSingleAlu rematerialization.
    let keep_v0 = body.push(
        Kind::Float64ToBits,
        fixture.keys.float64_to_bits.unwrap(),
        &[0, 3],
    );
    body.instructions[to_bits.0 as usize].provenance =
        selected_instructions::SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![home_operation],
                values: vec![home_value],
                ..Default::default()
            },
        );

    let registers = vec![
        scratch_at(0, f64_class, f64_ty, mat_f64, 0),
        plain_virtual_register(
            VirtualRegisterId(1),
            f64_ty,
            gpr_class,
            result_origin(to_bits, home_value),
        ),
        word_result(
            VirtualRegisterId(2),
            gpr_class,
            consumer.0,
            value_id(142),
            None,
        ),
        word_result(
            VirtualRegisterId(3),
            gpr_class,
            keep_v0.0,
            value_id(143),
            None,
        ),
    ];
    let baseline = fixture.single_block(Vec::new(), registers, body, Vec::new());

    // Positive twin: without a NormalizedForeignCall scalar home referencing
    // `(home_operation, home_value)`, Float64ToBits admits non-constant rematerialization.
    fixture.rematerialize(&baseline, VirtualRegisterId(1)).expect(
        "Float64ToBits without a NormalizedForeignCall scalar home must admit rematerialization",
    );

    // Negative twin: attaching a NormalizedForeignCall whose scalar argument
    // references `(home_operation, home_value)` must refuse rematerialization so
    // `scalar_observation_producer` keeps a unique defining instruction.
    let mut with_foreign = baseline.clone();
    let boundary = BoundaryMachineId::new(1).unwrap();
    let placement = call_plan.call.parameters[0].clone();
    let call = build_normalized_foreign_call(
        boundary,
        call_plan,
        locator,
        "Foreign::take_f64",
        vec![TargetUnitScalarCallArgument {
            parameter_index: 0,
            source: TargetUnitScalarArgumentSource::Home(TargetUnitScalarHomeRequirement {
                defining_operation: home_operation,
                source_value: home_value,
                scalar_type: f64_ty,
                shape,
            }),
            placement,
        }],
    );
    attach_normalized_foreign_call(
        &mut with_foreign,
        SelectedInstructionId(99),
        vec![ScalarArgumentTransport::Register(to_bits)],
        191,
        call,
    );
    assert_eq!(
        fixture
            .rematerialize(&with_foreign, VirtualRegisterId(1))
            .err(),
        Some(RuntimeRematerializationError::UnsupportedValue),
        "non-constant rematerialization must refuse duplicating a NormalizedForeignCall scalar-home producer"
    );
}

mod cheap_rematerialization;
