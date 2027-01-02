// We construct selected machine functions (`SelectedFunction`) from legalized
// scalar functions and own the per-function `Builder` state.
//
// `select_function` runs in four phases:
// 1. Pre-selection analysis: derives block order, place/byte-slice aliasing,
//    scoped value ranges, required values, scalar-float register plans,
//    conversion-alias plans, branch suffix plans, and foldable immediates.
// 2. Entry and block-parameter setup: binds incoming ABI parameters (including
//    x86-64 hardware entries, scalar stack args, and wide integers) and
//    pre-allocates `BlockParameter` virtual registers or wide stack slots.
// 3. Linear lowering: walks blocks in derived order, dispatching each
//    `LegalizedScalarInstruction` across `memory`, `wide_integer`,
//    `structural`, `arithmetic`, and `calls`, then builds terminators and
//    edge cleanup sequences via `control_flow`.
// 4. Post-selection passes and fact transport: runs shared-parameter
//    dissolution, edge-transfer materialization, jump contraction, tail-call
//    promotion, descriptor-load cleanup, instruction fusion, optional SLP/loop
//    vectorization, and finally projects converged `ScopedValueRanges` into
//    `SelectedValueRanges` via `fact_transport`.

// Structural place-backed operations (records, sums, arrays, byte/element
// views, access lifecycles) live under `selection::structural/` and are called
// through `Builder` and `structural::Transport`. Register allocation, stack
// frame layout, and target machine encoding happen in later pipeline stages.

pub(crate) use crate::instruction_selection::selection::constraints::row;
pub(crate) use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
pub(crate) use crate::instruction_selection::selection::model::SelectedInstructionError;
pub(crate) use crate::instruction_selection::selection::scalar_call_abi::{
    incoming_float_transfer, integer_carrier_normalization, scalar_stack_placement,
};
use crate::instruction_selection::selection::value_transport;
pub(crate) use calling_conventions::ValueLocation;
pub(crate) use legalized_operations::{
    LegalizedScalarInstructionKind, SaturatingCarrier, TrappingForm, TrappingOperation,
};
pub(crate) use operation_evidence::provenance::ValueDefinitionSite;
pub(crate) use register_model::{
    PreparedRegisterConstraintCatalog, RegisterClassId, RegisterConstraintKey,
    RegisterOperandAccess,
};
pub(crate) use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, MachineSemanticKind, SelectedBlock, SelectedBlockId,
    SelectedConstraintKeys, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin,
};
pub(crate) use semantic_vocabulary::{IntegerSign, IntegerValue, ScalarType, ValueId};

pub(crate) fn value_provenance(value: ValueId) -> SelectedInstructionProvenance {
    SelectedInstructionProvenance::from_value(value)
}

// Emits a multi-instruction sequence that defines one source value. Every
// scratch register belongs to that value, and only the first instruction
// carries the operation's work settlements (`provenance()` clears work on
// first take so multi-instruction sequences never over-charge work units).
pub(crate) struct ValueSequence<'state, 'catalog> {
    pub(crate) state: &'state mut Builder<'catalog>,
    pub(crate) value: ValueId,
    pub(crate) comparison_type: semantic_vocabulary::ClosedScalarType,
    pub(crate) site: ValueDefinitionSite,
    pub(crate) provenance: SelectedInstructionProvenance,
}

impl ValueSequence<'_, '_> {
    pub(crate) fn provenance(&mut self) -> SelectedInstructionProvenance {
        let provenance = self.provenance.clone();
        self.provenance.clear_work();
        provenance
    }

    fn word_register(&mut self) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.state.register(
            self.value,
            self.site,
            semantic_vocabulary::ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                    .map_err(|_| SelectedInstructionError::custody())?,
            ),
        )
    }

    pub(in crate::instruction_selection::selection::scalar_graph) fn word_unary(
        &mut self,
        kind: SelectedInstructionKind,
        input: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let output = self.word_register()?;
        let provenance = self.provenance();
        let key = if matches!(
            kind,
            SelectedInstructionKind::ExtendIntegerWord(_)
                | SelectedInstructionKind::LzcntU64
                | SelectedInstructionKind::LzcntU32
                | SelectedInstructionKind::LeadingZerosNonZeroU64
                | SelectedInstructionKind::LeadingZerosNonZeroU32
                | SelectedInstructionKind::TrailingZerosNonZeroU64
                | SelectedInstructionKind::TrailingZerosNonZeroU32
                | SelectedInstructionKind::Bmi1TrailingZerosU64
                | SelectedInstructionKind::Bmi1TrailingZerosU32
                | SelectedInstructionKind::Sse42CountOnesU64
                | SelectedInstructionKind::Sse42CountOnesU32
                | SelectedInstructionKind::TrailingZerosU64
                | SelectedInstructionKind::TrailingZerosU32
                | SelectedInstructionKind::LeadingZerosU64
                | SelectedInstructionKind::LeadingZerosU32
                | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                | SelectedInstructionKind::ShiftRightU64Immediate { .. }
                | SelectedInstructionKind::ShiftRightI64Immediate { .. }
                | SelectedInstructionKind::RotateRightI64Immediate { .. }
                | SelectedInstructionKind::RotateRightI32Immediate { .. }
                | SelectedInstructionKind::BitwiseAndI64Mask { .. }
                | SelectedInstructionKind::ExtractBitsU64 { .. }
                | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
                | SelectedInstructionKind::BitwiseXorI64Immediate { .. }
        ) {
            self.state.constraints.extend_integer_word
        } else {
            self.state.constraints.copy_i64
        };
        self.state
            .emit_integer(kind, key, &[input, output], provenance)?;
        Ok(output)
    }

    pub(in crate::instruction_selection::selection::scalar_graph) fn word_binary(
        &mut self,
        kind: SelectedInstructionKind,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let output = self.word_register()?;
        let provenance = self.provenance();
        let key = self.state.word_binary_constraint(kind)?;
        self.state
            .emit_integer(kind, key, &[left, right, output], provenance)?;
        Ok(output)
    }

    pub(in crate::instruction_selection::selection::scalar_graph) fn constant(
        &mut self,
        bits: u64,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let output = self.word_register()?;
        let provenance = self.provenance();
        self.state.emit_materialize_i64(
            IntegerValue::Unsigned(u128::from(bits)),
            output,
            provenance,
        )?;
        Ok(output)
    }

    /// Compare two 64-bit registers and materialize the boolean `materialize`
    /// selects from the flags.
    pub(crate) fn compare(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
        materialize: SelectedInstructionKind,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let provenance = self.provenance();
        self.state.emit(
            SelectedInstructionKind::CompareI64,
            self.state.constraints.compare_i64,
            &[left, right],
            provenance,
        )?;
        let output = self
            .state
            .register(self.value, self.site, self.comparison_type)?;
        let provenance = self.provenance();
        self.state.emit(
            materialize,
            self.state.constraints.materialize_boolean,
            &[output],
            provenance,
        )?;
        Ok(output)
    }
}

pub(crate) mod aggregates;
pub(crate) mod arithmetic;
pub(crate) mod calls;
pub(crate) mod control_flow;
pub(crate) mod fact_transport;
pub(crate) mod memory;
#[path = "wide_integer/wide_integer.rs"]
pub(crate) mod wide_integer;

pub(crate) use crate::instruction_selection::selection::structural;
pub(crate) use aggregates::{aggregate_argument, aggregate_memory, aggregate_return, scalar_stack};
pub(crate) use arithmetic::{
    boolean_value, float_result_policy, ieee_comparison, ieee_float_arithmetic, integer_arithmetic,
    integer_conversion,
};
pub(crate) use calls::{
    call_arguments, cleanup_call, normalized_foreign, scalar_call, tail_call, unit_call,
};
pub(crate) use control_flow::{
    control, no_normal, operation_control, process_exit, structural_case,
};
pub(crate) use memory::{accessor_scalar_access, atomic_access, byte_output, register_access};

pub(crate) fn block_containing_operation(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: semantic_vocabulary::OperationId,
) -> Result<semantic_vocabulary::BlockId, SelectedInstructionError> {
    source
        .blocks
        .iter()
        .find(|block| {
            block
                .instructions
                .iter()
                .any(|row| row.operation == operation)
        })
        .map(|block| block.id)
        .ok_or_else(SelectedInstructionError::custody)
}

mod wide_features;
pub(crate) use wide_features::{WideFeatures, wide_x86_feature};

#[derive(Clone, Copy, Default)]
pub(crate) struct ContractDeferral {
    pub(crate) provenance: bool,
    pub(crate) structural: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct TargetSelectionFacts {
    pub(crate) materialize_class: RegisterClassId,
    pub(crate) immediate_capabilities: integer_arithmetic::ImmediateCapabilities,
    pub(crate) float_reg_keys: Option<ieee_float_arithmetic::NativeFloatRegKeys>,
}

#[derive(Clone, Copy)]
pub(crate) struct SelectionContext<'a> {
    pub(crate) constraints: &'a SelectedConstraintKeys,
    pub(crate) environment: &'a register_environment::ValidatedTargetRegisterEnvironment,
    pub(crate) call_key_index:
        &'a crate::instruction_selection::selection::call_abi::key_index::CallKeyIndex,
    pub(crate) backings:
        &'a crate::instruction_selection::selection::foreign_scalar_backings::ForeignScalarBackings<
            'a,
        >,
    pub(crate) input: &'a crate::input::BoundExecutionPlan<'a>,
    pub(crate) wide_features: Option<WideFeatures<'a>>,
    pub(crate) normalize_entry_integers: bool,
    pub(crate) defer_contracts: ContractDeferral,
    pub(crate) target_facts: TargetSelectionFacts,
}

struct BodyFacts {
    total_inst_and_term: usize,
    float: bool,
    float_param: bool,
    call: bool,
    invoke_or_cleanup_terminator: bool,
    conditional_terminator: bool,
    power_of_two: bool,
    constants: bool,
    conversion_candidate: bool,
    packed_op: bool,
    establish_scalar_array: bool,
    byte_sequence_read: bool,
    scalar_field_read: bool,
    structural_place: bool,
}

/// Metadata and evidence stay in the slab. Only inline scalar operands need
/// temporary storage. Calls have their own typed columns.
pub(crate) struct EmissionRow<'a> {
    pub(crate) operation: semantic_vocabulary::OperationId,
    pub(crate) result: Option<legalized_operations::LegalizedValueDefinition>,
    pub(crate) effect: operation_evidence::provenance::EffectLink,
    pub(crate) work: &'a [operation_evidence::provenance::WorkSettlement],
    pub(crate) ownership: &'a [operation_evidence::provenance::OwnershipEvent],
    kind: EmissionKind<'a>,
}

enum EmissionKind<'a> {
    Instruction(&'a LegalizedScalarInstructionKind),
    Native(legalized_operations::control_flow::slab::NativeOpKind<'a>),
    Call(&'a std::sync::Arc<legalized_operations::LegalizedScalarCall>),
    Foreign(&'a legalized_operations::LegalizedNormalizedForeignCall),
}

impl<'a> EmissionRow<'a> {
    fn new(
        row: legalized_operations::native_geometry::NativeRow<'a>,
        kind: EmissionKind<'a>,
    ) -> Self {
        Self {
            operation: row.operation,
            result: row.result,
            effect: row.effect,
            work: row.work,
            ownership: row.ownership,
            kind,
        }
    }

    #[cfg(test)]
    pub(crate) fn fixture(row: &'a legalized_operations::LegalizedScalarInstruction) -> Self {
        Self {
            operation: row.operation,
            result: row.result,
            effect: row.effect,
            work: &row.work,
            ownership: &row.ownership,
            kind: EmissionKind::Instruction(&row.kind),
        }
    }

    #[cfg(test)]
    pub(crate) fn with_kind<'row>(
        &'row self,
        kind: &'row LegalizedScalarInstructionKind,
    ) -> EmissionRow<'row> {
        EmissionRow {
            kind: EmissionKind::Instruction(kind),
            ..*self
        }
    }

    pub(crate) fn payload(&self) -> &'a LegalizedScalarInstructionKind {
        let EmissionKind::Instruction(kind) = self.kind else {
            unreachable!("call or inline scalar dispatched through its typed column")
        };
        kind
    }

    #[inline]
    pub(crate) fn op_kind(&self) -> legalized_operations::control_flow::slab::NativeOpKind<'a> {
        use legalized_operations::control_flow::slab::NativeOpKind;
        match self.kind {
            EmissionKind::Native(kind) => kind,
            EmissionKind::Instruction(kind) => NativeOpKind::from_kind(kind),
            EmissionKind::Call(call) => NativeOpKind::Call(call.as_ref()),
            EmissionKind::Foreign(call) => NativeOpKind::NormalizedForeignCall(call),
        }
    }

    pub(crate) fn call_ref(&self) -> Option<&'a legalized_operations::LegalizedScalarCall> {
        self.call_contract().map(AsRef::as_ref)
    }

    fn call_contract(
        &self,
    ) -> Option<&'a std::sync::Arc<legalized_operations::LegalizedScalarCall>> {
        let EmissionKind::Call(call) = self.kind else {
            return None;
        };
        Some(call)
    }

    pub(crate) fn foreign_call(
        &self,
    ) -> Option<&'a legalized_operations::LegalizedNormalizedForeignCall> {
        let EmissionKind::Foreign(call) = self.kind else {
            return None;
        };
        Some(call)
    }
}

pub(crate) fn invalid_slab(function: usize) -> SelectedInstructionError {
    SelectedInstructionError::unsupported_shape(function)
}

pub(crate) fn build_from_slab(
    function: usize,
    slab: &legalized_operations::LegalizedSlab,
    geometry: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
    context: SelectionContext<'_>,
    cleanup_scratch: &mut crate::instruction_selection::selection::view_descriptor_loads::CleanupScratch,
    instructions: &mut Vec<SelectedInstruction>,
) -> Result<fact_transport::SelectedFunctionBundle, SelectedInstructionError> {
    // The session validates every slab before sorting or exposing wave sources.
    let facts = BodyFacts {
        total_inst_and_term: slab.op_count() + slab.block_ranges.len(),
        call: !slab.cold_calls.is_empty()
            || !slab.cold_foreign_calls.is_empty()
            || slab.has_interrupt_install,
        invoke_or_cleanup_terminator: slab.has_invoke_or_cleanup_terminator,
        conditional_terminator: slab.has_conditional_terminator,
        float: context.target_facts.float_reg_keys.is_some() && slab.has_float_result,
        float_param: slab.has_float_param,
        power_of_two: context.input.remainder_mask && slab.has_unsigned_power_of_two,
        constants: slab.has_constants,
        conversion_candidate: slab.has_conversion_candidate,
        packed_op: slab.has_packed_op,
        establish_scalar_array: slab.has_establish_scalar_array,
        byte_sequence_read: slab.has_byte_sequence_read,
        scalar_field_read: slab.has_scalar_field_read,
        structural_place: slab.has_structural_place,
    };
    build_with_facts(
        function,
        legalized_operations::native_geometry::NativeBody::from_slab(slab),
        geometry,
        context,
        cleanup_scratch,
        instructions,
        facts,
    )
}

fn build_with_facts(
    function: usize,
    source: legalized_operations::native_geometry::NativeBody<'_>,
    geometry: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
    context: SelectionContext<'_>,
    cleanup_scratch: &mut crate::instruction_selection::selection::view_descriptor_loads::CleanupScratch,
    instructions: &mut Vec<SelectedInstruction>,
    facts: BodyFacts,
) -> Result<fact_transport::SelectedFunctionBundle, SelectedInstructionError> {
    let source =
        crate::instruction_selection::native_geometry::NativeFunction::with_body(source, geometry);
    let mut current_operation = None;
    let result = select_function(
        function,
        &source,
        context,
        &mut current_operation,
        cleanup_scratch,
        instructions,
        facts,
    )
    .map_err(|error| error.attributed(source.machine, current_operation));
    // Published blocks own their instruction rows. Rewind the instruction and
    // block buffers and definition tables once selection facts are projected.
    instructions.clear();
    let bytes = cleanup_scratch.blocks.reset()
        + cleanup_scratch.values.reset()
        + instructions.capacity() * size_of::<SelectedInstruction>();
    if bytes > crate::graph_scratch::SCRATCH_BYTES {
        *instructions = Vec::new();
        cleanup_scratch.values = DefinitionScratch::default();
        cleanup_scratch.blocks = Default::default();
    }
    result
}

fn select_function(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    context: SelectionContext<'_>,
    current_operation: &mut Option<semantic_vocabulary::OperationId>,
    cleanup_scratch: &mut crate::instruction_selection::selection::view_descriptor_loads::CleanupScratch,
    instructions: &mut Vec<SelectedInstruction>,
    facts: BodyFacts,
) -> Result<fact_transport::SelectedFunctionBundle, SelectedInstructionError> {
    let SelectionContext {
        constraints,
        environment,
        call_key_index,
        backings,
        input,
        wide_features,
        normalize_entry_integers,
        defer_contracts,
        target_facts,
    } = context;
    let _verified_places =
        crate::instruction_selection::selection::place_declaration::verify_function_places(source);
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let (order, selected_positions) = crate::instruction_selection::selection::block_order::derive(
        source,
        &mut cleanup_scratch.blocks,
    )?;
    let catalog = environment.constraints();
    let class = target_facts.materialize_class;
    let mut assembly_values = std::mem::take(&mut cleanup_scratch.values.assembly_values);
    if let Some(abi) = input.plan().function_abi(source.machine) {
        assembly_values.extend(
            abi.assembly_register_versions
                .iter()
                .map(|version| version.value),
        );
    }
    let publication = input.plan().publication.function(source.machine);
    let place_facts = input.plan().place_facts_for(source.machine);
    let has_non_escaping_vector_places = place_facts
        .iter()
        .any(|fact| !fact.escapes_address && fact.reg_class.is_vector());
    let place_aliasing = structural::aggregates::place_aliasing::PlaceAliasingFacts::analyze_in(
        source,
        has_non_escaping_vector_places,
        &mut cleanup_scratch.values.mutations,
        &mut cleanup_scratch.values.homes,
    );
    let mut byte_slice_aliases =
        if facts.structural_place && facts.establish_scalar_array && facts.byte_sequence_read {
            structural::aggregates::scalar_array::ByteSliceArrayAliasPlan::analyze(
                source,
                &place_aliasing,
                publication,
            )
        } else {
            structural::aggregates::scalar_array::ByteSliceArrayAliasPlan::default()
        };
    let vector_ssa = structural::vector_ssa::VectorSsaPlan::analyze(
        source,
        structural::vector_ssa::VectorSsaAnalysisInputs {
            place_facts,
            selected_positions,
            wide_features,
            deployment_features: input.x86_deployment_features,
            target_env: environment.target(),
            constraints,
            allow_vector128_copy: input.allow_vector128_copy,
            place_aliasing: &place_aliasing,
            publication,
            byte_slice_aliases: &byte_slice_aliases,
        },
    );
    if facts.structural_place && facts.establish_scalar_array && facts.scalar_field_read {
        byte_slice_aliases.analyze_packed_chunk_copies(
            structural::aggregates::scalar_array::PackedChunkCopyContext {
                source,
                place_aliasing: &place_aliasing,
                publication,
                vector_ssa: &vector_ssa,
                wide_features,
                deployment_features: input.x86_deployment_features,
                target_env: environment.target(),
                constraints,
                allow_vector128_copy: input.allow_vector128_copy,
            },
        );
    }
    let proved_ranges = &input.plan().proved_value_ranges;
    let scoped_ranges = arithmetic::scoped_ranges::ScopedValueRanges::analyze_with_scratch(
        source,
        proved_ranges.machine(source.machine),
        Some(proved_ranges),
        &mut cleanup_scratch.scoped_ranges,
    );
    let required_values = value_transport::analyze_demand(
        source,
        &assembly_values,
        value_transport::DemandInputs {
            publication,
            byte_slice_aliases: Some(&byte_slice_aliases),
            ranges: Some(&scoped_ranges),
            allow_scalar_cleanup: input.target_scalar_cleanup,
        },
        &mut cleanup_scratch.values.demand,
        &mut cleanup_scratch.values.incoming,
    );
    let total_inst_and_term = facts.total_inst_and_term;
    let has_any_scalar_float =
        facts.float || (target_facts.float_reg_keys.is_some() && facts.float_param);
    let has_call_or_invoke = facts.call || facts.invoke_or_cleanup_terminator;
    let has_u64_pow2_const = facts.power_of_two;
    let has_conditional_terminator = facts.conditional_terminator;
    let call_tables = if has_call_or_invoke {
        crate::instruction_selection::selection::call_abi::function_tables::FunctionCallTables::build(
            source,
            &mut cleanup_scratch.values.call_types,
            &mut cleanup_scratch.values.call_cuts,
        )
    } else {
        crate::instruction_selection::selection::call_abi::function_tables::FunctionCallTables::empty()
    };
    let inlined_origins = input.plan().inlined_origins_for(source.machine);
    instructions.reserve(total_inst_and_term);
    cleanup_scratch.values.pending_blocks.reserve(order.len());
    let mut builder = Builder {
        payloads: Default::default(),
        secret_values: source.secret_values(),
        source_machine: source.machine,
        inlined_origins,
        environment,
        call_key_index,
        call_tables: &call_tables,
        backings,
        publication,
        installations: input.installations(),
        scaled_loads: input.scaled_loads,
        allow_vector128_copy: input.allow_vector128_copy,
        x86_deployment_features: input.x86_deployment_features,
        wide_features: input.x86_deployment_features.with_implied(),
        vnni_encoding: input.vnni_encoding,
        crypto_rounds: input.crypto_rounds,
        x86_aes_ni: input.x86_aes_ni,
        x86_sha_ni: input.x86_sha_ni,
        x86_wide_compare_exchange: input.x86_wide_compare_exchange,
        remainder_masks: if input.remainder_mask && has_u64_pow2_const {
            let mut masks: Vec<_> = source
                .instructions()
                .filter_map(|row| {
                    let Some(IntegerValue::Unsigned(divisor)) = row.constant() else {
                        return None;
                    };
                    let divisor = u64::try_from(divisor).ok()?;
                    let result = row.result?;
                    divisor
                        .is_power_of_two()
                        .then(|| (result.value, divisor - 1))
                })
                .collect();
            if !masks.is_sorted_by_key(|(value, _)| *value) {
                masks.sort_unstable_by_key(|(value, _)| *value);
            }
            masks
        } else {
            Vec::new()
        },
        pending_provenance: SelectedInstructionProvenance::default(),
        pending_attributed_obligations: 0,
        current_source_block: None,
        current_operation_id: None,
        current_inlined_machine: None,
        required_values,
        class,
        constraints,
        catalog,
        registers: Vec::with_capacity(total_inst_and_term.saturating_mul(2)),
        activation_owner: None,
        pending_result_origins: std::mem::take(&mut cleanup_scratch.values.pending_origins),
        instructions: std::mem::take(instructions),
        pending_blocks: &mut cleanup_scratch.values.pending_blocks,
        open_block: None,
        next_block: source.blocks.len().try_into().map_err(|_| invalid())?,
        block_body_end: None,
        edge_work: std::mem::take(&mut cleanup_scratch.values.edge_work),
        definitions: std::mem::take(&mut cleanup_scratch.values.definitions),
        float64_definitions: std::mem::take(&mut cleanup_scratch.values.float64_definitions),
        wide_definitions: std::mem::take(&mut cleanup_scratch.values.wide_definitions),
        wide_pairs: std::mem::take(&mut cleanup_scratch.values.wide_pairs),
        scalar_float_plan: ieee_float_arithmetic::ScalarFloatPlan::default(),
        live_float_registers: ieee_float_arithmetic::LiveFloatRegisters::default(),
        conversion_alias_plan: integer_conversion::ConversionAliasPlan::default(),
        available_addresses: BlockAddressTable::default(),
        branch_compare_inverted: false,
        static_branch_result: None,
        transport: structural::Transport {
            place_aliasing,
            byte_slice_aliases,
            vector_ssa,
            place_facts,
            place_facts_sorted: place_facts.is_sorted_by_key(|fact| fact.place),
            ..structural::Transport::default()
        },
    };
    let function_abi = input.plan().function_abi(source.machine);
    let hardware_entry = function_abi.and_then(|abi| abi.assembly_hardware_entry);
    let preserve_cpu_nop = function_abi
        .is_some_and(|abi| abi.assembly_verbatim || abi.assembly_hardware_entry.is_some());
    structural::indirect_results::entry(source, environment, &mut builder)?;
    builder.scalar_float_plan = if has_any_scalar_float {
        ieee_float_arithmetic::ScalarFloatPlan::analyze(
            source,
            environment.target(),
            constraints,
            catalog,
            &builder.required_values,
            &assembly_values,
            hardware_entry.is_none(),
        )
    } else {
        ieee_float_arithmetic::ScalarFloatPlan::empty_with_keys(target_facts.float_reg_keys)
    };
    builder.conversion_alias_plan = if facts.conversion_candidate {
        integer_conversion::ConversionAliasPlan::analyze(
            source,
            &assembly_values,
            &builder.required_values,
        )
    } else {
        integer_conversion::ConversionAliasPlan::default()
    };
    let float_branch_target = builder
        .scalar_float_plan
        .keys
        .and_then(|keys| keys.compare_flags_key)
        .map(|_| environment.target());
    if has_conditional_terminator {
        cleanup_scratch
            .branch_uses
            .analyze_into(source, |value| builder.required_values.contains(&value));
    } else {
        cleanup_scratch.branch_uses.clear();
    }
    let mut absorbed_branch_constants = std::mem::take(&mut cleanup_scratch.values.absorbed);
    let mut branch_plans: Vec<control::BranchPlan<'_>> =
        std::mem::take(&mut cleanup_scratch.values.branches);
    if has_conditional_terminator {
        branch_plans.extend(source.blocks.iter().map(|block| {
            control::plan_branch_with_uses(
                &scoped_ranges.boolean_guards,
                &cleanup_scratch.branch_uses,
                block,
                float_branch_target,
                |value| builder.required_values.contains(&value),
                &mut absorbed_branch_constants,
            )
        }));
    } else {
        branch_plans.extend(
            source
                .blocks
                .iter()
                .map(|block| control::BranchPlan::none(block.instructions.len())),
        );
    }
    if !absorbed_branch_constants.is_sorted() {
        absorbed_branch_constants.sort_unstable();
    }
    absorbed_branch_constants.dedup();
    let branch_suffix_starts = &mut cleanup_scratch.values.suffix_starts;
    branch_suffix_starts.extend(branch_plans.iter().map(|plan| plan.start));
    let immediate_capabilities = target_facts.immediate_capabilities;
    let immediate_policy = integer_arithmetic::ImmediateFoldingPolicy {
        signed_power_of_two_remainder: input.signed_power_of_two_remainder,
        power_of_two_multiply_or_divide: input.target_instruction_fusion,
        static_compare: input.target_scalar_cleanup,
    };
    let immediate_constants = if facts.constants {
        integer_arithmetic::ImmediateConstants::analyze_in(
            source,
            immediate_capabilities,
            branch_suffix_starts,
            &assembly_values,
            &builder.required_values,
            publication,
            Some(&builder.transport.byte_slice_aliases),
            &absorbed_branch_constants,
            scoped_ranges,
            immediate_policy,
            std::mem::take(&mut cleanup_scratch.values.immediates),
        )
    } else {
        integer_arithmetic::ImmediateConstants::empty_with_scoped_ranges(
            scoped_ranges,
            immediate_policy,
        )
    };
    structural::entry(function, source, hardware_entry, environment, &mut builder)?;
    if let Some(hardware_entry) = hardware_entry {
        if environment.target().architecture != target::Architecture::X86_64 {
            return Err(invalid());
        }
        match hardware_entry {
            terminal_psi::AssemblyHardwareEntry::IdtNoErrorCode
            | terminal_psi::AssemblyHardwareEntry::IdtErrorCode => {
                if !source.parameters.is_empty() {
                    return Err(invalid());
                }
            }
            terminal_psi::AssemblyHardwareEntry::Syscall => {
                if !source.parameters.is_empty() && source.parameters.len() != 3 {
                    return Err(invalid());
                }
                if source.parameters.len() == 3 {
                    let mut syscall_entries = Vec::with_capacity(2);
                    for (index, register) in [
                        (0usize, target_vocabulary::MachineRegister::X86Rcx),
                        (1usize, target_vocabulary::MachineRegister::X86R11),
                    ] {
                        let parameter = &source.parameters[index];
                        if calling_conventions::ValueShape::for_internal_scalar(
                            parameter.scalar_type,
                        ) != Some(calling_conventions::ValueShape::integer(8, 8))
                        {
                            return Err(invalid());
                        }
                        if !builder.required_values.contains(&parameter.value) {
                            continue;
                        }
                        let fixed_view = environment
                            .fixed_register_view(register)
                            .ok_or_else(invalid)?;
                        let id = VirtualRegisterId(
                            builder.registers.len().try_into().map_err(|_| invalid())?,
                        );
                        builder.registers.push(VirtualRegister {
                            id,
                            scalar_type: parameter.scalar_type.as_checking(),
                            class,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: parameter.value,
                                parameter_index: index,
                            },
                            definition_site: Some(parameter.definition_site),
                            entry_fixed_view: Some(fixed_view),
                        });
                        syscall_entries.push((
                            parameter.value,
                            id,
                            parameter.definition_site,
                            parameter.scalar_type,
                        ));
                    }
                    for (value, input, site, scalar_type) in syscall_entries {
                        let output = builder.copy(input, value, site, scalar_type)?;
                        builder.definitions.push((value, output, site, scalar_type));
                    }
                    let rsp_parameter = &source.parameters[2];
                    if calling_conventions::ValueShape::for_internal_scalar(
                        rsp_parameter.scalar_type,
                    ) != Some(calling_conventions::ValueShape::integer(8, 8))
                    {
                        return Err(invalid());
                    }
                    if builder.required_values.contains(&rsp_parameter.value) {
                        let output = builder.register(
                            rsp_parameter.value,
                            rsp_parameter.definition_site,
                            rsp_parameter.scalar_type,
                        )?;
                        builder.emit_frame_address(
                            FrameStorageSlotId::ActivationBase,
                            output,
                            value_provenance(rsp_parameter.value),
                        )?;
                        builder.definitions.push((
                            rsp_parameter.value,
                            output,
                            rsp_parameter.definition_site,
                            rsp_parameter.scalar_type,
                        ));
                    }
                }
            }
        }
    } else {
        let mut initial_definitions = Vec::with_capacity(source.parameters.len());
        for (index, parameter) in source.parameters.iter().enumerate() {
            if wide_integer::is_wide_integer(parameter.scalar_type).is_some() {
                continue;
            }
            if scalar_stack_placement(&parameter.placement).is_some() {
                continue;
            }
            if !builder.required_values.contains(&parameter.value) {
                continue;
            }
            let [
                ValueLocation::Register {
                    register,
                    value_byte_offset: 0,
                    byte_size,
                },
            ] = parameter.placement.locations.as_slice()
            else {
                return Err(invalid());
            };
            if !calling_conventions::ValueShape::for_internal_scalar(parameter.scalar_type)
                .is_some_and(|carrier| {
                    carrier.byte_size == *byte_size && carrier == parameter.placement.shape
                })
            {
                return Err(invalid());
            }
            let fixed_view = environment
                .fixed_register_view(*register)
                .ok_or_else(invalid)?;
            let id = VirtualRegisterId(builder.registers.len().try_into().map_err(|_| invalid())?);
            let parameter_class = if let Some((_, key)) =
                incoming_float_transfer(parameter.scalar_type.as_checking(), constraints)
            {
                row(catalog, key)?
                    .operands
                    .first()
                    .ok_or_else(invalid)?
                    .class
            } else {
                class
            };
            builder.registers.push(VirtualRegister {
                id,
                scalar_type: parameter.scalar_type.as_checking(),
                class: parameter_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: parameter.value,
                    parameter_index: index,
                },
                definition_site: Some(parameter.definition_site),
                entry_fixed_view: Some(fixed_view),
            });
            initial_definitions.push((
                parameter.value,
                id,
                parameter.definition_site,
                parameter.scalar_type,
            ));
        }
        for (value, input, site, scalar_type) in initial_definitions {
            if let Some(reg_keys) = builder.scalar_float_plan.keys
                && builder.scalar_float_plan.is_entry_vec_only(value)
                && builder.registers[input.0 as usize].class == reg_keys.float64_class
            {
                let vec_output = builder.register(value, site, scalar_type)?;
                builder.registers[vec_output.0 as usize].class = reg_keys.vec128_class;
                let (bridge_kind, bridge_key) = reg_keys.float64_bridge_to_arith();
                builder.emit(
                    bridge_kind,
                    bridge_key,
                    &[input, vec_output],
                    value_provenance(value),
                )?;
                builder
                    .live_float_registers
                    .insert_entry(value, vec_output, site, scalar_type);
                continue;
            }
            if let Some(reg_keys) = builder.scalar_float_plan.keys
                && let Some(copy_key) = reg_keys.copy_float64_key
                && builder.scalar_float_plan.is_float64(value)
                && builder.registers[input.0 as usize].class == reg_keys.float64_class
            {
                let f64_output = builder.register(value, site, scalar_type)?;
                builder.registers[f64_output.0 as usize].class = reg_keys.float64_class;
                builder.emit(
                    SelectedInstructionKind::CopyFloat64,
                    copy_key,
                    &[input, f64_output],
                    value_provenance(value),
                )?;
                builder
                    .float64_definitions
                    .push((value, f64_output, site, scalar_type));
                continue;
            }
            let output = if let Some((kind, key)) =
                incoming_float_transfer(scalar_type.as_checking(), constraints)
            {
                let output = builder.register(value, site, scalar_type)?;
                builder.emit(kind, key, &[input, output], value_provenance(value))?;
                output
            } else if normalize_entry_integers
                && integer_carrier_normalization(scalar_type) != SelectedInstructionKind::CopyI64
            {
                let output = builder.register(value, site, scalar_type)?;
                let (kind, key) =
                    crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(
                        scalar_type,
                        constraints,
                    );
                builder.emit(kind, key, &[input, output], value_provenance(value))?;
                output
            } else {
                builder.copy(input, value, site, scalar_type)?
            };
            builder.definitions.push((value, output, site, scalar_type));
        }
        scalar_stack::entry(source, &mut builder)?;
        wide_integer::abi::entry_parameters(source, environment, &mut builder)?;
    }
    for (block_index, source_index) in order.iter().copied().enumerate() {
        let block = &source.blocks[source_index];
        let block_id = SelectedBlockId(u32::try_from(block_index).map_err(|_| invalid())?);
        for (parameter_index, parameter) in block.parameters.iter().enumerate() {
            if !builder.required_values.contains(&parameter.value) {
                continue;
            }
            if let Some(integer) = wide_integer::is_wide_integer(parameter.scalar_type) {
                let slot = wide_integer::ensure_wide_slot(&mut builder, parameter.value, integer);
                builder.wide_definitions.push((
                    parameter.value,
                    slot,
                    parameter.definition_site,
                    integer,
                ));
                continue;
            }
            let id =
                VirtualRegisterId(u32::try_from(builder.registers.len()).map_err(|_| invalid())?);
            let is_float64 = builder
                .scalar_float_plan
                .keys
                .filter(|_| builder.scalar_float_plan.is_float64(parameter.value));
            builder.registers.push(VirtualRegister {
                id,
                scalar_type: parameter.scalar_type.as_checking(),
                class: is_float64.map_or(class, |keys| keys.float64_class),
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: parameter.value,
                    block: block_id,
                    parameter_index,
                },
                definition_site: Some(parameter.definition_site),
                entry_fixed_view: None,
            });
            if is_float64.is_some() {
                builder.float64_definitions.push((
                    parameter.value,
                    id,
                    parameter.definition_site,
                    parameter.scalar_type,
                ));
            } else {
                builder.definitions.push((
                    parameter.value,
                    id,
                    parameter.definition_site,
                    parameter.scalar_type,
                ));
            }
        }
    }
    builder
        .transport
        .vector_ssa
        .allocate_block_parameter_registers(
            source,
            order,
            constraints,
            catalog,
            &mut builder.registers,
        )?;

    for (block_index, source_index) in order.iter().copied().enumerate() {
        let block = &source.blocks[source_index];
        let block_id = SelectedBlockId(u32::try_from(block_index).map_err(|_| invalid())?);
        let start = if block_index == 0 {
            0
        } else {
            builder.instructions.len()
        };
        builder.open_block = Some(operation_control::OpenBlock {
            id: block_id,
            origin: selected_instructions::SelectedBlockOrigin::Source(block.id),
            start,
        });
        if let Some(features) = wide_features {
            builder.wide_features = features.at(source_index);
        }
        structural::block_entry(source, block, &mut builder)?;
        builder.live_float_registers.begin_block();
        builder.branch_compare_inverted = false;
        let branch = &branch_plans[source_index];
        let branch_suffix = branch.start;
        for (operation_index, input_row) in block.instructions.iter().enumerate() {
            let operation = input_row;
            attribute_pending_obligations(
                builder.source_machine,
                builder.inlined_origins,
                builder.current_operation_id,
                builder.current_inlined_machine,
                &mut builder.pending_provenance,
                &mut builder.pending_attributed_obligations,
            );
            builder.current_operation_id = Some(operation.operation);
            builder.current_inlined_machine = inlined_origins.and_then(|origins| {
                let (origin_machine, _) =
                    origins.resolve_operation(source.machine, operation.operation);
                (origin_machine != source.machine).then_some(origin_machine)
            });
            let open = builder.open_block.ok_or_else(invalid)?;
            *current_operation = Some(operation.operation);
            builder.current_source_block = match open.origin {
                selected_instructions::SelectedBlockOrigin::Source(source_block_id) => {
                    Some((operation.operation, source_block_id))
                }
                selected_instructions::SelectedBlockOrigin::Operation { .. }
                | selected_instructions::SelectedBlockOrigin::CaseDispatch { .. }
                | selected_instructions::SelectedBlockOrigin::EdgeTransfer { .. } => None,
            };
            if !operation.is_call() && ieee_float_arithmetic::is_float_vec_barrier(operation) {
                builder.live_float_registers.on_barrier();
            }
            if let Some(kind @ LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }) =
                operation.structural()
                && byte_output::emit(
                    &EmissionRow::new(operation, EmissionKind::Instruction(kind)),
                    open.id,
                    open.start,
                    &mut builder,
                )?
            {
                continue;
            }
            if value_transport::is_dead_elidable_scalar(operation, &builder.required_values)
                || (!absorbed_branch_constants.is_empty()
                    && absorbed_branch_constants
                        .binary_search(&operation.operation)
                        .is_ok())
            {
                builder
                    .pending_provenance
                    .extend_operations([operation.operation]);
                // Saturating division and remainder still own their checked
                // nonzero obligations when no machine arithmetic is needed.
                use legalized_operations::LegalizedSaturatingOperator;
                if let Some(LegalizedScalarInstructionKind::SaturatingBinary {
                    operator:
                        LegalizedSaturatingOperator::Divide { obligation, .. }
                        | LegalizedSaturatingOperator::Remainder { obligation, .. },
                    ..
                }) = operation.structural()
                {
                    builder.pending_provenance.extend_obligations([*obligation]);
                }
                builder
                    .pending_provenance
                    .extend_work(operation.work.iter().copied());
                continue;
            }
            if builder
                .transport
                .byte_slice_aliases
                .is_elidable_read(operation.operation)
                && let Some(result) = operation.result
                && !builder.required_values.contains(&result.value)
            {
                let structural = operation.structural();
                if let Some(LegalizedScalarInstructionKind::ByteSequenceRead {
                    obligation, ..
                }) = structural
                {
                    builder
                        .pending_provenance
                        .extend_operations([operation.operation]);
                    builder.pending_provenance.extend_values([result.value]);
                    builder.pending_provenance.extend_obligations([*obligation]);
                    builder
                        .pending_provenance
                        .extend_work(operation.work.iter().copied());
                    continue;
                }
                if matches!(
                    structural,
                    Some(
                        LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                            | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                    )
                ) {
                    builder
                        .pending_provenance
                        .extend_operations([operation.operation]);
                    builder.pending_provenance.extend_values([result.value]);
                    builder
                        .pending_provenance
                        .extend_work(operation.work.iter().copied());
                    continue;
                }
            }
            if immediate_constants.is_folded_constant(operation) {
                continue;
            }
            if let Some(contract) = input_row.call_contract() {
                let call = EmissionRow::new(input_row, EmissionKind::Call(contract));
                if let Some(result) = input_row.result {
                    let scalar_type = result.scalar_type;
                    if let Some(integer) = wide_integer::is_wide_integer(scalar_type) {
                        wide_integer::abi::emit_wide_call(
                            function,
                            source,
                            &call,
                            integer,
                            environment,
                            &mut builder,
                        )?;
                    } else if let Some(output) =
                        scalar_call::emit(function, source, &call, environment, &mut builder)?
                    {
                        builder.definitions.push((
                            result.value,
                            output,
                            result.definition_site,
                            scalar_type,
                        ));
                    }
                } else {
                    unit_call::emit(function, source, &call, environment, &mut builder)?;
                }
                continue;
            }
            if let Some(foreign) = input_row.foreign_call() {
                let call = EmissionRow::new(input_row, EmissionKind::Foreign(foreign));
                normalized_foreign::emit(function, source, &call, environment, &mut builder)?;
                continue;
            }
            let Some(kind) = input_row.structural() else {
                // Fast zero-decode path for inline scalar ops (`Constant`,
                // `BooleanNot`, `BitwiseNot`, `Wrapping*`, `Bitwise*`, `Compare`,
                // `ExactBinary`): calls were already dispatched above, so none of
                // the structural or effectful handlers below can match.
                let op_kind = input_row.op_kind();
                let result = input_row.result.ok_or_else(invalid)?;
                let scalar_type = result.scalar_type;
                let needs_wide = wide_integer::is_wide_integer(scalar_type).is_some()
                    || matches!(
                        op_kind,
                        legalized_operations::control_flow::slab::NativeOpKind::Compare {
                            operand_type,
                            right_operand_type,
                            ..
                        } if wide_integer::is_wide_integer(*operand_type).is_some()
                            || wide_integer::is_wide_integer(*right_operand_type).is_some()
                    );
                if needs_wide {
                    let kind = input_row.kind();
                    let wide_row = &EmissionRow::new(input_row, EmissionKind::Instruction(&kind));
                    if wide_integer::try_emit(function, source, wide_row, &mut builder)? {
                        continue;
                    }
                }
                let operation = &EmissionRow::new(input_row, EmissionKind::Native(op_kind));
                let output = match op_kind {
                    legalized_operations::control_flow::slab::NativeOpKind::Compare { .. } => {
                        if operation_index < branch_suffix {
                            let prefer_less_than_flags =
                                branch.materialized_compare == Some(operation_index);
                            boolean_value::emit(
                                operation,
                                &immediate_constants,
                                &mut builder,
                                prefer_less_than_flags,
                            )?
                        } else {
                            if immediate_constants
                                .boolean_guards()
                                .get(input_row)
                                .is_some()
                            {
                                continue;
                            }
                            boolean_value::emit_branch_comparison(
                                function,
                                operation,
                                &immediate_constants,
                                &mut builder,
                                block.terminator.cleanup_calls().next().is_none(),
                            )?;
                            continue;
                        }
                    }
                    legalized_operations::control_flow::slab::NativeOpKind::BooleanNot { .. } => {
                        if operation_index < branch_suffix {
                            let prefer_less_than_flags =
                                branch.materialized_compare == Some(operation_index);
                            boolean_value::emit(
                                operation,
                                &immediate_constants,
                                &mut builder,
                                prefer_less_than_flags,
                            )?
                        } else {
                            continue;
                        }
                    }
                    legalized_operations::control_flow::slab::NativeOpKind::Constant(_)
                        if ieee_float_arithmetic::try_emit_immediate_constant(
                            operation,
                            &mut builder,
                        )? =>
                    {
                        continue;
                    }
                    legalized_operations::control_flow::slab::NativeOpKind::Constant(_)
                    | legalized_operations::control_flow::slab::NativeOpKind::BitwiseNot { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingAdd { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingSubtract {
                        ..
                    }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingMultiply {
                        ..
                    }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingShiftLeft {
                        ..
                    }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingShiftRight {
                        ..
                    }
                    | legalized_operations::control_flow::slab::NativeOpKind::BitwiseAnd { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::BitwiseOr { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::BitwiseXor { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::ExactBinary { .. } => {
                        integer_arithmetic::emit(
                            function,
                            environment,
                            operation,
                            &immediate_constants,
                            &mut builder,
                        )?
                    }
                    legalized_operations::control_flow::slab::NativeOpKind::Call(_)
                    | legalized_operations::control_flow::slab::NativeOpKind::NormalizedForeignCall(
                        _,
                    )
                    | legalized_operations::control_flow::slab::NativeOpKind::Structural(_) => {
                        return Err(invalid());
                    }
                };
                builder.definitions.push((
                    result.value,
                    output,
                    result.definition_site,
                    scalar_type,
                ));
                continue;
            };
            let operation = &EmissionRow::new(input_row, EmissionKind::Instruction(kind));
            if let LegalizedScalarInstructionKind::PortWrite {
                service,
                port,
                value,
            } = *operation.payload()
            {
                if operation.result.is_some() {
                    return Err(invalid());
                }
                let key = builder.constraints.port_write.ok_or_else(invalid)?;
                let provenance = builder.operation_value_provenance(operation, None);
                builder.emit(
                    SelectedInstructionKind::PortWrite {
                        service,
                        port,
                        value,
                    },
                    key,
                    &[],
                    provenance,
                )?;
                continue;
            }
            if let LegalizedScalarInstructionKind::AtomicFence { .. } = *operation.payload() {
                if operation.result.is_some() {
                    return Err(invalid());
                }
                let key = builder.constraints.atomic_fence.ok_or_else(invalid)?;
                let provenance = builder.operation_value_provenance(operation, None);
                builder.emit(SelectedInstructionKind::AtomicFence, key, &[], provenance)?;
                continue;
            }
            match operation.payload() {
                LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                | LegalizedScalarInstructionKind::ReadSegmentSelector { .. } => {
                    if structural::descriptor_tables(source, &mut builder, operation)? {
                        continue;
                    }
                }
                LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                | LegalizedScalarInstructionKind::FxState { .. } => {
                    if structural::global_descriptor_table(source, &mut builder, operation)? {
                        continue;
                    }
                }
                LegalizedScalarInstructionKind::RegisterAccess { .. } => {
                    if register_access::emit_prefetch(function, source, operation, &mut builder)?
                        || register_access::emit(
                            function,
                            operation,
                            preserve_cpu_nop,
                            &mut builder,
                        )?
                    {
                        continue;
                    }
                }
                LegalizedScalarInstructionKind::AccessorScalarAccess { .. } => {
                    if accessor_scalar_access::emit(source, operation, &mut builder)? {
                        continue;
                    }
                }
                LegalizedScalarInstructionKind::AtomicAccess { .. }
                    if atomic_access::emit(function, source, operation, &mut builder)? =>
                {
                    continue;
                }
                LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                | LegalizedScalarInstructionKind::MachineAddress { .. }
                | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                | LegalizedScalarInstructionKind::PortWrite { .. }
                | LegalizedScalarInstructionKind::AtomicFence { .. }
                | LegalizedScalarInstructionKind::SelectMachine { .. }
                | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                | LegalizedScalarInstructionKind::AtomicAccess { .. }
                | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
                | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                | LegalizedScalarInstructionKind::EstablishRecord { .. }
                | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                | LegalizedScalarInstructionKind::EstablishCase { .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                | LegalizedScalarInstructionKind::BorrowAt { .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                | LegalizedScalarInstructionKind::EstablishReference { .. }
                | LegalizedScalarInstructionKind::ReleaseReference { .. }
                | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
                | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
                | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                | LegalizedScalarInstructionKind::EstablishElementView { .. }
                | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                | LegalizedScalarInstructionKind::ElementViewRead { .. }
                | LegalizedScalarInstructionKind::ElementViewLength { .. }
                | LegalizedScalarInstructionKind::Constant(_)
                | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                | LegalizedScalarInstructionKind::BooleanNot { .. }
                | LegalizedScalarInstructionKind::IntegerWiden { .. }
                | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                | LegalizedScalarInstructionKind::ScalarSelect { .. }
                | LegalizedScalarInstructionKind::ScalarClassify { .. }
                | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
                | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                | LegalizedScalarInstructionKind::Call(_)
                | LegalizedScalarInstructionKind::BoundarySettlement(_)
                | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingConvert { .. }
                | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                | LegalizedScalarInstructionKind::WrappingDivide { .. }
                | LegalizedScalarInstructionKind::WrappingAdd { .. }
                | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactBinary { .. }
                | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                | LegalizedScalarInstructionKind::BitwiseOr { .. }
                | LegalizedScalarInstructionKind::BitwiseXor { .. }
                | LegalizedScalarInstructionKind::BitwiseNot { .. }
                | LegalizedScalarInstructionKind::BitOp { .. }
                | LegalizedScalarInstructionKind::Compare { .. } => {}
            }
            if wide_integer::try_emit(function, source, operation, &mut builder)? {
                continue;
            }
            if structural::operation(
                function,
                source,
                open.id,
                open.start,
                operation,
                &immediate_constants,
                &mut builder,
            )? {
                continue;
            }
            let result = operation.result.ok_or_else(invalid)?;
            let scalar_type = result.scalar_type;
            let output = if matches!(
                *operation.payload(),
                LegalizedScalarInstructionKind::Compare { .. }
                    | LegalizedScalarInstructionKind::BooleanNot { .. }
            ) && operation_index < branch_suffix
            {
                let prefer_less_than_flags = branch.materialized_compare == Some(operation_index);
                boolean_value::emit(
                    operation,
                    &immediate_constants,
                    &mut builder,
                    prefer_less_than_flags,
                )?
            } else {
                match operation.payload() {
                    LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                    | LegalizedScalarInstructionKind::SelectMachine { .. } => {
                        let (reference, expected_type) = match operation.payload() {
                            LegalizedScalarInstructionKind::ProgramImageAddress { .. } => (
                                selected_instructions::SelectedImageAddressReference::RetainedEntryStorageStart,
                                semantic_vocabulary::ScalarType::Integer(
                                    semantic_vocabulary::IntegerType::address(64).map_err(|_| invalid())?),
                            ),
                            LegalizedScalarInstructionKind::SelectMachine { descriptor } => {
                                if !matches!(scalar_type, semantic_vocabulary::ClosedScalarType::Callable(_)) {
                                    return Err(invalid());
                                }
                                (selected_instructions::SelectedImageAddressReference::MachineDescriptor { descriptor: *descriptor }, scalar_type.as_checking())
                            }
                            LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                            | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                            | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                            | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                            | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                            | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                            | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                            | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                            | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                            | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                            | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                            | LegalizedScalarInstructionKind::MachineAddress { .. }
                            | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                            | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                            | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                            | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                            | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                            | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                            | LegalizedScalarInstructionKind::FxState { .. }
                            | LegalizedScalarInstructionKind::RegisterAccess { .. }
                            | LegalizedScalarInstructionKind::PortWrite { .. }
                            | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                            | LegalizedScalarInstructionKind::AtomicFence { .. }
                            | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                            | LegalizedScalarInstructionKind::AtomicAccess { .. }
                            | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                            | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                            | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                            | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
                            | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                            | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                            | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                            | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                            | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                            | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                            | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                            | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                            | LegalizedScalarInstructionKind::EstablishRecord { .. }
                            | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                            | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                            | LegalizedScalarInstructionKind::EstablishCase { .. }
                            | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                            | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                            | LegalizedScalarInstructionKind::BorrowAt { .. }
                            | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                            | LegalizedScalarInstructionKind::EstablishReference { .. }
                            | LegalizedScalarInstructionKind::ReleaseReference { .. }
                            | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                            | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                            | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                            | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
                            | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                            | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
                            | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                            | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                            | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                            | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                            | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                            | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                            | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                            | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                            | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                            | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                            | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                            | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                            | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                            | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                            | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                            | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                            | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                            | LegalizedScalarInstructionKind::EstablishElementView { .. }
                            | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                            | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                            | LegalizedScalarInstructionKind::ElementViewRead { .. }
                            | LegalizedScalarInstructionKind::ElementViewLength { .. }
                            | LegalizedScalarInstructionKind::Constant(_)
                            | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                            | LegalizedScalarInstructionKind::BooleanNot { .. }
                            | LegalizedScalarInstructionKind::IntegerWiden { .. }
                            | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                            | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                            | LegalizedScalarInstructionKind::Call(_)
                            | LegalizedScalarInstructionKind::BoundarySettlement(_)
                            | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                            | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                            | LegalizedScalarInstructionKind::TrappingBinary { .. }
                            | LegalizedScalarInstructionKind::TrappingConvert { .. }
                            | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                            | LegalizedScalarInstructionKind::WrappingDivide { .. }
                            | LegalizedScalarInstructionKind::WrappingAdd { .. }
                            | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                            | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                            | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                            | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                            | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                            | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                            | LegalizedScalarInstructionKind::ExactBinary { .. }
                            | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                            | LegalizedScalarInstructionKind::BitwiseOr { .. }
                            | LegalizedScalarInstructionKind::BitwiseXor { .. }
                            | LegalizedScalarInstructionKind::BitwiseNot { .. }
                            | LegalizedScalarInstructionKind::BitOp { .. }
                            | LegalizedScalarInstructionKind::Compare { .. }
                            | LegalizedScalarInstructionKind::ScalarSelect { .. }
                            | LegalizedScalarInstructionKind::ScalarClassify { .. }
                            | LegalizedScalarInstructionKind::ScalarDeclassify { .. } => {
                                return Err(invalid());
                            }
                        };
                        if scalar_type.as_checking() != expected_type {
                            return Err(invalid());
                        }
                        let output =
                            builder.register(result.value, result.definition_site, scalar_type)?;
                        let key = builder
                            .constraints
                            .byte_literal_image_address
                            .ok_or_else(invalid)?;
                        let provenance =
                            builder.operation_value_provenance(operation, Some(result.value));
                        builder.emit_image(reference, key, &[output], provenance)?;
                        output
                    }
                    LegalizedScalarInstructionKind::MachineAddress { machine } => {
                        let expected_type = semantic_vocabulary::ScalarType::Integer(
                            semantic_vocabulary::IntegerType::address(64).map_err(|_| invalid())?,
                        );
                        if scalar_type.as_checking() != expected_type {
                            return Err(invalid());
                        }
                        let image =
                            builder.register(result.value, result.definition_site, scalar_type)?;
                        let address_key = builder
                            .constraints
                            .byte_literal_image_address
                            .ok_or_else(invalid)?;
                        let load_key = builder.constraints.load64.ok_or_else(invalid)?;
                        let provenance =
                            builder.operation_value_provenance(operation, Some(result.value));
                        builder.emit_image(
                            selected_instructions::SelectedImageAddressReference::NativeCodeLayout {
                                        machine: *machine,
                                    },
                            address_key,
                            &[image],
                            provenance.clone(),
                        )?;
                        let output =
                            builder.register(result.value, result.definition_site, scalar_type)?;
                        builder.emit(
                            SelectedInstructionKind::Load64 { byte_offset: 0 },
                            load_key,
                            &[image, output],
                            provenance,
                        )?;
                        output
                    }
                    LegalizedScalarInstructionKind::PortWrite { .. }
                    | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                    | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                    | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                    | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                    | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                    | LegalizedScalarInstructionKind::FxState { .. }
                    | LegalizedScalarInstructionKind::RegisterAccess { .. }
                    | LegalizedScalarInstructionKind::AtomicFence { .. }
                    | LegalizedScalarInstructionKind::AtomicAccess { .. }
                    | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                    | LegalizedScalarInstructionKind::WideIntegerConstant { .. } => {
                        return Err(invalid());
                    }
                    LegalizedScalarInstructionKind::IeeeFloatCompare { .. } => {
                        ieee_comparison::emit(operation, &mut builder)?
                    }
                    LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. } => {
                        if operation_index >= branch_suffix {
                            ieee_float_arithmetic::emit_branch_compare(operation, &mut builder)?;
                            continue;
                        }
                        match ieee_float_arithmetic::emit(operation, &mut builder)? {
                            Some(output) => output,
                            None => continue,
                        }
                    }
                    LegalizedScalarInstructionKind::FloatResultPolicy { .. } => {
                        float_result_policy::emit(operation, &mut builder)?
                    }
                    LegalizedScalarInstructionKind::ObserveStorageLocation { .. } => {
                        structural::storage_address(source, &mut builder, operation)?
                    }
                    LegalizedScalarInstructionKind::StructuralCaseMembership { .. } => {
                        structural::observe(source, &mut builder, operation)?
                    }
                    LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                        ..
                    }
                    | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. } => {
                        structural::read(source, &mut builder, operation)?
                    }
                    LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceLength { .. } => {
                        structural::byte_observation(
                            source,
                            &mut builder,
                            operation,
                            &immediate_constants,
                        )?
                    }
                    LegalizedScalarInstructionKind::ByteSequencePredicate { .. } => {
                        structural::byte_predicate(source, &mut builder, operation)?
                    }
                    LegalizedScalarInstructionKind::ByteSequenceEqual { .. } => {
                        structural::byte_equal(source, &mut builder, operation)?
                    }
                    LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. } => {
                        structural::byte_field_read(source, &mut builder, operation)?
                    }
                    LegalizedScalarInstructionKind::ElementViewRead { .. }
                    | LegalizedScalarInstructionKind::ElementViewLength { .. } => {
                        structural::element_observation(source, &mut builder, operation)?
                    }
                    LegalizedScalarInstructionKind::Compare { .. } => {
                        if immediate_constants
                            .boolean_guards()
                            .get(input_row)
                            .is_some()
                        {
                            continue;
                        }
                        boolean_value::emit_branch_comparison(
                            function,
                            operation,
                            &immediate_constants,
                            &mut builder,
                            block.terminator.cleanup_calls().next().is_none(),
                        )?;
                        continue;
                    }
                    LegalizedScalarInstructionKind::BooleanNot { .. } => {
                        continue;
                    }
                    LegalizedScalarInstructionKind::IntegerWiden { .. }
                    | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    | LegalizedScalarInstructionKind::ScalarRepresentationView { .. } => {
                        integer_conversion::emit(operation, &mut builder, function)?
                    }
                    LegalizedScalarInstructionKind::ScalarSelect {
                        condition,
                        when_true,
                        when_false,
                    } => {
                        let result = operation
                            .result
                            .ok_or_else(SelectedInstructionError::custody)?;
                        let (_, cond_register, _, cond_type) = builder
                            .resolve(*condition)
                            .ok_or_else(SelectedInstructionError::custody)?;
                        let (_, true_register, _, true_type) = builder
                            .resolve(*when_true)
                            .ok_or_else(SelectedInstructionError::custody)?;
                        let (_, false_register, _, false_type) = builder
                            .resolve(*when_false)
                            .ok_or_else(SelectedInstructionError::custody)?;
                        if !cond_type.is_boolean()
                            || true_type != result.scalar_type
                            || false_type != result.scalar_type
                        {
                            return Err(SelectedInstructionError::custody());
                        }
                        let select_key = builder
                            .constraints
                            .select_i64
                            .ok_or_else(SelectedInstructionError::custody)?;
                        builder.emit(
                            SelectedInstructionKind::CompareI64Zero,
                            builder.constraints.compare_i64_zero,
                            &[cond_register],
                            structural::operation_provenance(
                                operation,
                                [*condition, *when_true, *when_false, result.value],
                            ),
                        )?;
                        let output = builder.register(
                            result.value,
                            result.definition_site,
                            result.scalar_type,
                        )?;
                        if builder.is_secret_value(result.value)
                            || builder.payloads.is_secret_register(cond_register)
                            || builder.payloads.is_secret_register(true_register)
                            || builder.payloads.is_secret_register(false_register)
                        {
                            builder.payloads.mark_secret_register(output);
                        }
                        builder.emit(
                            SelectedInstructionKind::SelectI64 {
                                condition: selected_instructions::SelectI64Condition::NotEqual,
                            },
                            select_key,
                            &[true_register, false_register, output],
                            value_provenance(result.value),
                        )?;
                        output
                    }
                    LegalizedScalarInstructionKind::ScalarClassify { value } => {
                        let result = operation
                            .result
                            .ok_or_else(SelectedInstructionError::custody)?;
                        let (_, src_register, _, src_type) = builder
                            .resolve(*value)
                            .ok_or_else(SelectedInstructionError::custody)?;
                        if src_type != result.scalar_type {
                            return Err(SelectedInstructionError::custody());
                        }
                        let output = builder.register(
                            result.value,
                            result.definition_site,
                            result.scalar_type,
                        )?;
                        builder.payloads.mark_secret_register(output);
                        builder.emit(
                            SelectedInstructionKind::CopyI64,
                            builder.constraints.copy_i64,
                            &[src_register, output],
                            structural::operation_provenance(operation, [*value, result.value]),
                        )?;
                        output
                    }
                    LegalizedScalarInstructionKind::ScalarDeclassify { value } => {
                        let result = operation
                            .result
                            .ok_or_else(SelectedInstructionError::custody)?;
                        let (_, src_register, _, src_type) = builder
                            .resolve(*value)
                            .ok_or_else(SelectedInstructionError::custody)?;
                        if src_type != result.scalar_type {
                            return Err(SelectedInstructionError::custody());
                        }
                        let output = builder.register(
                            result.value,
                            result.definition_site,
                            result.scalar_type,
                        )?;
                        // Explicit release: output is public; input `src_register` retains its secrecy.
                        builder.emit(
                            SelectedInstructionKind::CopyI64,
                            builder.constraints.copy_i64,
                            &[src_register, output],
                            structural::operation_provenance(operation, [*value, result.value]),
                        )?;
                        output
                    }
                    LegalizedScalarInstructionKind::Constant(_)
                        if ieee_float_arithmetic::try_emit_immediate_constant(
                            operation,
                            &mut builder,
                        )? =>
                    {
                        continue;
                    }
                    LegalizedScalarInstructionKind::BitwiseAnd { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. }
                    | LegalizedScalarInstructionKind::BitwiseOr { .. }
                    | LegalizedScalarInstructionKind::BitwiseXor { .. }
                    | LegalizedScalarInstructionKind::Constant(_)
                    | LegalizedScalarInstructionKind::ExactBinary { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingConvert { .. }
                    | LegalizedScalarInstructionKind::WrappingAdd { .. }
                    | LegalizedScalarInstructionKind::WrappingDivide { .. }
                    | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                    | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                    | LegalizedScalarInstructionKind::WrappingSubtract { .. } => {
                        integer_arithmetic::emit(
                            function,
                            environment,
                            operation,
                            &immediate_constants,
                            &mut builder,
                        )?
                    }
                    LegalizedScalarInstructionKind::InstallStaticInterrupt { .. } => {
                        return Err(SelectedInstructionError::custody_because(
                            "installed table publication requires the complete guarded physical implementation",
                        ));
                    }
                    LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                    | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                    | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                    | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                    | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                    | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                    | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                    | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                    | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                    | LegalizedScalarInstructionKind::EstablishRecord { .. }
                    | LegalizedScalarInstructionKind::EstablishCase { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                    | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                    | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                    | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                    | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                    | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                    | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                    | LegalizedScalarInstructionKind::BorrowAt { .. }
                    | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                    | LegalizedScalarInstructionKind::EstablishReference { .. }
                    | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                    | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                    | LegalizedScalarInstructionKind::ReleaseReference { .. }
                    | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                    | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                    | LegalizedScalarInstructionKind::BoundarySettlement(_)
                    | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                    | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                        ..
                    }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                    | LegalizedScalarInstructionKind::EstablishElementView { .. }
                    | LegalizedScalarInstructionKind::ElementViewSubslice { .. } => {
                        return Err(invalid());
                    }
                    LegalizedScalarInstructionKind::Call(_) => return Err(invalid()),
                }
            };
            builder
                .definitions
                .push((result.value, output, result.definition_site, scalar_type));
        }
        attribute_pending_obligations(
            builder.source_machine,
            builder.inlined_origins,
            builder.current_operation_id,
            builder.current_inlined_machine,
            &mut builder.pending_provenance,
            &mut builder.pending_attributed_obligations,
        );
        builder.current_operation_id = None;
        builder.current_inlined_machine = inlined_origins.and_then(|origins| {
            let (origin_machine, _) = origins.resolve_block(source.machine, block.id);
            (origin_machine != source.machine).then_some(origin_machine)
        });
        *current_operation = None;
        builder.current_source_block = None;
        let open = builder.open_block.ok_or_else(invalid)?;
        let terminator = if let Some(exited) = process_exit::build(
            function,
            source,
            block,
            open.id,
            open.start,
            &mut builder,
            environment,
        )? {
            exited
        } else {
            control::build(
                branch,
                function,
                source,
                block,
                selected_positions,
                &mut builder,
                environment,
            )?
        };
        if !builder.pending_provenance.is_empty() || !builder.pending_result_origins.is_empty() {
            return Err(invalid());
        }
        let body_end = builder.block_body_end.take().unwrap_or(
            builder
                .instructions
                .len()
                .checked_sub(1)
                .ok_or_else(invalid)?,
        );
        operation_control::close(&mut builder, terminator, body_end)?;
        let effect = match &block.terminator {
            legalized_operations::LegalizedScalarTerminator::Jump { effect, .. }
            | legalized_operations::LegalizedScalarTerminator::Conditional { effect, .. }
            | legalized_operations::LegalizedScalarTerminator::StructuralCase { effect, .. } => {
                Some(*effect)
            }
            legalized_operations::LegalizedScalarTerminator::EliminateEmpty { .. }
            | legalized_operations::LegalizedScalarTerminator::InvokeNoNormal { .. }
            | legalized_operations::LegalizedScalarTerminator::ExternalCompletion { .. }
            | legalized_operations::LegalizedScalarTerminator::Crash { .. }
            | legalized_operations::LegalizedScalarTerminator::PrivilegeExit { .. }
            | legalized_operations::LegalizedScalarTerminator::Return(_)
            | legalized_operations::LegalizedScalarTerminator::ReturnCleanup { .. } => None,
        };
        if let Some(effect) = effect {
            for (owner, call) in block.terminator.cleanup_calls() {
                let edge = owner.edge().ok_or_else(invalid)?;
                builder.current_inlined_machine = inlined_origins.and_then(|origins| {
                    let (origin_machine, _) = origins.resolve_edge(source.machine, edge);
                    (origin_machine != source.machine).then_some(origin_machine)
                });
                let start = builder.instructions.len();
                cleanup_call::emit(
                    function,
                    source,
                    *owner,
                    call,
                    effect,
                    &mut builder,
                    environment,
                )?;
                let instructions = builder.instructions[start..].to_vec();
                builder.edge_work_at(edge)?.cleanup.extend(instructions);
            }
        }
    }
    builder.current_operation_id = None;
    builder.current_inlined_machine = None;
    let (blocks, candidates) =
        operation_control::finish_blocks(builder.pending_blocks, &mut builder.instructions)?;
    crate::instruction_selection::selection::storage_origin_input::resolve_memory_origins(
        source,
        &mut builder.transport.memory,
    )?;
    let owned_copies = std::mem::take(&mut builder.transport.owned_copies);
    builder.payloads.entry_aarch64_features =
        target::Aarch64FeatureSet::from_raw_bits(source.entry_aarch64_features_bits());
    if !builder.secret_values.is_empty() {
        for register in &builder.registers {
            let source_value = match register.origin {
                VirtualRegisterOrigin::EntryParameter { source_value, .. }
                | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                | VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                    Some(source_value)
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::AbiTransport { .. } => None,
            };
            if let Some(value) = source_value
                && builder.is_secret_value(value)
            {
                builder.payloads.mark_secret_register(register.id);
            }
        }
    }
    let mut selected = SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            payloads: builder.payloads,
            machine: source.machine,
            attachment: source.attachment,
            provenance: if defer_contracts.provenance {
                target_vocabulary::TerminalPsiProvenance::default()
            } else {
                source.provenance.clone()
            },
            structural: if defer_contracts.structural {
                None
            } else {
                source.structural.clone()
            },
            structural_block_parameters: {
                let has_promoted_parameters = builder.transport.vector_ssa.has_block_parameters();
                let mut rows: Vec<_> = source
                    .blocks
                    .iter()
                    .filter_map(|block| {
                        if block.structural_parameters.is_empty() {
                            return None;
                        }
                        if !has_promoted_parameters {
                            return Some((
                                block.id,
                                std::sync::Arc::clone(&block.structural_parameters),
                            ));
                        }
                        let retained: Vec<_> = block
                            .structural_parameters
                            .iter()
                            .filter(|param| {
                                !builder
                                    .transport
                                    .vector_ssa
                                    .is_promoted_block_parameter(block.id, param.place)
                            })
                            .cloned()
                            .collect();
                        (!retained.is_empty()).then(|| (block.id, retained.into()))
                    })
                    .collect();
                if !rows.is_sorted_by_key(|(block, _)| *block) {
                    rows.sort_unstable_by_key(|(block, _)| *block);
                }
                if rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                    return Err(invalid());
                }
                rows
            },
            outgoing_arguments: builder.transport.slots,
            local_storage_slots: builder.transport.local_slots,
            calls: builder.transport.calls,
            normalized_foreign_calls: builder.transport.normalized_foreign_calls,
            memory_accesses: builder.transport.memory,
            boundary_settlements: builder.transport.settlements,
            virtual_registers: builder.registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks,
    };
    let mut fact_tracking =
        fact_transport::SelectionFactTracking::from_builder(&builder.definitions, &selected);
    *instructions = builder.instructions;
    let vector_ssa = builder.transport.vector_ssa;
    cleanup_scratch.values.definitions = builder.definitions;
    cleanup_scratch.values.float64_definitions = builder.float64_definitions;
    cleanup_scratch.values.wide_definitions = builder.wide_definitions;
    cleanup_scratch.values.wide_pairs = builder.wide_pairs;
    let dissolved = if input.target_scalar_cleanup {
        Some(
            crate::instruction_selection::selection::shared_parameters::share(
                function,
                &mut selected,
                &mut builder.edge_work,
                &owned_copies,
                constraints,
                catalog,
            )?,
        )
    } else {
        None
    };
    crate::instruction_selection::selection::edge_transfers::prepare(
        function,
        &mut selected,
        constraints,
        environment,
        &mut builder.edge_work,
        builder.allow_vector128_copy,
        builder.x86_deployment_features,
    )?;
    cleanup_scratch.values.assembly_values = assembly_values;
    cleanup_scratch.values.pending_origins = builder.pending_result_origins;
    cleanup_scratch.values.edge_work = builder.edge_work;
    cleanup_scratch.values.absorbed = absorbed_branch_constants;
    cleanup_scratch.values.demand.required = builder.required_values;
    (
        cleanup_scratch.values.mutations,
        cleanup_scratch.values.homes,
    ) = builder.transport.place_aliasing.recycle();
    call_tables.recycle(
        &mut cleanup_scratch.values.call_types,
        &mut cleanup_scratch.values.call_cuts,
    );
    // No slab references survive selection. Recycle only empty allocations.
    cleanup_scratch.values.branches = reuse_empty(branch_plans);
    if let Some(dissolved) = dissolved {
        crate::instruction_selection::selection::shared_parameters::drop_copies(
            &mut selected,
            dissolved,
            Some(&mut fact_tracking.canonical_registers),
        );
    }
    let local_wide_features = if wide_features.is_none()
        && environment.target().architecture == target::Architecture::X86_64
        && facts.packed_op
        && source.blocks.iter().any(|block| {
            block
                .instructions
                .iter()
                .any(|row| row.structural().and_then(wide_x86_feature).is_some())
        }) {
        wide_features::local_features(&selected, selected_positions, input.x86_deployment_features)
    } else {
        Vec::new()
    };
    if input.target_scalar_cleanup {
        crate::instruction_selection::selection::jump_contraction::contract(
            &mut selected,
            constraints,
            catalog,
            Some(&mut fact_tracking),
            Some(&mut cleanup_scratch.jump_contraction),
        )?;
    }
    if input.target_tail_call_optimization {
        tail_call::promote(
            &mut selected,
            source,
            hardware_entry,
            environment,
            call_key_index,
            &mut fact_tracking.canonical_registers,
        )?;
    }
    if input.target_scalar_cleanup {
        crate::instruction_selection::selection::view_descriptor_loads::cleanup(
            &mut selected,
            Some(environment.target()),
            Some(
                crate::instruction_selection::selection::view_descriptor_loads::ViewDescriptorCleanupContext {
                    register_flags: &mut fact_tracking.canonical_registers,
                    scratch: cleanup_scratch,
                    structural_override: if defer_contracts.structural {
                        source.structural.as_ref()
                    } else {
                        None
                    },
                },
            ),
        );
        crate::instruction_selection::selection::jump_contraction::forward_fixed_views(
            &mut selected,
            environment.physical(),
            Some(&mut fact_tracking.canonical_registers),
            Some(&mut cleanup_scratch.forward_fixed_views),
        );
    }
    if input.target_instruction_fusion {
        use selected_instructions::FunctionOptFlags;
        // These fusions can only remove candidates for the next two.
        if candidates.contains(FunctionOptFlags::HAS_COND_BRANCH) {
            crate::instruction_selection::selection::jump_contraction::fuse_compare_zero_branches(
                &mut selected,
                constraints,
                catalog,
            )?;
        }
        if candidates.contains(FunctionOptFlags::HAS_DIV_OR_MUL) {
            crate::instruction_selection::selection::jump_contraction::fuse_multiply_add(
                &mut selected,
                constraints,
                catalog,
                Some(&mut fact_tracking.canonical_registers),
            )?;
        }
        if candidates.contains(FunctionOptFlags::HAS_ROTATE_CANDIDATE) {
            crate::instruction_selection::selection::jump_contraction::fuse_rotate_right(
                &mut selected,
                constraints,
                catalog,
                Some(&mut fact_tracking.canonical_registers),
                normalize_entry_integers,
            )?;
        }
        crate::instruction_selection::selection::shifted_alu_fusion::fuse_shifted_alu(
            &mut selected,
            constraints,
            catalog,
            Some(&mut fact_tracking.canonical_registers),
        )?;
    }
    // Straight-line packing still assumes NEON. Counted loops below choose
    // a legal integer form from the deployment's instruction set.
    let has_neon = matches!(
        input.plan().profile.and_then(target::target_profile_baseline_features),
        Some(target::TargetBaselineFeatures::Aarch64(features)) if features.contains(target::Aarch64TargetFeature::Neon)
    );
    if input.allow_vector128_copy && has_neon {
        crate::instruction_selection::selection::transport::slp_vectorize::vectorize(
            &mut selected,
            constraints,
            catalog,
        )?;
    }
    if input.allow_auto_vectorize && input.allow_opportunistic_vector_registers {
        vectorize_selected_loops(
            &mut selected,
            input,
            constraints,
            environment,
            if defer_contracts.structural {
                source.structural.as_ref()
            } else {
                None
            },
        )?;
    }
    if !selected.ids_are_positions() {
        return Err(SelectedInstructionError::custody_because(
            "selected block or virtual register ID differs from its position",
        ));
    }
    crate::instruction_selection::selection::residency_verifier::verify_stage01_register_residency(
        &selected,
        place_facts,
        &vector_ssa,
        environment,
    )?;
    let transport = fact_transport::project_function_selection_transport_with_scratch(
        &selected,
        source,
        immediate_constants.scoped_ranges(),
        proved_ranges,
        normalize_entry_integers,
        &fact_tracking,
        &mut cleanup_scratch.fact_transport,
    );
    #[cfg(debug_assertions)]
    if let Some(selected_ranges) = transport.selected_value_ranges.as_deref() {
        selected_instructions::verify_selected_function_value_ranges(&selected, selected_ranges)
            .map_err(|_| {
                SelectedInstructionError::custody_because(
                    "projected selected value ranges violated function invariants",
                )
            })?;
    }

    if facts.constants {
        cleanup_scratch.values.immediates = reuse_empty(immediate_constants.into_entries());
    }
    Ok(fact_transport::SelectedFunctionBundle {
        function: selected,
        local_wide_features,
        transport,
    })
}

/// O(blocks + edges) 3-color DFS detecting whether a selected CFG contains any
/// cycle/backedge so acyclic multi-block functions skip loop vectorization in O(1).
fn selected_cfg_has_cycle(selected: &SelectedFunction) -> bool {
    let block_count = selected.blocks.len();
    if block_count < 2 {
        return false;
    }
    let ids_are_positions = selected
        .blocks
        .iter()
        .enumerate()
        .all(|(position, block)| block.id.0 as usize == position);
    if !ids_are_positions {
        return true;
    }
    let entry_index = selected.entry_block.0 as usize;
    if entry_index >= block_count {
        return true;
    }
    let mut succ_buf = Vec::with_capacity(block_count * 2);
    let mut succ_ranges = Vec::with_capacity(block_count);
    for block in &selected.blocks {
        let start = succ_buf.len();
        for successor in selected_instructions::terminator_successors(&block.terminator) {
            let target = successor.block.0 as usize;
            if target < block_count {
                succ_buf.push(target);
            }
        }
        succ_ranges.push((start, succ_buf.len()));
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum VisitColor {
        Unvisited,
        Active,
        Finished,
    }
    let mut color = vec![VisitColor::Unvisited; block_count];
    let mut stack = Vec::with_capacity(block_count.min(32));
    color[entry_index] = VisitColor::Active;
    stack.push((entry_index, succ_ranges[entry_index].0));
    while let Some((node, next_edge)) = stack.last_mut() {
        let end = succ_ranges[*node].1;
        if *next_edge < end {
            let target = succ_buf[*next_edge];
            *next_edge += 1;
            match color[target] {
                VisitColor::Active => return true,
                VisitColor::Unvisited => {
                    color[target] = VisitColor::Active;
                    stack.push((target, succ_ranges[target].0));
                }
                VisitColor::Finished => {}
            }
        } else {
            color[*node] = VisitColor::Finished;
            stack.pop();
        }
    }
    false
}

pub(crate) fn vectorize_selected_loops(
    selected: &mut SelectedFunction,
    input: &crate::input::BoundExecutionPlan<'_>,
    constraints: &SelectedConstraintKeys,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    deferred_structural: Option<&target_vocabulary::LegalizedStructuralContract>,
) -> Result<(), SelectedInstructionError> {
    if !selected_cfg_has_cycle(selected) {
        return Ok(());
    }
    use selected_instruction_analyses::auto_vectorize::{
        LoopPass, VectorizationError, vectorize_scalar_loops_for_profile,
    };
    let microarch = input
        .microarch_profile
        .unwrap_or_else(|| target::MicroarchProfile::default_for_target(environment.target()));
    let pass = LoopPass::Selection {
        allow_vector128_copy: input.allow_vector128_copy,
        isa: selected_instruction_analyses::auto_vectorize::LoopIsa::for_target(
            input.plan().profile,
            input.x86_deployment_features,
        ),
    };
    let result = if let Some(structural) = deferred_structural {
        vectorize_scalar_loops_for_profile(
            selected,
            Some(structural),
            pass,
            environment.target(),
            microarch,
            constraints,
            environment.constraints(),
        )
    } else if std::sync::Arc::strong_count(&selected.contracts) == 1 {
        let structural = std::sync::Arc::make_mut(&mut selected.contracts)
            .structural
            .take();
        let outcome = vectorize_scalar_loops_for_profile(
            selected,
            structural.as_ref(),
            pass,
            environment.target(),
            microarch,
            constraints,
            environment.constraints(),
        );
        std::sync::Arc::make_mut(&mut selected.contracts).structural = structural;
        outcome
    } else {
        let structural = selected.structural.clone();
        vectorize_scalar_loops_for_profile(
            selected,
            structural.as_ref(),
            pass,
            environment.target(),
            microarch,
            constraints,
            environment.constraints(),
        )
    };
    result.map_err(|error| match error {
        VectorizationError::MissingConstraint(key) => {
            SelectedInstructionError::MissingConstraint(key)
        }
        VectorizationError::MalformedLoop => SelectedInstructionError::custody(),
    })
}

pub(crate) fn next_index(len: usize) -> Result<u32, SelectedInstructionError> {
    len.try_into()
        .map_err(|_| SelectedInstructionError::custody())
}

/// Append a 64-bit integer scratch register owned by `operand` of
/// `instruction`. `None` means the register table is full; each caller
/// reports that with its own refusal.
pub(crate) fn push_scratch(
    registers: &mut Vec<VirtualRegister>,
    class: RegisterClassId,
    sign: IntegerSign,
    instruction: SelectedInstructionId,
    operand: u16,
) -> Option<VirtualRegisterId> {
    let id = VirtualRegisterId(registers.len().try_into().ok()?);
    registers.push(VirtualRegister {
        id,
        scalar_type: ScalarType::Integer(semantic_vocabulary::IntegerType::new(sign, 64).ok()?),
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Some(id)
}

// Block-local CSE table of already-materialized pure transport addresses
// (scaled element indices, indexed/scaled element addresses, and constant
// pointer offsets). Cleared automatically on block change (`sync_block`) and
// on any call or atomic fence in `Builder::emit` so temporary address
// registers never leak across blocks or extend live ranges across calls.
#[derive(Clone, Copy)]
enum BlockAddressEntry {
    ScaledIndex(VirtualRegisterId, u64, VirtualRegisterId),
    IndexedAddress(VirtualRegisterId, VirtualRegisterId, VirtualRegisterId),
    ScaledAddress(VirtualRegisterId, VirtualRegisterId, u64, VirtualRegisterId),
    OffsetAddress(VirtualRegisterId, u32, VirtualRegisterId),
}

#[derive(Default)]
pub(crate) struct BlockAddressTable {
    block: Option<SelectedBlockId>, // Active block; mismatch triggers `clear()`.
    entries: Vec<BlockAddressEntry>,
}

impl BlockAddressTable {
    pub(crate) fn clear(&mut self) {
        self.block = None;
        self.entries.clear();
    }

    fn sync_block(&mut self, block: Option<SelectedBlockId>) {
        if self.block != block {
            self.clear();
            self.block = block;
        }
    }
}

/// Dense O(1) value-definition table preserving first-definition-wins lookup.
pub(crate) trait KeyedByValueId: Copy {
    fn value_id(&self) -> ValueId;
}

impl KeyedByValueId
    for (
        ValueId,
        VirtualRegisterId,
        ValueDefinitionSite,
        semantic_vocabulary::ClosedScalarType,
    )
{
    #[inline]
    fn value_id(&self) -> ValueId {
        self.0
    }
}

impl KeyedByValueId
    for (
        ValueId,
        LocalStorageSlotId,
        ValueDefinitionSite,
        semantic_vocabulary::ClosedIntegerType,
    )
{
    #[inline]
    fn value_id(&self) -> ValueId {
        self.0
    }
}

pub(crate) struct ValueDefinitionTable<T> {
    by_value: Vec<Option<T>>, // Indexed directly by `ValueId.get()`; first definition wins (`get_or_insert`).
}

impl<T> Default for ValueDefinitionTable<T> {
    fn default() -> Self {
        Self {
            by_value: Vec::new(),
        }
    }
}

impl<T: KeyedByValueId> ValueDefinitionTable<T> {
    fn reset(&mut self) -> usize {
        self.by_value.clear();
        self.by_value.capacity() * size_of::<Option<T>>()
    }

    #[inline]
    pub(crate) fn push(&mut self, entry: T) {
        let slot_index = entry.value_id().get() as usize;
        if slot_index >= self.by_value.len() {
            self.by_value.resize(slot_index + 1, None);
        }
        self.by_value[slot_index].get_or_insert(entry);
    }

    #[inline]
    pub(crate) fn get(&self, value: ValueId) -> Option<T> {
        self.by_value.get(value.get() as usize).copied().flatten()
    }

    #[inline]
    pub(crate) fn iter(&self) -> impl Iterator<Item = T> + '_ {
        self.by_value.iter().copied().flatten()
    }
}

type RegisterDefinitions = ValueDefinitionTable<(
    ValueId,
    VirtualRegisterId,
    ValueDefinitionSite,
    semantic_vocabulary::ClosedScalarType,
)>;

type WideDefinitions = ValueDefinitionTable<(
    ValueId,
    LocalStorageSlotId,
    ValueDefinitionSite,
    semantic_vocabulary::ClosedIntegerType,
)>;

#[derive(Default)]
pub(crate) struct DefinitionScratch {
    demand: value_transport::Worklist,
    assembly_values: Vec<ValueId>,
    incoming: Vec<(ValueId, ValueId)>,
    pending_origins: Vec<VirtualRegisterId>,
    edge_work: Vec<crate::instruction_selection::selection::edge_transfers::EdgeWork>,
    branches: Vec<control::BranchPlan<'static>>,
    suffix_starts: Vec<usize>,
    absorbed: Vec<semantic_vocabulary::OperationId>,
    immediates: Vec<integer_arithmetic::ConstantEntry<'static>>,
    mutations: Vec<semantic_vocabulary::PlaceId>,
    homes: Vec<semantic_vocabulary::PlaceId>,
    call_types: Vec<Option<semantic_vocabulary::ClosedScalarType>>,
    call_cuts:
        Vec<crate::instruction_selection::selection::call_abi::function_tables::OperationCut>,

    definitions: RegisterDefinitions,
    float64_definitions: RegisterDefinitions,
    wide_pairs: ValueDefinitionTable<wide_integer::RegisterPair>, // Block-local 128-bit register pairs; only valid in their defining block.
    wide_definitions: WideDefinitions,
    pending_blocks: Vec<operation_control::PendingBlock>,
}

// Drop borrowed rows before changing the lifetime of the empty buffer.
// Vec's in-place collect reuses storage for these identical layouts.
fn reuse_empty<Row, Empty>(mut rows: Vec<Row>) -> Vec<Empty> {
    rows.clear();
    rows.into_iter()
        .map(|_| unreachable!("cleared rows"))
        .collect()
}

impl DefinitionScratch {
    fn reset(&mut self) -> usize {
        fn clear<T>(rows: &mut Vec<T>) -> usize {
            rows.clear();
            rows.capacity() * size_of::<T>()
        }
        self.pending_blocks.clear();
        self.definitions.reset()
            + self.float64_definitions.reset()
            + self.wide_pairs.reset()
            + self.wide_definitions.reset()
            + self.demand.reset()
            + clear(&mut self.assembly_values)
            + clear(&mut self.incoming)
            + clear(&mut self.pending_origins)
            + clear(&mut self.edge_work)
            + clear(&mut self.branches)
            + clear(&mut self.suffix_starts)
            + clear(&mut self.absorbed)
            + clear(&mut self.immediates)
            + clear(&mut self.mutations)
            + clear(&mut self.homes)
            + clear(&mut self.call_types)
            + clear(&mut self.call_cuts)
            + self.pending_blocks.capacity() * size_of::<operation_control::PendingBlock>()
    }
}

pub(crate) struct Builder<'a> {
    pub(crate) payloads: selected_instructions::SelectedPayloads,
    pub(crate) secret_values: &'a [ValueId],
    // Target, ABI, and pre-selection configuration (immutable during lowering).
    pub(crate) source_machine: semantic_vocabulary::MachineId,
    pub(crate) inlined_origins:
        Option<&'a operation_operands::place_facts::InlinedProvenanceOrigins>,
    pub(crate) installations: &'a bound_installations::BoundInstallations,
    pub(crate) publication: Option<&'a target_vocabulary::NativeFunctionPublication>,
    pub(crate) backings:
        &'a crate::instruction_selection::selection::foreign_scalar_backings::ForeignScalarBackings<
            'a,
        >,
    pub(crate) environment: &'a register_environment::ValidatedTargetRegisterEnvironment,
    pub(crate) call_key_index:
        &'a crate::instruction_selection::selection::call_abi::key_index::CallKeyIndex,
    pub(crate) call_tables:
        &'a crate::instruction_selection::selection::call_abi::function_tables::FunctionCallTables,
    pub(crate) scaled_loads: bool,
    pub(crate) allow_vector128_copy: bool,
    pub(crate) x86_deployment_features: target::X86FeatureSet,
    pub(crate) wide_features: target::X86FeatureSet,
    pub(crate) vnni_encoding: Option<selected_instructions::instructions::VnniEncoding>,
    pub(crate) crypto_rounds: &'a [(
        semantic_vocabulary::MachineId,
        terminal_psi::CheckedCryptoRound,
    )],
    pub(crate) x86_aes_ni: bool,
    pub(crate) x86_sha_ni: bool,
    pub(crate) x86_wide_compare_exchange: bool,
    pub(crate) remainder_masks: Vec<(ValueId, u64)>, // Sorted `(constant_value, divisor - 1)` for power-of-two unsigned remainder folding.
    pub(crate) required_values: value_transport::RequiredValues,
    pub(crate) class: RegisterClassId, // Default 64-bit integer GPR class.
    pub(crate) constraints: &'a SelectedConstraintKeys,
    pub(crate) catalog: &'a PreparedRegisterConstraintCatalog,

    // Per-function mutable emission and value-binding state.
    pub(crate) pending_provenance: SelectedInstructionProvenance, // Elided ops/work carried onto the next emitted instruction; must be empty at block close.
    pub(crate) pending_attributed_obligations: usize, // Prefix of `pending_provenance.obligations` already attributed to its originating machine/obligation.
    pub(crate) current_source_block: Option<(
        semantic_vocabulary::OperationId,
        semantic_vocabulary::BlockId,
    )>, // Tracks the owning source block for the active operation so `retain_result` resolves in O(1).
    pub(crate) current_operation_id: Option<semantic_vocabulary::OperationId>,
    pub(crate) current_inlined_machine: Option<semantic_vocabulary::MachineId>,
    pub(crate) transport: structural::Transport<'a>,
    pub(crate) registers: Vec<VirtualRegister>, // Indexed by `VirtualRegisterId.0`.
    pub(crate) activation_owner: Option<VirtualRegisterId>, // Lazily materialized fixed callee-saved execution-owner register for suspension-crossing calls.
    pub(crate) pending_result_origins: Vec<VirtualRegisterId>, // Result regs awaiting their defining `SelectedInstructionId`; must be empty at block close.
    pub(crate) instructions: Vec<SelectedInstruction>,
    pub(crate) pending_blocks: &'a mut Vec<operation_control::PendingBlock>, // Body ranges in the append-only instruction buffer.
    pub(crate) open_block: Option<operation_control::OpenBlock>,
    pub(crate) next_block: u32, // Next free `SelectedBlockId` for operation-owned blocks; starts at `source.blocks.len()`.
    pub(crate) block_body_end: Option<usize>, // Explicit body-end instruction index when a terminator emits extra instructions.
    pub(crate) edge_work: Vec<crate::instruction_selection::selection::edge_transfers::EdgeWork>,
    pub(crate) definitions: RegisterDefinitions,
    pub(crate) float64_definitions: RegisterDefinitions,
    pub(crate) wide_pairs: ValueDefinitionTable<wide_integer::RegisterPair>, // Block-local 128-bit register pairs; only valid in their defining block.
    pub(crate) wide_definitions: WideDefinitions,
    pub(crate) scalar_float_plan: ieee_float_arithmetic::ScalarFloatPlan,
    pub(crate) live_float_registers: ieee_float_arithmetic::LiveFloatRegisters,
    pub(crate) conversion_alias_plan: integer_conversion::ConversionAliasPlan,
    pub(crate) available_addresses: BlockAddressTable,
    pub(crate) branch_compare_inverted: bool, // Set when a fused branch comparison inverted its flag sense.
    pub(crate) static_branch_result: Option<(bool, SelectedInstructionProvenance)>, // Constant branch outcome folded from scoped ranges.
}

impl Builder<'_> {
    pub(crate) fn crash_form(
        &self,
    ) -> Result<(SelectedInstructionKind, RegisterConstraintKey), SelectedInstructionError> {
        if let Some(entry) = &self.installations.installed_entry {
            if entry.target != self.environment.target() {
                return Err(SelectedInstructionError::custody());
            }
            let key = self
                .constraints
                .privileged_crash
                .ok_or_else(SelectedInstructionError::custody)?;
            Ok((SelectedInstructionKind::PrivilegedCrash, key))
        } else {
            Ok((SelectedInstructionKind::Crash, self.constraints.crash))
        }
    }

    pub(crate) fn edge_work_at(
        &mut self,
        edge: semantic_vocabulary::EdgeId,
    ) -> Result<
        &mut crate::instruction_selection::selection::edge_transfers::EdgeWork,
        SelectedInstructionError,
    > {
        let position = self
            .edge_work
            .iter()
            .position(|work| work.edge == edge)
            .unwrap_or_else(|| {
                let position = self.edge_work.len();
                self.edge_work.push(
                    crate::instruction_selection::selection::edge_transfers::EdgeWork {
                        edge,
                        wide_case_payload: false,
                        preparation: Vec::new(),
                        cleanup: Vec::new(),
                    },
                );
                position
            });
        self.edge_work
            .get_mut(position)
            .ok_or_else(SelectedInstructionError::custody)
    }

    #[inline]
    pub(crate) fn invocation_provenance(
        &mut self,
        site: semantic_vocabulary::InvocationSite,
    ) -> SelectedInstructionProvenance {
        match site {
            semantic_vocabulary::InvocationSite::Operation(operation) => {
                SelectedInstructionProvenance::from_operation(operation)
            }
            semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
            | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
            | semantic_vocabulary::InvocationSite::Cleanup { edge, .. } => {
                SelectedInstructionProvenance::from_edge(edge)
            }
        }
    }

    #[inline]
    pub(crate) fn operation_value_provenance(
        &mut self,
        row: &EmissionRow<'_>,
        value: Option<ValueId>,
    ) -> SelectedInstructionProvenance {
        if row.work.is_empty() {
            return match value {
                Some(result_value) => {
                    SelectedInstructionProvenance::from_operation_value(row.operation, result_value)
                }
                None => SelectedInstructionProvenance::from_operation(row.operation),
            };
        }
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![row.operation],
                values: value.into_iter().collect(),
                work: row.work.to_vec(),
                ..Default::default()
            },
        )
    }

    #[inline]
    pub(crate) fn value_provenance(&mut self, value: ValueId) -> SelectedInstructionProvenance {
        value_provenance(value)
    }

    #[inline]
    pub(crate) fn settle_provenance(
        &mut self,
        mut provenance: SelectedInstructionProvenance,
    ) -> SelectedInstructionProvenance {
        if self.inlined_origins.is_none() && self.pending_provenance.is_empty() {
            self.pending_attributed_obligations = 0;
            return provenance;
        }
        attribute_inlined_obligations(
            self.source_machine,
            self.inlined_origins,
            self.current_operation_id,
            self.current_inlined_machine,
            &mut provenance,
            0,
        );
        if self.pending_provenance.is_empty() {
            self.pending_attributed_obligations = 0;
            return provenance;
        }
        attribute_pending_obligations(
            self.source_machine,
            self.inlined_origins,
            self.current_operation_id,
            self.current_inlined_machine,
            &mut self.pending_provenance,
            &mut self.pending_attributed_obligations,
        );
        self.pending_attributed_obligations = 0;
        let mut pending = std::mem::take(&mut self.pending_provenance);
        pending.merge_in_order(&provenance);
        pending
    }

    #[inline]
    pub(crate) fn resolve(
        &self,
        value: ValueId,
    ) -> Option<(
        ValueId,
        VirtualRegisterId,
        ValueDefinitionSite,
        semantic_vocabulary::ClosedScalarType,
    )> {
        self.definitions.get(value)
    }

    #[inline]
    pub(crate) fn resolve_float64(
        &self,
        value: ValueId,
    ) -> Option<(
        ValueId,
        VirtualRegisterId,
        ValueDefinitionSite,
        semantic_vocabulary::ClosedScalarType,
    )> {
        self.float64_definitions.get(value)
    }

    pub(crate) fn resolve_or_materialize_gpr(
        &mut self,
        value: ValueId,
    ) -> Result<
        Option<(
            ValueId,
            VirtualRegisterId,
            ValueDefinitionSite,
            semantic_vocabulary::ClosedScalarType,
        )>,
        SelectedInstructionError,
    > {
        if let Some(found) = self.resolve(value) {
            return Ok(Some(found));
        }
        let Some((_, f64_reg, site, scalar_type)) = self.resolve_float64(value) else {
            return Ok(None);
        };
        let (kind, key) = incoming_float_transfer(scalar_type.as_checking(), self.constraints)
            .ok_or_else(SelectedInstructionError::custody)?;
        let gpr = self.register(value, site, scalar_type)?;
        let provenance = self.value_provenance(value);
        self.emit(kind, key, &[f64_reg, gpr], provenance)?;
        Ok(Some((value, gpr, site, scalar_type)))
    }

    #[inline]
    pub(crate) fn resolve_wide(
        &self,
        value: ValueId,
    ) -> Option<(LocalStorageSlotId, semantic_vocabulary::ClosedIntegerType)> {
        self.wide_definitions
            .get(value)
            .map(|(_, slot, _, integer)| (slot, integer))
    }

    #[inline]
    pub(crate) fn is_secret_value(&self, value: ValueId) -> bool {
        self.secret_values.binary_search(&value).is_ok()
    }

    pub(crate) fn register(
        &mut self,
        value: ValueId,
        site: ValueDefinitionSite,
        scalar_type: semantic_vocabulary::ClosedScalarType,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let id = VirtualRegisterId(next_index(self.registers.len())?);
        self.registers.push(VirtualRegister {
            id,
            scalar_type: scalar_type.as_checking(),
            class: self.class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(next_index(self.instructions.len())?),
                source_value: value,
            },
            definition_site: Some(site),
            entry_fixed_view: None,
        });
        if self.is_secret_value(value) {
            self.payloads.mark_secret_register(id);
        }
        self.pending_result_origins.push(id);
        Ok(id)
    }

    pub(crate) fn emit_frame_address(
        &mut self,
        slot: FrameStorageSlotId,
        pointer: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::FrameAddress {
                slot: slot.into(),
                byte_offset: 0,
            },
            self.constraints
                .frame_address
                .ok_or_else(|| SelectedInstructionError::custody())?,
            &[pointer],
            provenance,
        )
    }

    pub(crate) fn emit_local_frame_address(
        &mut self,
        slot: LocalStorageSlotId,
        pointer: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit_frame_address(FrameStorageSlotId::Local(slot), pointer, provenance)
    }

    pub(crate) fn emit_address_offset(
        &mut self,
        byte_offset: u32,
        source_pointer: VirtualRegisterId,
        projected_pointer: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::AddressOffset { byte_offset },
            self.constraints
                .address_offset
                .ok_or_else(|| SelectedInstructionError::custody())?,
            &[source_pointer, projected_pointer],
            provenance,
        )
    }

    pub(crate) fn emit_load64(
        &mut self,
        byte_offset: u32,
        source_pointer: VirtualRegisterId,
        loaded: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::Load64 { byte_offset },
            self.constraints
                .load64
                .ok_or_else(|| SelectedInstructionError::custody())?,
            &[source_pointer, loaded],
            provenance,
        )
    }

    pub(crate) fn emit_materialize_i64(
        &mut self,
        value: semantic_vocabulary::IntegerValue,
        destination: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(value)
                    .ok_or_else(SelectedInstructionError::custody)?,
            },
            self.constraints.materialize_i64,
            &[destination],
            provenance,
        )
    }

    /// A byte read can expose any bit pattern. Materialize truth before the
    /// value reaches a call, comparison or subsequent Boolean store.
    pub(crate) fn emit_nonzero_boolean(
        &mut self,
        input: VirtualRegisterId,
        result: legalized_operations::LegalizedValueDefinition,
        provenance: SelectedInstructionProvenance,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::CompareI64Zero,
            self.constraints.compare_i64_zero,
            &[input],
            provenance,
        )?;
        let output = self.register(result.value, result.definition_site, result.scalar_type)?;
        let provenance = self.value_provenance(result.value);
        self.emit(
            SelectedInstructionKind::MaterializeBooleanNotEqual,
            self.constraints.materialize_boolean,
            &[output],
            provenance,
        )?;
        Ok(output)
    }

    pub(crate) fn emit_copy_i64(
        &mut self,
        source: VirtualRegisterId,
        destination: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::CopyI64,
            self.constraints.copy_i64,
            &[source, destination],
            provenance,
        )
    }

    pub(crate) fn emit_byte_view_address(
        &mut self,
        base: VirtualRegisterId,
        index: VirtualRegisterId,
        destination: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::ByteViewAddress,
            self.constraints.add_i64,
            &[base, index, destination],
            provenance,
        )
    }

    pub(crate) fn max_add_shifted_left(&self) -> u8 {
        match self.environment.target().architecture {
            target::Architecture::Aarch64 => 63,
            target::Architecture::X86_64 => 3,
            target::Architecture::Alpha
            | target::Architecture::Riscv64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => 0,
        }
    }

    pub(crate) fn emit_add_shifted_left_i64(
        &mut self,
        base: VirtualRegisterId,
        index: VirtualRegisterId,
        shift: u8,
        destination: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::AddShiftedLeftI64 { shift },
            self.constraints.add_i64,
            &[base, index, destination],
            provenance,
        )
    }

    pub(crate) fn emit_store64(
        &mut self,
        slot: FrameStorageSlotId,
        byte_offset: u32,
        value: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::Store64 {
                slot: slot.into(),
                byte_offset,
            },
            self.constraints
                .store64
                .ok_or_else(|| SelectedInstructionError::custody())?,
            &[value],
            provenance,
        )
    }

    pub(crate) fn emit_store(
        &mut self,
        byte_offset: u32,
        byte_size: u8,
        pointer: VirtualRegisterId,
        value: VirtualRegisterId,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        self.emit(
            SelectedInstructionKind::Store {
                byte_offset,
                byte_size,
            },
            self.constraints
                .store
                .ok_or_else(|| SelectedInstructionError::custody())?,
            &[pointer, value],
            provenance,
        )
    }

    pub(crate) fn lookup_scaled_index(
        &mut self,
        index: VirtualRegisterId,
        stride: u64,
    ) -> Option<VirtualRegisterId> {
        let block = self.open_block.map(|block| block.id);
        self.available_addresses.sync_block(block);
        self.available_addresses
            .entries
            .iter()
            .find_map(|entry| match *entry {
                BlockAddressEntry::ScaledIndex(existing_index, existing_stride, scaled)
                    if existing_index == index && existing_stride == stride =>
                {
                    Some(scaled)
                }
                BlockAddressEntry::ScaledIndex(..)
                | BlockAddressEntry::IndexedAddress(..)
                | BlockAddressEntry::ScaledAddress(..)
                | BlockAddressEntry::OffsetAddress(..) => None,
            })
    }

    pub(crate) fn record_scaled_index(
        &mut self,
        index: VirtualRegisterId,
        stride: u64,
        scaled: VirtualRegisterId,
    ) {
        let block = self.open_block.map(|block| block.id);
        if block.is_some() {
            self.available_addresses.sync_block(block);
            self.available_addresses
                .entries
                .push(BlockAddressEntry::ScaledIndex(index, stride, scaled));
        }
    }

    pub(crate) fn lookup_indexed_address(
        &mut self,
        base: VirtualRegisterId,
        scaled: VirtualRegisterId,
    ) -> Option<VirtualRegisterId> {
        let block = self.open_block.map(|block| block.id);
        self.available_addresses.sync_block(block);
        self.available_addresses
            .entries
            .iter()
            .find_map(|entry| match *entry {
                BlockAddressEntry::IndexedAddress(existing_base, existing_scaled, joined)
                    if existing_base == base && existing_scaled == scaled =>
                {
                    Some(joined)
                }
                BlockAddressEntry::ScaledIndex(..)
                | BlockAddressEntry::IndexedAddress(..)
                | BlockAddressEntry::ScaledAddress(..)
                | BlockAddressEntry::OffsetAddress(..) => None,
            })
    }

    pub(crate) fn record_indexed_address(
        &mut self,
        base: VirtualRegisterId,
        scaled: VirtualRegisterId,
        joined: VirtualRegisterId,
    ) {
        let block = self.open_block.map(|block| block.id);
        if block.is_some() {
            self.available_addresses.sync_block(block);
            self.available_addresses
                .entries
                .push(BlockAddressEntry::IndexedAddress(base, scaled, joined));
        }
    }

    pub(crate) fn lookup_scaled_address(
        &mut self,
        base: VirtualRegisterId,
        index: VirtualRegisterId,
        stride: u64,
    ) -> Option<VirtualRegisterId> {
        let block = self.open_block.map(|block| block.id);
        self.available_addresses.sync_block(block);
        self.available_addresses
            .entries
            .iter()
            .find_map(|entry| match *entry {
                BlockAddressEntry::ScaledAddress(
                    existing_base,
                    existing_index,
                    existing_stride,
                    joined,
                ) if existing_base == base
                    && existing_index == index
                    && existing_stride == stride =>
                {
                    Some(joined)
                }
                BlockAddressEntry::ScaledIndex(..)
                | BlockAddressEntry::IndexedAddress(..)
                | BlockAddressEntry::ScaledAddress(..)
                | BlockAddressEntry::OffsetAddress(..) => None,
            })
    }

    pub(crate) fn record_scaled_address(
        &mut self,
        base: VirtualRegisterId,
        index: VirtualRegisterId,
        stride: u64,
        joined: VirtualRegisterId,
    ) {
        let block = self.open_block.map(|block| block.id);
        if block.is_some() {
            self.available_addresses.sync_block(block);
            self.available_addresses
                .entries
                .push(BlockAddressEntry::ScaledAddress(
                    base, index, stride, joined,
                ));
        }
    }

    pub(crate) fn lookup_offset_address(
        &mut self,
        base: VirtualRegisterId,
        byte_offset: u32,
    ) -> Option<VirtualRegisterId> {
        let block = self.open_block.map(|block| block.id);
        self.available_addresses.sync_block(block);
        self.available_addresses
            .entries
            .iter()
            .find_map(|entry| match *entry {
                BlockAddressEntry::OffsetAddress(existing_base, existing_offset, address)
                    if existing_base == base && existing_offset == byte_offset =>
                {
                    Some(address)
                }
                BlockAddressEntry::ScaledIndex(..)
                | BlockAddressEntry::IndexedAddress(..)
                | BlockAddressEntry::ScaledAddress(..)
                | BlockAddressEntry::OffsetAddress(..) => None,
            })
    }

    pub(crate) fn record_offset_address(
        &mut self,
        base: VirtualRegisterId,
        byte_offset: u32,
        address: VirtualRegisterId,
    ) {
        let block = self.open_block.map(|block| block.id);
        if block.is_some() {
            self.available_addresses.sync_block(block);
            self.available_addresses
                .entries
                .push(BlockAddressEntry::OffsetAddress(base, byte_offset, address));
        }
    }

    pub(crate) fn emit_image(
        &mut self,
        image: selected_instructions::SelectedImageAddressReference,
        key: RegisterConstraintKey,
        operands: &[VirtualRegisterId],
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        let reference = self.payloads.push_image(image);
        self.emit(
            SelectedInstructionKind::ImageAddress { reference },
            key,
            operands,
            provenance,
        )
    }
    pub(crate) fn emit(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        operands: &[VirtualRegisterId],
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        let id = SelectedInstructionId(next_index(self.instructions.len())?);
        let provenance = self.settle_provenance(provenance);
        let (constraint, pre_interned_units) =
            if let SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } = kind {
                let record = self
                    .transport
                    .normalized_foreign_calls
                    .get(ordinal as usize)
                    .filter(|record| record.instruction == id && record.call.boundary == boundary)
                    .ok_or(SelectedInstructionError::custody())?;
                (
                std::borrow::Cow::Owned(
                    crate::instruction_selection::selection::scalar_call_abi::normalized_foreign::call_constraint(
                        &record.call,
                        self.environment,
                    )
                    .ok_or(SelectedInstructionError::custody())?,
                ),
                None,
            )
            } else if matches!(kind, SelectedInstructionKind::TailCall { .. }) {
                (
                    std::borrow::Cow::Owned(
                        selected_instructions::calls::tail_call::instantiate_constraint(
                            row(self.catalog, key)?,
                            self.environment.physical(),
                        )
                        .ok_or(SelectedInstructionError::custody())?,
                    ),
                    None,
                )
            } else if kind
                .call_target()
                .is_some_and(|target| target.indirect_code_offset().is_some())
            {
                (
                    std::borrow::Cow::Owned(
                        selected_instructions::calls::dynamic::instantiate_constraint(
                            row(self.catalog, key)?,
                            self.environment.physical(),
                        )
                        .ok_or(SelectedInstructionError::custody())?,
                    ),
                    None,
                )
            } else {
                let (constraint_row, units) =
                    crate::instruction_selection::selection::constraints::row_with_units(
                        self.catalog,
                        key,
                    )?;
                (std::borrow::Cow::Borrowed(constraint_row), Some(units))
            };
        let owner_operands;
        let (constraint, pre_interned_units, operands) =
            if self.transport.calls.last().is_some_and(|record| {
                record.instruction == id && record.call.suspension_crossing.is_some()
            }) && kind.call_target().is_some()
            {
                use selected_instructions::calls::private_inputs;
                let physical = self.environment.physical();
                let view = private_inputs::execution_owner(physical)
                    .ok_or_else(SelectedInstructionError::custody)?;
                let preserved = register_environment::selected_abi_preservation(self.environment)
                    .map_err(|_| SelectedInstructionError::custody())?;
                if !view
                    .units
                    .iter()
                    .all(|unit| preserved.convention.callee_saved.contains(unit))
                {
                    return Err(SelectedInstructionError::custody());
                }
                let slot = constraint
                    .operands
                    .iter()
                    .take_while(|operand| operand.access == RegisterOperandAccess::Use)
                    .count();
                let constraint = private_inputs::add(&constraint, view, physical)
                    .ok_or_else(SelectedInstructionError::custody)?;
                let owner = match self.activation_owner {
                    Some(owner) => owner,
                    None => {
                        let owner = VirtualRegisterId(next_index(self.registers.len())?);
                        self.registers.push(VirtualRegister {
                            id: owner,
                            scalar_type: private_inputs::owner_pointer_type(view)
                                .ok_or_else(SelectedInstructionError::custody)?,
                            class: view.class,
                            origin: VirtualRegisterOrigin::ActivationOwner,
                            definition_site: None,
                            entry_fixed_view: Some(view.id),
                        });
                        self.activation_owner = Some(owner);
                        owner
                    }
                };
                let (before, after) = operands
                    .split_at_checked(slot)
                    .ok_or_else(SelectedInstructionError::custody)?;
                owner_operands = before
                    .iter()
                    .copied()
                    .chain([owner])
                    .chain(after.iter().copied())
                    .collect::<Vec<_>>();
                (
                    std::borrow::Cow::Owned(constraint),
                    None,
                    owner_operands.as_slice(),
                )
            } else {
                (constraint, pre_interned_units, operands)
            };
        if constraint.key != key {
            return Err(SelectedInstructionError::custody());
        }
        let store_operands;
        let operands = if matches!(kind, SelectedInstructionKind::Store64 { .. }) {
            store_operands = crate::instruction_selection::selection::constraints::store_registers(
                id,
                operands,
                &constraint,
                &mut self.registers,
            )?;
            store_operands.as_slice()
        } else {
            operands
        };
        let instruction = match pre_interned_units {
            Some(units) => {
                crate::instruction_selection::selection::constraints::instruction_from_row_with_units(
                    id,
                    kind,
                    operands,
                    provenance,
                    &constraint,
                    units,
                )?
            }
            None => crate::instruction_selection::selection::constraints::instruction_from_row(
                id,
                kind,
                operands,
                provenance,
                &constraint,
            )?,
        };
        for operand in &instruction.operands {
            if !matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                continue;
            }
            // A register's origin names the instruction that defines it;
            // later passes delete a register whose origin instruction they
            // delete. Transport registers are often allocated before the
            // instructions that compute them, so bind them to their first
            // definition here instead of to the next instruction at allocation.
            match &mut self.registers[operand.virtual_register.0 as usize].origin {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: definition,
                    ..
                } => *definition = id,
                VirtualRegisterOrigin::AbiTransport {
                    instruction: definition,
                    ..
                }
                | VirtualRegisterOrigin::StructuralObservation {
                    instruction: definition,
                    ..
                } => {
                    let defined_earlier =
                        self.instructions
                            .get(definition.0 as usize)
                            .is_some_and(|earlier| {
                                earlier.operands.iter().any(|earlier_operand| {
                                    earlier_operand.virtual_register == operand.virtual_register
                                        && matches!(
                                            earlier_operand.access,
                                            RegisterOperandAccess::Def
                                                | RegisterOperandAccess::UseDef
                                        )
                                })
                            });
                    if !defined_earlier {
                        *definition = id;
                    }
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
                | VirtualRegisterOrigin::InstructionResult { .. } => {}
            }
            if self.pending_result_origins.is_empty() {
                continue;
            }
            let position = if self.pending_result_origins.last() == Some(&operand.virtual_register)
            {
                self.pending_result_origins.len() - 1
            } else {
                let Some(position) = self
                    .pending_result_origins
                    .iter()
                    .position(|register| *register == operand.virtual_register)
                else {
                    continue;
                };
                position
            };
            let register = &mut self.registers[operand.virtual_register.0 as usize];
            let VirtualRegisterOrigin::InstructionResult {
                instruction: definition,
                ..
            } = &mut register.origin
            else {
                return Err(SelectedInstructionError::custody());
            };
            *definition = id;
            self.pending_result_origins.swap_remove(position);
        }
        if kind.call_target().is_some()
            || matches!(
                kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
                    | SelectedInstructionKind::AtomicFence
            )
        {
            self.available_addresses.clear();
        }
        self.instructions.push(instruction);
        Ok(())
    }

    /// The target's register constraints for a binary word operation.
    pub(crate) fn word_binary_constraint(
        &self,
        kind: SelectedInstructionKind,
    ) -> Result<RegisterConstraintKey, SelectedInstructionError> {
        use SelectedInstructionKind as Kind;
        let keys = self.constraints;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        let key = match kind {
            Kind::WrappingAddI64 => keys.add_i64,
            Kind::WrappingMultiplyI64 => keys.multiply_i64,
            Kind::WrappingSubtractI64
            | Kind::BitwiseAndI64
            | Kind::BitwiseOrI64
            | Kind::BitwiseXorI64 => keys.subtract_i64,
            Kind::WrappingShiftLeftI64
            | Kind::WrappingShiftRightI64
            | Kind::WrappingShiftRightU64 => keys.shift_i64,
            Kind::Bmi2WrappingShiftI64 { .. } | Kind::Bmi2ExactShiftI64 { .. } => keys.add_i64,
            _ => {
                return Err(SelectedInstructionError::custody_because(
                    "expected a binary word operation",
                ));
            }
        };
        Ok(key)
    }

    // Copies any non-scratch `Use` operand that carries a fixed physical-register
    // constraint (e.g. x86-64 shift counts in RCX or MUL inputs in RAX) into a
    // short-lived copy before emission so the constraint does not pin the
    // original value across the rest of its live range.
    pub(crate) fn emit_integer(
        &mut self,
        kind: SelectedInstructionKind,
        key: register_model::RegisterConstraintKey,
        operands: &[VirtualRegisterId],
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), SelectedInstructionError> {
        let mut pinned_inline = [0usize; 4];
        let mut pinned_len = 0usize;
        let mut pinned_overflow = Vec::new();
        for operand in &row(self.catalog, key)?.operands {
            if operand.access == RegisterOperandAccess::Use && operand.fixed_view.is_some() {
                let position = usize::from(operand.operand);
                if pinned_overflow.is_empty() && pinned_len < pinned_inline.len() {
                    pinned_inline[pinned_len] = position;
                    pinned_len += 1;
                } else {
                    if pinned_overflow.is_empty() {
                        pinned_overflow.extend_from_slice(&pinned_inline[..pinned_len]);
                    }
                    pinned_overflow.push(position);
                }
            }
        }
        if pinned_len == 0 && pinned_overflow.is_empty() {
            return self.emit(kind, key, operands, provenance);
        }
        let pinned = if pinned_overflow.is_empty() {
            &pinned_inline[..pinned_len]
        } else {
            &pinned_overflow
        };
        let mut observed_inline = [VirtualRegisterId(0); 4];
        let mut observed_overflow = Vec::new();
        let observed: &mut [VirtualRegisterId] = if operands.len() <= observed_inline.len() {
            observed_inline[..operands.len()].copy_from_slice(operands);
            &mut observed_inline[..operands.len()]
        } else {
            observed_overflow.extend_from_slice(operands);
            &mut observed_overflow
        };
        for &position in pinned {
            let input = *observed
                .get(position)
                .ok_or_else(SelectedInstructionError::custody)?;
            let register = self
                .registers
                .get(input.0 as usize)
                .ok_or_else(SelectedInstructionError::custody)?;
            let value = match register.origin {
                VirtualRegisterOrigin::InstructionScratch { .. } => continue,
                VirtualRegisterOrigin::EntryParameter { source_value, .. }
                | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                | VirtualRegisterOrigin::InstructionResult { source_value, .. } => source_value,
                VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::AbiTransport { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. } => {
                    let scalar_type = register.scalar_type;
                    let class = register.class;
                    let copy_id = SelectedInstructionId(
                        self.instructions
                            .len()
                            .try_into()
                            .map_err(|_| SelectedInstructionError::custody())?,
                    );
                    let output = VirtualRegisterId(
                        self.registers
                            .len()
                            .try_into()
                            .map_err(|_| SelectedInstructionError::custody())?,
                    );
                    self.registers.push(VirtualRegister {
                        id: output,
                        scalar_type,
                        class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: copy_id,
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    self.emit(
                        SelectedInstructionKind::CopyI64,
                        self.constraints.copy_i64,
                        &[input, output],
                        provenance.clone(),
                    )?;
                    observed[position] = output;
                    continue;
                }
                VirtualRegisterOrigin::ActivationOwner => {
                    return Err(SelectedInstructionError::custody());
                }
            };
            let site = register
                .definition_site
                .ok_or_else(SelectedInstructionError::custody)?;
            // Registers record the checking form of the closed type they were created with.
            let scalar_type = semantic_vocabulary::ClosedScalarType::try_from(register.scalar_type)
                .map_err(|_| SelectedInstructionError::custody())?;
            observed[position] = self.copy(input, value, site, scalar_type)?;
        }
        self.emit(kind, key, observed, provenance)
    }

    pub(crate) fn copy(
        &mut self,
        input: VirtualRegisterId,
        value: ValueId,
        site: ValueDefinitionSite,
        scalar_type: semantic_vocabulary::ClosedScalarType,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let output = self.register(value, site, scalar_type)?;
        let provenance = self.value_provenance(value);
        self.emit(
            SelectedInstructionKind::CopyI64,
            self.constraints.copy_i64,
            &[input, output],
            provenance,
        )?;
        Ok(output)
    }
}

fn attribute_pending_obligations(
    source_machine: semantic_vocabulary::MachineId,
    inlined_origins: Option<&operation_operands::place_facts::InlinedProvenanceOrigins>,
    current_operation_id: Option<semantic_vocabulary::OperationId>,
    origin_machine: Option<semantic_vocabulary::MachineId>,
    provenance: &mut selected_instructions::SelectedInstructionProvenance,
    attributed_prefix: &mut usize,
) {
    let start_index = (*attributed_prefix).min(provenance.obligations_slice().len());
    attribute_inlined_obligations(
        source_machine,
        inlined_origins,
        current_operation_id,
        origin_machine,
        provenance,
        start_index,
    );
    *attributed_prefix = provenance.obligations_slice().len();
}

fn attribute_inlined_obligations(
    source_machine: semantic_vocabulary::MachineId,
    inlined_origins: Option<&operation_operands::place_facts::InlinedProvenanceOrigins>,
    current_operation_id: Option<semantic_vocabulary::OperationId>,
    origin_machine: Option<semantic_vocabulary::MachineId>,
    provenance: &mut selected_instructions::SelectedInstructionProvenance,
    start_index: usize,
) {
    if start_index >= provenance.obligations_slice().len() {
        return;
    }
    if let (Some(origins), Some(operation_id)) = (inlined_origins, current_operation_id)
        && !origins.obligations().is_empty()
    {
        let trailing = provenance.split_obligations(start_index);
        for obligation in trailing {
            let (resolved_machine, _, resolved_obligation) =
                origins.resolve_obligation(source_machine, operation_id, obligation);
            if resolved_machine == source_machine {
                if !provenance
                    .obligations_slice()
                    .contains(&resolved_obligation)
                {
                    provenance.extend_obligations([resolved_obligation]);
                }
            } else {
                provenance.push_inlined_obligation(resolved_machine, resolved_obligation);
            }
        }
        return;
    }
    let resolved_edge_machine = if current_operation_id.is_none()
        && let Some(origins) = inlined_origins
        && let Some((&first_edge, rest_edges)) = provenance.edges_slice().split_first()
    {
        let (first_machine, _) = origins.resolve_edge(source_machine, first_edge);
        rest_edges
            .iter()
            .all(|&edge| origins.resolve_edge(source_machine, edge).0 == first_machine)
            .then_some((first_machine != source_machine).then_some(first_machine))
    } else {
        None
    };
    let Some(origin_machine) = resolved_edge_machine.unwrap_or(origin_machine) else {
        return;
    };
    let trailing = provenance.split_obligations(start_index);
    for obligation in trailing {
        provenance.push_inlined_obligation(origin_machine, obligation);
    }
}

#[cfg(test)]
mod provenance_tests {
    use super::{attribute_inlined_obligations, attribute_pending_obligations};
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use operation_operands::place_facts::{
        InlinedObligationOrigin, InlinedOperationOrigin, InlinedProvenanceOrigins,
    };
    use selected_instructions::{SelectedInstructionProvenance, SelectedInstructionProvenanceData};
    use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId, ValueId};

    #[test]
    fn attribute_inlined_obligations_resolves_spliced_obligation_origins() {
        let caller_machine = MachineId::new(3).unwrap();
        let callee_machine = MachineId::new(5).unwrap();
        let outer_machine = MachineId::new(7).unwrap();
        let materialized_copy_op = OperationId::new(101).unwrap();
        let inlined_callee_op = OperationId::new(102).unwrap();
        let caller_call_op = OperationId::new(10).unwrap();
        let callee_source_op = OperationId::new(20).unwrap();
        let synthetic_caller_obl = ObligationId::new(1_000_000_001).unwrap();
        let synthetic_outer_obl = ObligationId::new(1_000_000_002).unwrap();
        let real_caller_obl = ObligationId::new(41).unwrap();
        let real_callee_obl = ObligationId::new(42).unwrap();
        let real_outer_obl = ObligationId::new(43).unwrap();

        let mut origins = InlinedProvenanceOrigins::from_parts(
            vec![
                InlinedOperationOrigin {
                    operation: materialized_copy_op,
                    origin_machine: caller_machine,
                    origin_operation: caller_call_op,
                },
                InlinedOperationOrigin {
                    operation: inlined_callee_op,
                    origin_machine: callee_machine,
                    origin_operation: callee_source_op,
                },
            ],
            Vec::new(),
            Vec::new(),
            vec![
                InlinedObligationOrigin {
                    operation: materialized_copy_op,
                    obligation: synthetic_caller_obl,
                    origin_machine: caller_machine,
                    origin_operation: caller_call_op,
                    origin_obligation: real_caller_obl,
                },
                InlinedObligationOrigin {
                    operation: inlined_callee_op,
                    obligation: synthetic_outer_obl,
                    origin_machine: outer_machine,
                    origin_operation: caller_call_op,
                    origin_obligation: real_outer_obl,
                },
            ],
        );
        origins.sort_and_dedup();

        // Synthesized caller copy rewrites synthetic obligation back to the caller's sealed ID.
        let mut copy_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![materialized_copy_op],
                obligations: vec![synthetic_caller_obl],
                ..Default::default()
            });
        attribute_inlined_obligations(
            caller_machine,
            Some(&origins),
            Some(materialized_copy_op),
            None,
            &mut copy_prov,
            0,
        );
        assert_eq!(copy_prov.obligations_slice(), vec![real_caller_obl]);
        assert!(copy_prov.inlined_obligations().is_empty());

        // Inlined callee op attributes both a nested spliced obligation and a native callee obligation.
        let mut callee_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![inlined_callee_op],
                obligations: vec![synthetic_outer_obl, real_callee_obl],
                ..Default::default()
            });
        attribute_inlined_obligations(
            caller_machine,
            Some(&origins),
            Some(inlined_callee_op),
            Some(callee_machine),
            &mut callee_prov,
            0,
        );
        assert!(callee_prov.obligations_slice().is_empty());
        assert_eq!(
            callee_prov.inlined_obligations(),
            &[
                (outer_machine, real_outer_obl),
                (callee_machine, real_callee_obl),
            ]
        );

        // Already-attributed caller pending obligations are not re-attributed by a later callee op.
        let mut pending =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![materialized_copy_op],
                obligations: vec![synthetic_caller_obl],
                ..Default::default()
            });
        let mut attributed_prefix = 0usize;
        attribute_pending_obligations(
            caller_machine,
            Some(&origins),
            Some(materialized_copy_op),
            None,
            &mut pending,
            &mut attributed_prefix,
        );
        assert_eq!(pending.obligations_slice(), vec![real_caller_obl]);
        assert_eq!(attributed_prefix, 1);

        attribute_pending_obligations(
            caller_machine,
            Some(&origins),
            Some(inlined_callee_op),
            Some(callee_machine),
            &mut pending,
            &mut attributed_prefix,
        );
        assert_eq!(pending.obligations_slice(), vec![real_caller_obl]);
        assert!(pending.inlined_obligations().is_empty());

        // Terminator edges merged from an inlined callee into a caller block carry
        // the callee's EdgeId even when `current_operation_id` and `origin_machine`
        // are `None`; attribute their obligations via `resolve_edge`.
        let merged_edge = EdgeId::new(41).unwrap();
        let origin_edge = EdgeId::new(2).unwrap();
        let mut edge_origins = InlinedProvenanceOrigins::from_parts(
            Vec::new(),
            vec![operation_operands::place_facts::InlinedEdgeOrigin {
                edge: merged_edge,
                origin_machine: callee_machine,
                origin_edge,
            }],
            Vec::new(),
            Vec::new(),
        );
        edge_origins.sort_and_dedup();
        let mut edge_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                edges: vec![merged_edge],
                obligations: vec![real_callee_obl],
                ..Default::default()
            });
        attribute_inlined_obligations(
            caller_machine,
            Some(&edge_origins),
            None,
            None,
            &mut edge_prov,
            0,
        );
        assert!(edge_prov.obligations_slice().is_empty());
        assert_eq!(
            edge_prov.inlined_obligations(),
            &[(callee_machine, real_callee_obl)]
        );
    }

    #[test]
    fn merge_selected_provenance_preserves_inlined_metadata_and_coalesces_work() {
        let operation = OperationId::new(1).unwrap();
        let value = ValueId::new(2).unwrap();
        let edge = EdgeId::new(3).unwrap();
        let obl_a = ObligationId::new(4).unwrap();
        let obl_b = ObligationId::new(5).unwrap();
        let machine = MachineId::new(9).unwrap();

        let mut pending =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![operation],
                values: vec![value],
                edges: vec![edge],
                obligations: vec![obl_a],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(operation),
                    units: 2,
                }],
            });
        let mut incoming =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![operation],
                values: vec![value],
                edges: vec![edge],
                obligations: vec![obl_a],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(operation),
                    units: 3,
                }],
            });
        incoming.set_inlined_machine(machine);
        incoming.push_inlined_obligation(machine, obl_b);

        pending.merge_in_order(&incoming);
        assert_eq!(pending.operations_slice(), vec![operation]);
        assert_eq!(pending.values_slice(), vec![value]);
        assert_eq!(pending.edges_slice(), vec![edge]);
        assert_eq!(pending.obligations_slice(), vec![obl_a]);
        assert_eq!(pending.inlined_machine(), Some(machine));
        assert_eq!(pending.inlined_obligations(), &[(machine, obl_b)]);
        assert_eq!(
            pending.work_slice(),
            vec![WorkSettlement {
                site: PsiProvenance::Operation(operation),
                units: 5,
            }]
        );
        assert!(pending.work_settles_only_claimed_sites());
    }
}
