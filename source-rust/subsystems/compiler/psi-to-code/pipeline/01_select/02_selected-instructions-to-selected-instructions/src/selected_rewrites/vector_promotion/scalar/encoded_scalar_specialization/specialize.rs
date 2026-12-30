// Whole-module constant-codec specialization and native load/store lowering.

use super::analysis::*;
use super::interprocedural::*;
use super::*;

#[derive(Default)]
pub(crate) struct EncodedScalarAnalyzeScratch {
    inner: AnalyzeScratch,
}

pub(crate) struct EncodedScalarObservation {
    analysis: FuncAnalysis,
    taken_indices: Vec<usize>,
    take_all: bool,
}

impl EncodedScalarObservation {
    pub(crate) fn empty() -> Self {
        Self {
            analysis: FuncAnalysis::default(),
            taken_indices: Vec::new(),
            take_all: false,
        }
    }

    pub(crate) fn has_encoded_scalar(&self) -> bool {
        self.analysis.has_encoded_scalar
    }

    pub(crate) fn direct_local_passed_callees(&self, out: &mut Vec<usize>) {
        if !self.analysis.has_encoded_scalar {
            return;
        }
        for (_, calls) in self.analysis.local_passed_to_call.iter() {
            for &(callee_idx, _) in calls {
                out.push(callee_idx);
            }
        }
    }

    pub(crate) fn direct_param_forwarded_callees(&self, out: &mut Vec<usize>) {
        for (_, calls) in self.analysis.param_forwarded.iter() {
            for &(callee_idx, _) in calls {
                out.push(callee_idx);
            }
        }
    }
}

pub(crate) struct EncodedScalarPlan {
    analyses: Vec<FuncAnalysis>,
    externally_callable: Vec<bool>,
    local_safe: FunctionSetBuckets<LocalStorageSlotId>,
    param_mutated_at_8: FunctionSetBuckets<ParamPtrNode>,
    lattices: InterproceduralCodecLattices,
}

pub(crate) fn observe_encoded_scalar_function(
    function: &SelectedFunction,
    ordered_machines: &[MachineId],
    scratch: &mut EncodedScalarAnalyzeScratch,
) -> EncodedScalarObservation {
    let function_count = ordered_machines.len();
    // Streaming selection already orders functions by machine. Resolve just
    // this caller's targets without copying the roster for every function.
    let analysis = analyze_function_with_scratch(
        function,
        |machine| ordered_machines.binary_search(&machine).ok(),
        &mut scratch.inner,
    );
    let mut taken_indices = Vec::new();
    let mut take_all = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::ImageAddress { reference }
                    if let Some(
                        selected_instructions::SelectedImageAddressReference::PrivateFunction {
                            identity,
                        },
                    ) = function.payloads.image(reference) =>
                {
                    if let Some(placement_index) = identity.callback_thunk_placement_index()
                        && placement_index < function_count
                    {
                        taken_indices.push(placement_index);
                    } else {
                        take_all = true;
                    }
                }
                SelectedInstructionKind::ImageAddress { reference }
                    if let Some(
                        selected_instructions::SelectedImageAddressReference::NativeCodeLayout {
                            machine,
                        },
                    ) = function.payloads.image(reference) =>
                {
                    if let Ok(function_index) = ordered_machines.binary_search(&machine) {
                        taken_indices.push(function_index);
                    }
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
                | selected_instructions::selected_instruction_family!(packed_shifts)
                | selected_instructions::selected_instruction_family!(packed_width_changes)
                | selected_instructions::selected_instruction_family!(packed_permutation)
                | selected_instructions::selected_instruction_family!(packed_bitwise)
                | selected_instructions::selected_instruction_family!(packed_register)
                | selected_instructions::selected_instruction_family!(scalar_float)
                | selected_instructions::selected_instruction_family!(system)
                | selected_instructions::selected_instruction_family!(byte_sequence)
                | selected_instructions::selected_instruction_family!(frame_access)
                | selected_instructions::selected_instruction_family!(memory)
                | selected_instructions::selected_instruction_family!(branch)
                | selected_instructions::selected_instruction_family!(call_return)
                | selected_instructions::selected_instruction_family!(comparison)
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
            }
        }
    }
    EncodedScalarObservation {
        analysis,
        taken_indices,
        take_all,
    }
}

pub(crate) fn solve_encoded_scalar_plan(
    observations: Vec<EncodedScalarObservation>,
    ordered_machines: &[MachineId],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> Option<EncodedScalarPlan> {
    if !observations.iter().any(|obs| obs.has_encoded_scalar()) {
        return None;
    }
    let mat_row = environment.constraint(keys.materialize_i64)?;
    if mat_row.operands.len() != 1
        || mat_row.operands[0].class != gpr64_class
        || mat_row.operands[0].fixed_view.is_some()
        || mat_row.operands[0].tied_to.is_some()
        || !mat_row.implicit_uses.is_empty()
        || !mat_row.implicit_defs.is_empty()
        || !mat_row.clobbers.is_empty()
    {
        return None;
    }
    let function_count = ordered_machines.len();
    let mut has_internal_caller = vec![false; function_count];
    let mut address_taken = vec![false; function_count];
    let mut analyses = Vec::with_capacity(function_count);
    for EncodedScalarObservation {
        analysis,
        taken_indices,
        take_all,
    } in observations
    {
        for call in &analysis.direct_calls {
            has_internal_caller[call.callee_idx] = true;
        }
        for &callee_idx in &analysis.untracked_direct_callees {
            address_taken[callee_idx] = true;
        }
        if take_all {
            address_taken.fill(true);
        } else {
            for callee_index in taken_indices {
                address_taken[callee_index] = true;
            }
        }
        analyses.push(analysis);
    }
    let mut externally_callable = vec![false; function_count];
    if let Some(contract_table) = contracts
        && let Some(execution) = contract_table.execution()
    {
        let reach = execution.callable_invocations();
        for &machine_id in &reach.roots {
            if let Ok(function_index) = ordered_machines.binary_search(&machine_id) {
                externally_callable[function_index] = true;
            }
        }
        for &(entry, _) in execution.entry_callable_invocations() {
            if let Ok(function_index) = ordered_machines.binary_search(&entry) {
                externally_callable[function_index] = true;
            }
        }
        if let Ok(function_index) = ordered_machines.binary_search(&execution.roots().entry) {
            externally_callable[function_index] = true;
        }
        for reached in &reach.invocations {
            if !reached.targets_are_resolved() {
                externally_callable.fill(true);
                break;
            }
            if !matches!(
                reached.target,
                terminal_psi::execution::callable_reach::ReachedCallableTarget::Declaration(_)
            ) {
                for &machine_id in &reached.selected_machines {
                    if let Ok(function_index) = ordered_machines.binary_search(&machine_id) {
                        externally_callable[function_index] = true;
                    }
                }
            }
        }
        for (function_index, &machine) in ordered_machines.iter().enumerate() {
            let is_hw_entry = contract_table.function_abi(machine).is_some_and(|abi| {
                abi.assembly_verbatim
                    || abi.assembly_hardware_entry.is_some()
                    || abi.assembly_return.is_some()
            });
            if !has_internal_caller[function_index] || address_taken[function_index] || is_hw_entry
            {
                externally_callable[function_index] = true;
            }
        }
    } else {
        externally_callable.fill(true);
    }

    let has_any_mutated_param = analyses
        .iter()
        .any(|analysis| !analysis.param_mutated_at_8.is_empty());
    let mut param_mutated_at_8: FunctionSetBuckets<ParamPtrNode> =
        FunctionSetBuckets::new(if has_any_mutated_param {
            function_count
        } else {
            0
        });
    if has_any_mutated_param {
        for (fn_idx, analysis) in analyses.iter().enumerate() {
            for &node in analysis.param_mutated_at_8.iter() {
                param_mutated_at_8.insert(fn_idx, node);
            }
        }
        let mut forwarded_param_edges: Vec<(usize, ParamPtrNode, usize, ParamPtrNode)> = Vec::new();
        for (caller_index, analysis) in analyses.iter().enumerate() {
            for (&caller_node, targets) in analysis.param_forwarded.iter() {
                for &(callee_index, callee_node) in targets {
                    forwarded_param_edges.push((
                        caller_index,
                        caller_node,
                        callee_index,
                        callee_node,
                    ));
                }
            }
        }
        if !forwarded_param_edges.is_empty() {
            propagate_param_mutated_worklist(&mut forwarded_param_edges, &mut param_mutated_at_8);
        }
    }

    let mut local_safe: FunctionSetBuckets<LocalStorageSlotId> =
        FunctionSetBuckets::new(function_count);
    for (fn_idx, analysis) in analyses.iter().enumerate() {
        for (slot, _) in analysis.local_qwords.keys() {
            if analysis.local_escaped_mutably.contains(&slot) {
                continue;
            }
            let mutated_by_callee = has_any_mutated_param
                && analysis
                    .local_passed_to_call
                    .get(&slot)
                    .is_some_and(|calls| {
                        calls.iter().any(|&(callee_idx, callee_node)| {
                            param_mutated_at_8.contains(callee_idx, callee_node)
                        })
                    });
            if !mutated_by_callee {
                local_safe.insert(fn_idx, slot);
            }
        }
    }

    let lattices = if externally_callable.iter().all(|&is_ext| is_ext) {
        InterproceduralCodecLattices::new(0, false)
    } else {
        propagate_interprocedural_const_lattices(
            &analyses,
            &externally_callable,
            &local_safe,
            &param_mutated_at_8,
            MAX_INTERPROCEDURAL_WORKLIST_POPS,
        )
    };

    Some(EncodedScalarPlan {
        analyses,
        externally_callable,
        local_safe,
        param_mutated_at_8,
        lattices,
    })
}

impl EncodedScalarPlan {
    pub(crate) fn specialize_function(
        &self,
        f_idx: usize,
        function: &mut SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
        gpr64_class: RegisterClassId,
    ) -> bool {
        if !self.analyses[f_idx].has_encoded_scalar {
            return false;
        }
        let Some(mat_row) = environment.constraint(keys.materialize_i64) else {
            return false;
        };
        let mut next_inst_id = function
            .blocks
            .iter()
            .flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .map(|instruction| instruction.id.0)
                    .chain(std::iter::once(
                        terminator_instruction(&block.terminator).id.0,
                    ))
            })
            .max()
            .map_or(0, |max_id| max_id.saturating_add(1));
        let mut next_vreg_id = function
            .virtual_registers
            .iter()
            .map(|register| register.id.0)
            .max()
            .map_or(0, |max_id| max_id.saturating_add(1));
        let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
        let mut added_vregs: Vec<VirtualRegister> = Vec::new();

        for block in &mut function.blocks {
            if has_settlements && settled_blocks.contains(block.id.0) {
                continue;
            }
            let needs_rewrite = block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                )
            });
            if !needs_rewrite {
                continue;
            }
            let old = std::mem::take(&mut block.instructions);
            let mut out = Vec::with_capacity(old.len() + 4);
            for mut inst in old {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                ) && inst.operands.len() == 6
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.operands[1].class == gpr64_class
                    && !inst.operands[1].early_clobber
                    && !inst
                        .operands
                        .iter()
                        .any(|operand| operand.fixed_view.is_some() || operand.tied_to.is_some())
                {
                    let codec_vreg = inst.operands[1].virtual_register;
                    if !self.analyses[f_idx].const_gpr.contains_key(&codec_vreg)
                        && let Some(&source) = self.analyses[f_idx].vreg_qword.get(&codec_vreg)
                        && let Some(codec) = resolve_qword(
                            &self.analyses,
                            &self.externally_callable,
                            &self.local_safe,
                            &self.param_mutated_at_8,
                            &self.lattices,
                            f_idx,
                            source,
                            4,
                        )
                        .as_const()
                        && decode_native_scalar_codec(codec).is_some()
                    {
                        let mat_id = SelectedInstructionId(next_inst_id);
                        next_inst_id = next_inst_id.saturating_add(1);
                        let const_vreg = VirtualRegisterId(next_vreg_id);
                        next_vreg_id = next_vreg_id.saturating_add(1);
                        added_vregs.push(VirtualRegister {
                            id: const_vreg,
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 64)
                                    .expect("u64 integer type"),
                            ),
                            class: gpr64_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: mat_id,
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: mat_id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: selected_instructions::SelectedInt64Immediate::from_integer_value(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                                    codec,
                                ))).expect("selected immediate fits 64 bits"),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(mat_row, &[const_vreg]).into(),
                            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                            clobbers: (mat_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        inst.operands[1].virtual_register = const_vreg;
                    }
                }
                out.push(inst);
            }
            block.instructions = out;
        }
        function.virtual_registers.extend(added_vregs);
        lower_constant_codec_encoded_scalars(function, environment, keys, gpr64_class);
        true
    }
}

/// Decodes a canonical `ScalarStorageCodec` word whose runtime byte-loop
/// lowering (`scalar_encoding::load_plan` / `store_plan`) is exact-equivalent
/// to a single native 1-, 2-, 4-, or 8-byte little-endian load or store.
///
/// Returns `(byte_size, sign_extend_on_load)` and fails closed (`None`) on
/// malformed codec words or non-power-of-two widths (3, 5, 6, 7 bytes).
pub(super) const fn decode_native_scalar_codec(codec_word: u64) -> Option<(u8, bool)> {
    match codec_word {
        // Unsigned fixed integers (1, 2, 4, 8 bytes).
        1 | 2 | 4 | 8 => Some((codec_word as u8, false)),
        // Signed fixed integers (1, 2, 4, 8 bytes); only sub-64-bit loads sign-extend.
        257 | 258 | 260 | 264 => {
            let byte_size = (codec_word - 256) as u8;
            Some((byte_size, byte_size < 8))
        }
        // IEEE binary32 (`516`) and 32-bit addresses (`2052`).
        516 | 2052 => Some((4, false)),
        // IEEE binary64 (`520`) and 64-bit addresses (`2056`).
        520 | 2056 => Some((8, false)),
        // Canonical 8-bit boolean (`ScalarStorageCodec::Boolean`).
        1025 => Some((1, false)),
        // Non-byte boolean bit widths (`(bits << 12) | 1024 | bytes`, `bits in 1..=64`, `bits != 8`).
        word if (word & 0xf00) == 1024 => {
            let bit_width = word >> 12;
            let byte_size = (word & 0xff) as u8;
            let expected_bytes = bit_width.div_ceil(8) as u8;
            if bit_width >= 1
                && bit_width <= 64
                && bit_width != 8
                && byte_size == expected_bytes
                && matches!(byte_size, 1 | 2 | 4 | 8)
            {
                Some((byte_size, false))
            } else {
                None
            }
        }
        // Canonical callable handle (`(contract_id << 12) | 3080`, nonzero `contract_id`).
        word if (word & 0xfff) == 3080 && (word >> 12) != 0 => Some((8, false)),
        _ => None,
    }
}

/// Whole-module constant-codec specialization for `LoadEncodedScalar` / `StoreEncodedScalar`.
///
/// Proves when the `codec` operand of an encoded scalar load/store is a uniform constant
/// (either via an immutable local descriptor slot across blocks or across all direct callers
/// of an internal function) and materializes that constant right before the instruction so
/// `block_promotion` folds it into a direct `Load{8,16,32,64}` / `Store` instruction.
#[cfg(test)]
pub(in crate::selected_rewrites::vector_promotion) fn specialize_encoded_scalar_codecs(
    functions: &mut [SelectedFunction],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) {
    let function_count = functions.len();
    let has_encoded_scalar = |function: &SelectedFunction| {
        function.blocks.iter().any(|block| {
            block.instructions.iter().any(|instruction| {
                matches!(
                    instruction.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                )
            })
        })
    };
    let any_encoded_scalar = functions.iter().any(has_encoded_scalar);
    if !any_encoded_scalar {
        return;
    }
    let Some(mat_row) = environment.constraint(keys.materialize_i64) else {
        return;
    };
    if mat_row.operands.len() != 1
        || mat_row.operands[0].class != gpr64_class
        || mat_row.operands[0].fixed_view.is_some()
        || mat_row.operands[0].tied_to.is_some()
        || !mat_row.implicit_uses.is_empty()
        || !mat_row.implicit_defs.is_empty()
        || !mat_row.clobbers.is_empty()
    {
        return;
    }

    let machine_to_index: FlatMap<MachineId, usize> = functions
        .iter()
        .enumerate()
        .map(|(function_index, function)| (function.machine, function_index))
        .collect();

    // Each summary reads the unchanged program. Keep the input order for
    // the caller lattice and its bounded worklist.
    let analyze = |scratch: &mut AnalyzeScratch, function: &SelectedFunction| {
        let analysis = analyze_function_with_scratch(
            function,
            |machine| machine_to_index.get(&machine).copied(),
            scratch,
        );
        let mut taken_indices = Vec::new();
        let mut take_all = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                match inst.kind {
                SelectedInstructionKind::ImageAddress {reference} if let Some(selected_instructions::SelectedImageAddressReference::PrivateFunction { identity }) = function.payloads.image(reference) => {
                        if let Some(placement_index) = identity.callback_thunk_placement_index()
                            && placement_index < function_count
                        {
                            taken_indices.push(placement_index);
                        } else {
                            take_all = true;
                        }
                    }
                SelectedInstructionKind::ImageAddress {reference} if let Some(selected_instructions::SelectedImageAddressReference::NativeCodeLayout { machine }) = function.payloads.image(reference) => {
                        if let Some(&function_index) = machine_to_index.get(&machine) {
                            taken_indices.push(function_index);
                        }
                    }
                    SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
                }
            }
        }
        (analysis, taken_indices, take_all)
    };
    let mut scratch = AnalyzeScratch::default();
    let analyzed: Vec<(FuncAnalysis, Vec<usize>, bool)> = functions
        .iter()
        .map(|function| analyze(&mut scratch, function))
        .collect();

    // 1. Determine which functions may be called externally / indirectly.
    let mut has_internal_caller = vec![false; function_count];
    let mut address_taken = vec![false; function_count];
    let mut analyses = Vec::with_capacity(function_count);
    for (analysis, taken_indices, take_all) in analyzed {
        for call in &analysis.direct_calls {
            has_internal_caller[call.callee_idx] = true;
        }
        for &callee_idx in &analysis.untracked_direct_callees {
            address_taken[callee_idx] = true;
        }
        if take_all {
            address_taken.fill(true);
        } else {
            for callee_index in taken_indices {
                address_taken[callee_index] = true;
            }
        }
        analyses.push(analysis);
    }

    let mut externally_callable = vec![false; function_count];
    if let Some(contract_table) = contracts
        && let Some(execution) = contract_table.execution()
    {
        let reach = execution.callable_invocations();
        for &machine_id in &reach.roots {
            if let Some(&function_index) = machine_to_index.get(&machine_id) {
                externally_callable[function_index] = true;
            }
        }
        for &(entry, _) in execution.entry_callable_invocations() {
            if let Some(&function_index) = machine_to_index.get(&entry) {
                externally_callable[function_index] = true;
            }
        }
        if let Some(&function_index) = machine_to_index.get(&execution.roots().entry) {
            externally_callable[function_index] = true;
        }
        for reached in &reach.invocations {
            if !reached.targets_are_resolved() {
                externally_callable.fill(true);
                break;
            }
            if !matches!(
                reached.target,
                terminal_psi::execution::callable_reach::ReachedCallableTarget::Declaration(_)
            ) {
                for &machine_id in &reached.selected_machines {
                    if let Some(&function_index) = machine_to_index.get(&machine_id) {
                        externally_callable[function_index] = true;
                    }
                }
            }
        }
        for (function_index, function) in functions.iter().enumerate() {
            let is_hw_entry = contract_table
                .function_abi(function.machine)
                .is_some_and(|abi| {
                    abi.assembly_verbatim
                        || abi.assembly_hardware_entry.is_some()
                        || abi.assembly_return.is_some()
                });
            if !has_internal_caller[function_index] || address_taken[function_index] || is_hw_entry
            {
                externally_callable[function_index] = true;
            }
        }
    } else {
        // Without module execution contracts (standalone unit tests), only allow
        // intra-function local-slot specialization; never assume closed call graph.
        externally_callable.fill(true);
    }

    // 2. Fixed-point propagation of `param_mutated_at_8` across direct calls (register and stack).
    // Skip cloning and iterating entirely when no function mutates any parameter pointer at offset 8.
    let has_any_mutated_parameter = analyses
        .iter()
        .any(|analysis| !analysis.param_mutated_at_8.is_empty());
    let mut param_mutated_at_8: FunctionSetBuckets<ParamPtrNode> =
        FunctionSetBuckets::new(if has_any_mutated_parameter {
            function_count
        } else {
            0
        });
    if has_any_mutated_parameter {
        for (fn_idx, analysis) in analyses.iter().enumerate() {
            for &node in analysis.param_mutated_at_8.iter() {
                param_mutated_at_8.insert(fn_idx, node);
            }
        }
        let mut forwarded_param_edges: Vec<(usize, ParamPtrNode, usize, ParamPtrNode)> = Vec::new();
        for (caller_index, analysis) in analyses.iter().enumerate() {
            for (&caller_node, targets) in analysis.param_forwarded.iter() {
                for &(callee_index, callee_node) in targets {
                    forwarded_param_edges.push((
                        caller_index,
                        caller_node,
                        callee_index,
                        callee_node,
                    ));
                }
            }
        }
        if !forwarded_param_edges.is_empty() {
            propagate_param_mutated_worklist(&mut forwarded_param_edges, &mut param_mutated_at_8);
        }
    }

    // Finalize which local slots are provably NOT mutated at offset 8 by callees.
    let mut local_safe: FunctionSetBuckets<LocalStorageSlotId> =
        FunctionSetBuckets::new(function_count);
    for (fn_idx, analysis) in analyses.iter().enumerate() {
        for (slot, _) in analysis.local_qwords.keys() {
            if analysis.local_escaped_mutably.contains(&slot) {
                continue;
            }
            let mutated_by_callee = has_any_mutated_parameter
                && analysis
                    .local_passed_to_call
                    .get(&slot)
                    .is_some_and(|calls| {
                        calls.iter().any(|&(callee_idx, callee_node)| {
                            param_mutated_at_8.contains(callee_idx, callee_node)
                        })
                    });
            if !mutated_by_callee {
                local_safe.insert(fn_idx, slot);
            }
        }
    }

    // 3. Inter-procedural fixed-point for uniform constant codecs on internal function parameters.
    let lattices = if externally_callable.iter().all(|&is_ext| is_ext) {
        InterproceduralCodecLattices::new(0, false)
    } else {
        propagate_interprocedural_const_lattices(
            &analyses,
            &externally_callable,
            &local_safe,
            &param_mutated_at_8,
            MAX_INTERPROCEDURAL_WORKLIST_POPS,
        )
    };

    // 4. Rewrite: materialize resolved constant codecs directly before LoadEncodedScalar / StoreEncodedScalar.
    for f_idx in 0..function_count {
        if !analyses[f_idx].has_encoded_scalar {
            continue;
        }
        let mut next_inst_id = functions[f_idx]
            .blocks
            .iter()
            .flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .map(|instruction| instruction.id.0)
                    .chain(std::iter::once(
                        terminator_instruction(&block.terminator).id.0,
                    ))
            })
            .max()
            .map_or(0, |max_id| max_id.saturating_add(1));
        let mut next_vreg_id = functions[f_idx]
            .virtual_registers
            .iter()
            .map(|register| register.id.0)
            .max()
            .map_or(0, |max_id| max_id.saturating_add(1));
        let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(&functions[f_idx]);
        let mut added_vregs: Vec<VirtualRegister> = Vec::new();

        for block in &mut functions[f_idx].blocks {
            if has_settlements && settled_blocks.contains(block.id.0) {
                continue;
            }
            let needs_rewrite = block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                )
            });
            if !needs_rewrite {
                continue;
            }
            let old = std::mem::take(&mut block.instructions);
            let mut out = Vec::with_capacity(old.len() + 4);
            for mut inst in old {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                ) && inst.operands.len() == 6
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.operands[1].class == gpr64_class
                    && !inst.operands[1].early_clobber
                    && !inst
                        .operands
                        .iter()
                        .any(|operand| operand.fixed_view.is_some() || operand.tied_to.is_some())
                {
                    let codec_vreg = inst.operands[1].virtual_register;
                    if !analyses[f_idx].const_gpr.contains_key(&codec_vreg)
                        && let Some(&source) = analyses[f_idx].vreg_qword.get(&codec_vreg)
                        && let Some(codec) = resolve_qword(
                            &analyses,
                            &externally_callable,
                            &local_safe,
                            &param_mutated_at_8,
                            &lattices,
                            f_idx,
                            source,
                            4,
                        )
                        .as_const()
                        && decode_native_scalar_codec(codec).is_some()
                    {
                        let mat_id = SelectedInstructionId(next_inst_id);
                        next_inst_id = next_inst_id.saturating_add(1);
                        let const_vreg = VirtualRegisterId(next_vreg_id);
                        next_vreg_id = next_vreg_id.saturating_add(1);
                        added_vregs.push(VirtualRegister {
                            id: const_vreg,
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 64)
                                    .expect("u64 integer type"),
                            ),
                            class: gpr64_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: mat_id,
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: mat_id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: selected_instructions::SelectedInt64Immediate::from_integer_value(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                                    codec,
                                ))).expect("selected immediate fits 64 bits"),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(mat_row, &[const_vreg]).into(),
                            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                            clobbers: (mat_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        inst.operands[1].virtual_register = const_vreg;
                    }
                }
                out.push(inst);
            }
            block.instructions = out;
        }
        functions[f_idx].virtual_registers.extend(added_vregs);
        lower_constant_codec_encoded_scalars(&mut functions[f_idx], environment, keys, gpr64_class);
    }
}

/// Lowers constant-codec `LoadEncodedScalar` and `StoreEncodedScalar` directly
/// to native `Load{8,16,32,64}` (+ `SignExtendI{8,16,32}`) / `Store` instructions,
/// and forwards direct same-block `Store(local_slot, val)` -> `LoadEncodedScalar(local_slot)`
/// scalar bit-cast roundtrips (e.g. `@bits as @i16`) into register-only extends.
pub(super) fn lower_constant_codec_encoded_scalars(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) {
    let Some(copy_row) = environment.constraint(keys.copy_i64) else {
        return;
    };
    if copy_row.operands.len() != 2
        || copy_row
            .operands
            .iter()
            .any(|operand| operand.fixed_view.is_some() || operand.tied_to.is_some())
    {
        return;
    }
    let store_pair = keys.store.and_then(|key| {
        let row = environment.constraint(key)?;
        (row.operands.len() == 2
            && row.implicit_uses.is_empty()
            && row.implicit_defs.is_empty()
            && row
                .operands
                .iter()
                .all(|operand| operand.fixed_view.is_none() && operand.tied_to.is_none()))
        .then_some((key, row))
    });
    let multi_def = collect_multi_def_vregs(function);
    let mut obligation_read_insts = InstSet::new();
    for access in &function.memory_accesses {
        if is_obligation_memory_role(&access.role) {
            obligation_read_insts.insert(access.instruction);
        }
    }
    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instructions
                .iter()
                .map(|instruction| instruction.id.0)
                .chain(std::iter::once(
                    terminator_instruction(&block.terminator).id.0,
                ))
        })
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1));
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1));
    let mut added_vregs: Vec<VirtualRegister> = Vec::new();
    let mut rehomed_origins: Vec<(
        VirtualRegisterId,
        SelectedInstructionId,
        SelectedInstructionId,
        u16,
    )> = Vec::new();
    let mut deleted_mem_insts = InstSet::new();

    for block in &mut function.blocks {
        if !block.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::LoadEncodedScalar
                    | SelectedInstructionKind::StoreEncodedScalar
            )
        }) {
            continue;
        }
        let mut const_gpr: VregMap<u64> = VregMap::new();
        let mut local_pointer: VregMap<(LocalStorageSlotId, u32)> = VregMap::new();
        let mut last_local_store: FlatMap<(LocalStorageSlotId, u32), (u8, VirtualRegisterId)> =
            FlatMap::new();
        let mut slot_stored_pointer: FlatMap<(LocalStorageSlotId, u32), (LocalStorageSlotId, u32)> =
            FlatMap::new();

        let old = std::mem::take(&mut block.instructions);
        let mut out = Vec::with_capacity(old.len() + 4);
        for inst in old {
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                    let destination = inst.operands[0].virtual_register;
                    if !multi_def.contains(&destination)
                        && let Some(raw) = integer_value_to_u64(value.into_integer_value())
                    {
                        const_gpr.insert(destination, raw);
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !multi_def.contains(&destination) {
                        if let Some(&constant) = const_gpr.get(&source) {
                            const_gpr.insert(destination, constant);
                        }
                        if let Some(&loc) = local_pointer.get(&source) {
                            local_pointer.insert(destination, loc);
                        }
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::WrappingAddI64Immediate { offset }
                    if inst.operands.len() == 2 =>
                {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !multi_def.contains(&destination)
                        && let Some(&(slot, base_off)) = local_pointer.get(&source)
                        && let Ok(delta) = u32::try_from(offset)
                        && let Some(byte_offset) = base_off.checked_add(delta)
                    {
                        local_pointer.insert(destination, (slot, byte_offset));
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::ByteViewAddress if inst.operands.len() == 3 => {
                    let base = inst.operands[0].virtual_register;
                    let offset_vreg = inst.operands[1].virtual_register;
                    let destination = inst.operands[2].virtual_register;
                    if !multi_def.contains(&destination)
                        && let Some(&(slot, base_off)) = local_pointer.get(&base)
                        && let Some(&delta_u64) = const_gpr.get(&offset_vreg)
                        && let Ok(delta) = u32::try_from(delta_u64)
                        && let Some(byte_offset) = base_off.checked_add(delta)
                    {
                        local_pointer.insert(destination, (slot, byte_offset));
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    byte_offset,
                } if let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                    && inst.operands.len() == 1 =>
                {
                    let destination = inst.operands[0].virtual_register;
                    if !multi_def.contains(&destination) {
                        local_pointer.insert(destination, (slot, byte_offset));
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if inst.operands.len() == 2 => {
                    let pointer_register = inst.operands[0].virtual_register;
                    let value_register = inst.operands[1].virtual_register;
                    if let Some(&(slot, base_off)) = local_pointer.get(&pointer_register) {
                        let combined_offset = base_off.saturating_add(byte_offset);
                        if !multi_def.contains(&value_register) {
                            last_local_store
                                .insert((slot, combined_offset), (byte_size, value_register));
                            if byte_size == 8
                                && let Some(&target_loc) = local_pointer.get(&value_register)
                            {
                                slot_stored_pointer.insert((slot, combined_offset), target_loc);
                            } else {
                                slot_stored_pointer.remove(&(slot, combined_offset));
                            }
                        } else {
                            last_local_store.remove(&(slot, combined_offset));
                            slot_stored_pointer.remove(&(slot, combined_offset));
                        }
                    } else {
                        last_local_store.clear();
                        slot_stored_pointer.clear();
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::Store64 {
                    slot: packed_slot,
                    byte_offset,
                }
                | SelectedInstructionKind::Store32Frame {
                    slot: packed_slot,
                    byte_offset,
                }
                | SelectedInstructionKind::Store16Frame {
                    slot: packed_slot,
                    byte_offset,
                }
                | SelectedInstructionKind::Store8Frame {
                    slot: packed_slot,
                    byte_offset,
                } if let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                    && inst.operands.len() == 1 =>
                {
                    let byte_size = match inst.kind {
                        SelectedInstructionKind::Store8Frame { .. } => 1,
                        SelectedInstructionKind::Store16Frame { .. } => 2,
                        SelectedInstructionKind::Store32Frame { .. } => 4,
                        SelectedInstructionKind::Store64 { .. } => 8,
                        SelectedInstructionKind::LoadPacked { .. }
                        | SelectedInstructionKind::StorePacked { .. }
                        | SelectedInstructionKind::Store { .. }
                        | SelectedInstructionKind::AddressOffset { .. }
                        | SelectedInstructionKind::ByteViewAddress
                        | SelectedInstructionKind::Load8Indexed
                        | SelectedInstructionKind::Load16Indexed
                        | SelectedInstructionKind::Load32Indexed
                        | SelectedInstructionKind::Load64Indexed
                        | SelectedInstructionKind::LoadIndexed { .. }
                        | SelectedInstructionKind::StoreIndexed { .. }
                        | SelectedInstructionKind::CompareMemI64 { .. }
                        | SelectedInstructionKind::CompareMemI64Immediate { .. }
                        | SelectedInstructionKind::AddMemI64 { .. }
                        | SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::Load64Pair { .. }
                        | SelectedInstructionKind::Store64Pair { .. }
                        | SelectedInstructionKind::Load8 { .. }
                        | SelectedInstructionKind::Load16 { .. }
                        | SelectedInstructionKind::Load32 { .. }
                        | SelectedInstructionKind::Load8Frame { .. }
                        | SelectedInstructionKind::Load16Frame { .. }
                        | SelectedInstructionKind::Load32Frame { .. }
                        | SelectedInstructionKind::Load64Frame { .. }
                        | SelectedInstructionKind::LoadFloat64Frame { .. }
                        | SelectedInstructionKind::StoreFloat64Frame { .. }
                        | SelectedInstructionKind::FrameAddress { .. }
                        | SelectedInstructionKind::ImageAddress { .. }
                        | SelectedInstructionKind::MaterializeI64 { .. }
                        | SelectedInstructionKind::CopyI64
                        | selected_instructions::selected_instruction_family!(packed_memory)
                        | selected_instructions::selected_instruction_family!(packed_float)
                        | selected_instructions::selected_instruction_family!(
                            packed_integer_arithmetic
                        )
                        | selected_instructions::selected_instruction_family!(packed_shifts)
                        | selected_instructions::selected_instruction_family!(
                            packed_width_changes
                        )
                        | selected_instructions::selected_instruction_family!(packed_permutation)
                        | selected_instructions::selected_instruction_family!(packed_bitwise)
                        | selected_instructions::selected_instruction_family!(packed_register)
                        | selected_instructions::selected_instruction_family!(scalar_float)
                        | selected_instructions::selected_instruction_family!(system)
                        | selected_instructions::selected_instruction_family!(byte_sequence)
                        | selected_instructions::selected_instruction_family!(branch)
                        | selected_instructions::selected_instruction_family!(call_return)
                        | selected_instructions::selected_instruction_family!(comparison)
                        | selected_instructions::selected_instruction_family!(bit_count)
                        | selected_instructions::selected_instruction_family!(shift)
                        | selected_instructions::selected_instruction_family!(extension)
                        | selected_instructions::selected_instruction_family!(bitwise)
                        | selected_instructions::selected_instruction_family!(division)
                        | selected_instructions::selected_instruction_family!(integer_arithmetic) =>
                        {
                            unreachable!()
                        }
                    };
                    let value_register = inst.operands[0].virtual_register;
                    if !multi_def.contains(&value_register) {
                        last_local_store.insert((slot, byte_offset), (byte_size, value_register));
                        if byte_size == 8
                            && let Some(&target_loc) = local_pointer.get(&value_register)
                        {
                            slot_stored_pointer.insert((slot, byte_offset), target_loc);
                        } else {
                            slot_stored_pointer.remove(&(slot, byte_offset));
                        }
                    } else {
                        last_local_store.remove(&(slot, byte_offset));
                        slot_stored_pointer.remove(&(slot, byte_offset));
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                    let pointer_register = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !multi_def.contains(&destination)
                        && let Some(&(slot, base_off)) = local_pointer.get(&pointer_register)
                        && let Some(&target_loc) =
                            slot_stored_pointer.get(&(slot, base_off.saturating_add(byte_offset)))
                    {
                        local_pointer.insert(destination, target_loc);
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::Load64Frame {
                    slot: packed_slot,
                    byte_offset,
                } if let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                    && inst.operands.len() == 1 =>
                {
                    let destination = inst.operands[0].virtual_register;
                    if !multi_def.contains(&destination)
                        && let Some(&target_loc) = slot_stored_pointer.get(&(slot, byte_offset))
                    {
                        local_pointer.insert(destination, target_loc);
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::StoreEncodedScalar
                    if inst.operands.len() == 6
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && !inst.operands.iter().any(|operand| {
                            operand.fixed_view.is_some() || operand.tied_to.is_some()
                        })
                        && let Some(&codec) = const_gpr.get(&inst.operands[1].virtual_register)
                        && let Some((byte_size, _)) = decode_native_scalar_codec(codec)
                        && let Some((store_key, store_row)) = store_pair =>
                {
                    let pointer_register = inst.operands[0].virtual_register;
                    let value_register = inst.operands[2].virtual_register;
                    if let Some(&(slot, slot_offset)) = local_pointer.get(&pointer_register) {
                        if !multi_def.contains(&value_register) {
                            last_local_store
                                .insert((slot, slot_offset), (byte_size, value_register));
                        } else {
                            last_local_store.remove(&(slot, slot_offset));
                        }
                    } else {
                        last_local_store.clear();
                    }
                    out.push(SelectedInstruction {
                        id: inst.id,
                        kind: SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size,
                        },
                        constraint: store_key,
                        operands: make_operands(store_row, &[pointer_register, value_register])
                            .into(),
                        implicit_uses: (store_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (store_row.implicit_defs.as_slice()).into(),
                        clobbers: (store_row.clobbers.as_slice()).into(),
                        provenance: inst.provenance,
                    });
                }
                SelectedInstructionKind::LoadEncodedScalar
                    if inst.operands.len() == 6
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && !inst.operands.iter().any(|operand| {
                            operand.fixed_view.is_some() || operand.tied_to.is_some()
                        })
                        && let Some(&codec) = const_gpr.get(&inst.operands[1].virtual_register)
                        && let Some((byte_size, is_signed)) = decode_native_scalar_codec(codec)
                        && let Some((load_kind, load_key)) = match byte_size {
                            1 => keys.load8.map(|key| {
                                (SelectedInstructionKind::Load8 { byte_offset: 0 }, key)
                            }),
                            2 => keys.load16.map(|key| {
                                (SelectedInstructionKind::Load16 { byte_offset: 0 }, key)
                            }),
                            4 => keys.load32.map(|key| {
                                (SelectedInstructionKind::Load32 { byte_offset: 0 }, key)
                            }),
                            8 => keys.load64.map(|key| {
                                (SelectedInstructionKind::Load64 { byte_offset: 0 }, key)
                            }),
                            _ => None,
                        }
                        && let Some(load_row) = environment.constraint(load_key)
                        && load_row.operands.len() == 2
                        && load_row.operands.iter().all(|operand| {
                            operand.fixed_view.is_none() && operand.tied_to.is_none()
                        }) =>
                {
                    let pointer_register = inst.operands[0].virtual_register;
                    let destination = inst.operands[5].virtual_register;
                    let forwarded = if !multi_def.contains(&destination)
                        && !inst.provenance.has_any_obligations()
                        && !obligation_read_insts.contains(&inst.id)
                        && let Some(&(slot, slot_offset)) = local_pointer.get(&pointer_register)
                        && let Some(&(stored_size, src_vreg)) =
                            last_local_store.get(&(slot, slot_offset))
                        && stored_size >= byte_size
                    {
                        Some(src_vreg)
                    } else {
                        None
                    };
                    if let Some(src_vreg) = forwarded {
                        let ext_kind = match (is_signed, byte_size) {
                            (true, 1) => SelectedInstructionKind::SignExtendI8,
                            (true, 2) => SelectedInstructionKind::SignExtendI16,
                            (true, 4) => SelectedInstructionKind::SignExtendI32,
                            (false, 1) => SelectedInstructionKind::ZeroExtendU8,
                            (false, 2) => SelectedInstructionKind::ZeroExtendU16,
                            (false, 4) => SelectedInstructionKind::ZeroExtendU32,
                            (_, 8) => SelectedInstructionKind::CopyI64,
                            _ => unreachable!(),
                        };
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: ext_kind,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[src_vreg, destination]).into(),
                            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                            clobbers: (copy_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        deleted_mem_insts.insert(inst.id);
                    } else if is_signed {
                        let raw = VirtualRegisterId(next_vreg_id);
                        next_vreg_id = next_vreg_id.saturating_add(1);
                        added_vregs.push(VirtualRegister {
                            id: raw,
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 64)
                                    .expect("u64 integer type"),
                            ),
                            class: gpr64_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: inst.id,
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: load_kind,
                            constraint: load_key,
                            operands: make_operands(load_row, &[pointer_register, raw]).into(),
                            implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (load_row.implicit_defs.as_slice()).into(),
                            clobbers: (load_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        let ext_id = SelectedInstructionId(next_inst_id);
                        next_inst_id = next_inst_id.saturating_add(1);
                        let sign_ext_kind = match byte_size {
                            1 => SelectedInstructionKind::SignExtendI8,
                            2 => SelectedInstructionKind::SignExtendI16,
                            4 => SelectedInstructionKind::SignExtendI32,
                            _ => unreachable!(),
                        };
                        out.push(SelectedInstruction {
                            id: ext_id,
                            kind: sign_ext_kind,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[raw, destination]).into(),
                            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                            clobbers: (copy_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        rehomed_origins.push((destination, inst.id, ext_id, 1));
                    } else {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: load_kind,
                            constraint: load_key,
                            operands: make_operands(load_row, &[pointer_register, destination])
                                .into(),
                            implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (load_row.implicit_defs.as_slice()).into(),
                            clobbers: (load_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                    }
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
                | selected_instructions::selected_instruction_family!(packed_shifts)
                | selected_instructions::selected_instruction_family!(packed_width_changes)
                | selected_instructions::selected_instruction_family!(packed_permutation)
                | selected_instructions::selected_instruction_family!(packed_bitwise)
                | selected_instructions::selected_instruction_family!(packed_register)
                | selected_instructions::selected_instruction_family!(scalar_float)
                | selected_instructions::selected_instruction_family!(system)
                | selected_instructions::selected_instruction_family!(byte_sequence)
                | selected_instructions::selected_instruction_family!(frame_access)
                | selected_instructions::selected_instruction_family!(memory)
                | selected_instructions::selected_instruction_family!(branch)
                | selected_instructions::selected_instruction_family!(call_return)
                | selected_instructions::selected_instruction_family!(comparison)
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                    if is_call_like_inst(&inst.kind)
                        || pointer_access(&inst.kind).is_some_and(|(is_write, _, _)| is_write)
                        || direct_frame_access(&inst.kind)
                            .is_some_and(|(_, is_write, _, _)| is_write)
                    {
                        last_local_store.clear();
                        slot_stored_pointer.clear();
                    }
                    out.push(inst);
                }
            }
        }
        block.instructions = out;
    }

    if !added_vregs.is_empty() {
        function.virtual_registers.extend(added_vregs);
    }
    for (vreg, old_inst, new_inst, new_operand) in rehomed_origins {
        if let Some(register) = function.virtual_registers.get_mut(vreg.0 as usize) {
            match &mut register.origin {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } if *instruction == old_inst => {
                    *instruction = new_inst;
                    *operand = new_operand;
                }
                VirtualRegisterOrigin::InstructionResult { instruction, .. }
                | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                    if *instruction == old_inst =>
                {
                    *instruction = new_inst;
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::AbiTransport { .. }
                | VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
                | VirtualRegisterOrigin::InstructionResult { .. } => {}
            }
        }
    }
    if !deleted_mem_insts.is_empty() {
        reconcile_memory_accesses_with(function, |_| None, |id| deleted_mem_insts.contains(&id));
    }
}
