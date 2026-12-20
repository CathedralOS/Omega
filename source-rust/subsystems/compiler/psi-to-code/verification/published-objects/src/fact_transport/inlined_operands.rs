// Verifies caller-to-callee operand bindings when an inlined exact arithmetic instruction reads a register supplied by an enclosing caller.

use super::{OperandDefinitions, entry_lengths, register_fields};
use legalized_operations::{
    LegalizedOperationPlan, LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarFunction,
    LegalizedScalarInstructionKind, NativeCallOrigin,
};
use selected_instructions::{
    InlinedCalleeRecord, SelectedBlock, SelectedBlockOrigin, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionPlan, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{MachineId, OperationId, PlaceId, ValueId};
use terminal_psi::{StructuralAccess, StructuralTypeShape, TerminalModule};

/// Resolve an operand register `operand_register` of an inlined exact
/// arithmetic `instruction` (owned by `owner_machine` inside `function`) to a
/// verified `ValueId` in `owner_machine`'s namespace.
pub(super) fn resolve_inlined_operand(
    module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    instruction: &SelectedInstruction,
    owner_machine: MachineId,
    operand_register: VirtualRegisterId,
    source_values: &[Option<ValueId>],
    definitions: &OperandDefinitions,
) -> Option<ValueId> {
    let chain = verified_inlined_call_chain(
        legalized_plan,
        selected_plan,
        function.machine,
        instruction,
        owner_machine,
    )?;
    resolve_register_for_chain(
        module,
        legalized_plan,
        selected_plan,
        function,
        &chain,
        owner_machine,
        operand_register,
        source_values,
        definitions,
    )
}

fn verified_inlined_call_chain(
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    caller_machine: MachineId,
    instruction: &SelectedInstruction,
    owner_machine: MachineId,
) -> Option<Vec<InlinedCalleeRecord>> {
    let recorded = selected_plan.contracts.inlined_callees();
    if recorded.is_empty() {
        return None;
    }
    let explicit = instruction.provenance.inlined_call_chain();
    let chain = if !explicit.is_empty() {
        explicit.to_vec()
    } else {
        let [outer_op] = instruction.provenance.operations.as_slice() else {
            return None;
        };
        reconstruct_unique_chain(recorded, caller_machine, *outer_op, owner_machine)?
    };
    if chain.is_empty()
        || chain.first()?.caller != caller_machine
        || chain.last()?.callee != owner_machine
    {
        return None;
    }
    if chain
        .windows(2)
        .any(|pair| pair[0].callee != pair[1].caller)
    {
        return None;
    }
    for hop in &chain {
        if !recorded.contains(hop) {
            return None;
        }
        legalized_authored_call(legalized_plan, *hop)?;
    }
    Some(chain)
}

fn reconstruct_unique_chain(
    recorded: &[InlinedCalleeRecord],
    caller_machine: MachineId,
    outer_op: OperationId,
    owner_machine: MachineId,
) -> Option<Vec<InlinedCalleeRecord>> {
    let mut matches: Vec<Vec<InlinedCalleeRecord>> = Vec::new();
    for &first in recorded {
        if first.caller != caller_machine || first.call_operation != outer_op {
            continue;
        }
        let mut stack: Vec<(Vec<InlinedCalleeRecord>, Vec<MachineId>)> =
            vec![(vec![first], vec![caller_machine, first.callee])];
        while let Some((path, visited)) = stack.pop() {
            let current = path.last().unwrap().callee;
            if current == owner_machine {
                matches.push(path);
                // Multiple distinct inlining paths to `owner_machine` make operand
                // translation ambiguous, so fail closed immediately.
                if matches.len() > 1 {
                    return None;
                }
                continue;
            }
            for &next in recorded {
                if next.caller == current && !visited.contains(&next.callee) {
                    let mut next_path = path.clone();
                    next_path.push(next);
                    let mut next_visited = visited.clone();
                    next_visited.push(next.callee);
                    stack.push((next_path, next_visited));
                }
            }
        }
    }
    if matches.len() == 1 {
        matches.pop()
    } else {
        None
    }
}

fn legalized_function(
    legalized_plan: &LegalizedOperationPlan,
    machine: MachineId,
) -> Option<&LegalizedScalarFunction> {
    super::lookup_legalized_function(legalized_plan, machine)
}

fn legalized_authored_call(
    legalized_plan: &LegalizedOperationPlan,
    hop: InlinedCalleeRecord,
) -> Option<&LegalizedScalarCall> {
    let caller_fn = legalized_function(legalized_plan, hop.caller)?;
    let mut matches = caller_fn.instructions().filter_map(|instruction| {
        if instruction.operation != hop.call_operation {
            return None;
        }
        let LegalizedScalarInstructionKind::Call(call) = &instruction.kind else {
            return None;
        };
        (call.target.machine() == Some(hop.callee)
            && matches!(call.source, NativeCallOrigin::Authored)
            && call.suspension_crossing.is_none())
        .then_some(call)
    });
    let call = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(call)
}

fn find_instruction(
    function: &SelectedFunction,
    id: SelectedInstructionId,
) -> Option<(&SelectedBlock, usize, &SelectedInstruction)> {
    for block in &function.blocks {
        for (position, instruction) in block.instructions.iter().enumerate() {
            if instruction.id == id {
                return Some((block, position, instruction));
            }
        }
        let term = terminator_instruction(&block.terminator);
        if term.id == id {
            return Some((block, block.instructions.len(), term));
        }
    }
    None
}

fn is_single_def(function: &SelectedFunction, register: VirtualRegisterId) -> bool {
    let mut defs = 0usize;
    for block in &function.blocks {
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            if instruction.vreg_defs().any(|id| id == register) {
                defs += 1;
                if defs > 1 {
                    return false;
                }
            }
        }
    }
    defs == 1
}

fn resolve_register_for_chain(
    module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    chain: &[InlinedCalleeRecord],
    owner_machine: MachineId,
    mut current_register: VirtualRegisterId,
    source_values: &[Option<ValueId>],
    definitions: &OperandDefinitions,
) -> Option<ValueId> {
    // Follow single-def caller `CopyI64` steps (capped at 16 hops to guard against
    // cyclic synthetic IR) while preserving any register already owned by `owner_machine`.
    for _ in 0..16 {
        let register = function.virtual_register(current_register)?;
        match register.origin {
            VirtualRegisterOrigin::InstructionResult {
                instruction: def_id,
                source_value,
            } => {
                let Some((_, _, def_inst)) = find_instruction(function, def_id) else {
                    // Synthetic unit tests may provide virtual registers with
                    // `InstructionResult` origins whose defining instructions
                    // are omitted from the stub block list.
                    return source_values
                        .get(current_register.0 as usize)
                        .copied()
                        .flatten();
                };
                let def_machine = def_inst
                    .provenance
                    .inlined_machine()
                    .unwrap_or(function.machine);
                if def_machine == owner_machine {
                    return Some(source_value);
                }
                if let Some(hop_start) = chain.iter().position(|hop| hop.caller == def_machine)
                    && let Some(bound) = translate_scalar_across_chain(
                        legalized_plan,
                        &chain[hop_start..],
                        source_value,
                        definitions,
                    )
                {
                    return Some(bound);
                }
                if matches!(def_inst.kind, SelectedInstructionKind::CopyI64)
                    && def_inst.vreg_defs().any(|id| id == current_register)
                    && def_inst.vreg_defs().count() == 1
                    && is_single_def(function, current_register)
                    && let Some(src) = def_inst.vreg_uses().next()
                    && src != current_register
                {
                    current_register = src;
                    continue;
                }
                return None;
            }
            VirtualRegisterOrigin::EntryParameter { source_value, .. } => {
                return translate_scalar_across_chain(
                    legalized_plan,
                    chain,
                    source_value,
                    definitions,
                );
            }
            VirtualRegisterOrigin::BlockParameter {
                source_value,
                block,
                ..
            } => {
                let is_owner_block = function.block(block).is_some_and(|blk| {
                    matches!(
                        blk.origin,
                        SelectedBlockOrigin::Operation { operation, .. }
                            if operation == chain[0].call_operation
                    ) && (chain.len() == 1
                        || blk
                            .instructions
                            .iter()
                            .any(|inst| inst.provenance.inlined_machine() == Some(owner_machine)))
                });
                if is_owner_block {
                    return Some(source_value);
                }
                return translate_scalar_across_chain(
                    legalized_plan,
                    chain,
                    source_value,
                    definitions,
                );
            }
            VirtualRegisterOrigin::ScalarAbiAddress {
                instruction: def_id,
                source_value,
            } => {
                let def_machine = find_instruction(function, def_id)
                    .and_then(|(_, _, inst)| inst.provenance.inlined_machine())
                    .unwrap_or(function.machine);
                if def_machine == owner_machine {
                    return Some(source_value);
                }
                let hop_start = chain.iter().position(|hop| hop.caller == def_machine)?;
                return translate_scalar_across_chain(
                    legalized_plan,
                    &chain[hop_start..],
                    source_value,
                    definitions,
                );
            }
            VirtualRegisterOrigin::InstructionScratch {
                instruction: def_id,
                ..
            } => {
                // 1. If the scratch output is a verified hoisted length in the
                //    caller (including `Load64Pair`) passed as a scalar argument
                //    along the call chain, translate that scalar binding.
                if let Some(caller_value) = source_values
                    .get(current_register.0 as usize)
                    .copied()
                    .flatten()
                    && let Some(bound) = translate_scalar_across_chain(
                        legalized_plan,
                        chain,
                        caller_value,
                        definitions,
                    )
                {
                    return Some(bound);
                }
                // 2. If the scratch output is a `Load64` or `Load64Pair` length
                //    read from a caller borrowed-slice descriptor passed as a
                //    structural argument along the call chain, verify the exact
                //    descriptor and byte offset 8 and bind it to the callee's
                //    canonical length observation.
                if let Some(bound) = resolve_descriptor_length_across_chain(
                    module,
                    legalized_plan,
                    function,
                    chain,
                    def_id,
                    current_register,
                ) {
                    return Some(bound);
                }
                // 3. Follow a single-def `CopyI64` scratch copy if present.
                if let Some((_, _, def_inst)) = find_instruction(function, def_id)
                    && matches!(def_inst.kind, SelectedInstructionKind::CopyI64)
                    && def_inst.vreg_defs().any(|id| id == current_register)
                    && def_inst.vreg_defs().count() == 1
                    && is_single_def(function, current_register)
                    && let Some(src) = def_inst.vreg_uses().next()
                    && src != current_register
                {
                    current_register = src;
                    continue;
                }
                return None;
            }
            VirtualRegisterOrigin::AbiTransport {
                instruction: def_id,
                place,
                byte_offset,
            } => {
                let (_, _, def_inst) = find_instruction(function, def_id)?;
                if def_inst.provenance.inlined_machine() != Some(owner_machine)
                    || def_inst.provenance.inlined_call_chain() != chain
                    || !def_inst.vreg_defs().any(|id| id == current_register)
                    || def_inst.vreg_defs().count() != 1
                    || !is_single_def(function, current_register)
                {
                    return None;
                }
                let semantic_vocabulary::ScalarType::Integer(word) = register.scalar_type else {
                    return None;
                };
                if word.bits() != Some(64) || word.is_address() {
                    return None;
                }
                let valid_def = (matches!(def_inst.kind, SelectedInstructionKind::CopyI64)
                    && def_inst.vreg_uses().count() == 1)
                    || (matches!(
                        def_inst.kind,
                        SelectedInstructionKind::Load64Frame {
                            slot: selected_instructions::FrameStorageSlotId::Local(
                                selected_instructions::LocalStorageSlotId::Inlined { .. },
                            ),
                            byte_offset: load_offset,
                        } if load_offset == byte_offset
                    ) && def_inst.vreg_uses().count() == 0)
                    || (matches!(
                        def_inst.kind,
                        SelectedInstructionKind::Load64 {
                            byte_offset: load_offset,
                        } if load_offset == byte_offset
                    ) && def_inst.vreg_uses().count() == 1);
                if !valid_def {
                    return None;
                }
                let owner_fn = legalized_function(legalized_plan, owner_machine)?;
                return register_fields::verified_owned_parameter_field_value(
                    module,
                    selected_plan,
                    owner_fn,
                    place,
                    byte_offset,
                );
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => return None,
        }
    }
    None
}

fn canonical_forwarded_value(
    definitions: &OperandDefinitions,
    machine: MachineId,
    mut value: ValueId,
) -> ValueId {
    for _ in 0..16 {
        let key = (machine, value);
        let position = definitions
            .forwarded
            .partition_point(|&(row_machine, from, _)| (row_machine, from) < key);
        let Some(&(row_machine, from, next)) = definitions.forwarded.get(position) else {
            break;
        };
        if row_machine != machine || from != value || next == value {
            break;
        }
        value = next;
    }
    value
}

fn equivalent_values(
    definitions: &OperandDefinitions,
    machine: MachineId,
    value: ValueId,
) -> Vec<ValueId> {
    let root = canonical_forwarded_value(definitions, machine, value);
    let mut values = vec![root];
    if value != root {
        values.push(value);
    }
    let start = definitions
        .forwarded
        .partition_point(|&(row_machine, _, _)| row_machine < machine);
    for &(_, from, _) in definitions.forwarded[start..]
        .iter()
        .take_while(|&&(row_machine, _, _)| row_machine == machine)
    {
        if canonical_forwarded_value(definitions, machine, from) == root && !values.contains(&from)
        {
            values.push(from);
        }
    }
    values
}

fn translate_scalar_across_chain(
    legalized_plan: &LegalizedOperationPlan,
    chain: &[InlinedCalleeRecord],
    initial_value: ValueId,
    definitions: &OperandDefinitions,
) -> Option<ValueId> {
    if chain.is_empty() {
        return None;
    }
    let mut current_candidates = vec![initial_value];
    for &hop in chain {
        let call = legalized_authored_call(legalized_plan, hop)?;
        let callee_fn = legalized_function(legalized_plan, hop.callee)?;
        let mut next_candidates = Vec::new();
        for &caller_value in &current_candidates {
            let equiv = equivalent_values(definitions, hop.caller, caller_value);
            let mut scalar_index = 0usize;
            for argument in &call.arguments {
                if let LegalizedScalarArgument::Scalar { source, .. } = argument {
                    if equiv.contains(&source.value) {
                        let callee_param = callee_fn.parameters.get(scalar_index)?;
                        if callee_param.scalar_type.as_checking() == source.scalar_type
                            && !next_candidates.contains(&callee_param.value)
                        {
                            next_candidates.push(callee_param.value);
                        }
                    }
                    scalar_index += 1;
                }
            }
        }
        if next_candidates.is_empty() {
            return None;
        }
        current_candidates = next_candidates;
    }
    let owner_machine = chain.last()?.callee;
    let mut canonical: Vec<ValueId> = current_candidates
        .into_iter()
        .map(|value| canonical_forwarded_value(definitions, owner_machine, value))
        .collect();
    canonical.sort_unstable();
    canonical.dedup();
    (canonical.len() == 1).then(|| canonical[0])
}

fn same_view_family(left: &StructuralTypeShape, right: &StructuralTypeShape) -> bool {
    matches!(
        (left, right),
        (
            StructuralTypeShape::ByteSequence(_),
            StructuralTypeShape::ByteSequence(_)
        ) | (
            StructuralTypeShape::ElementView { .. },
            StructuralTypeShape::ElementView { .. }
        )
    )
}

fn resolve_descriptor_length_across_chain(
    module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    function: &SelectedFunction,
    chain: &[InlinedCalleeRecord],
    load_inst_id: SelectedInstructionId,
    operand_register: VirtualRegisterId,
) -> Option<ValueId> {
    let caller_fn = legalized_function(legalized_plan, function.machine)?;
    let caller_contract = caller_fn.structural.as_ref()?;
    let (def_block, def_pos, def_inst) = find_instruction(function, load_inst_id)?;
    if def_pos >= def_block.instructions.len() {
        return None;
    }
    // First check caller-owned descriptor length load (`Load64` or `Load64Pair`
    // at byte offset 8 of the caller's borrowed-slice parameter).
    let caller_place = if let Some((place, loaded_reg)) =
        entry_lengths::verified_descriptor_length_load(
            function,
            def_block,
            def_pos,
            caller_contract,
            None,
        ) {
        if loaded_reg != operand_register {
            return None;
        }
        place
    } else {
        // If `call_inlining` cloned the callee's hoisted `ReadPlace` (origin
        // `Operation(chain[0].call_operation)`, place `callee_place`) and
        // `pair_memory` paired it on the caller's base register, accept it only
        // when `chain[0]` binds `base_place -> callee_place` as a shared
        // whole-view structural argument.
        let base_reg = def_inst.vreg_uses().next()?;
        let VirtualRegisterOrigin::StructuralParameter {
            place: base_place, ..
        } = function.virtual_register(base_reg)?.origin
        else {
            return None;
        };
        let first_hop = chain[0];
        let bound_callee_places =
            step_structural_place_at_hop(module, legalized_plan, first_hop, base_place)?;
        let [bound_callee_place] = bound_callee_places.as_slice() else {
            return None;
        };
        let (place, loaded_reg) = entry_lengths::verified_descriptor_length_load(
            function,
            def_block,
            def_pos,
            caller_contract,
            Some((first_hop.call_operation, *bound_callee_place)),
        )?;
        if loaded_reg != operand_register || place != base_place {
            return None;
        }
        place
    };

    // Verify `caller_place` is an immutable borrowed-slice descriptor and
    // translate it across every hop in `chain`.
    let _ = entry_lengths::fixed_shape(module, caller_contract, caller_place)?;
    let mut current_places = vec![caller_place];
    for &hop in chain {
        let mut next_places = Vec::new();
        for &place in &current_places {
            if let Some(stepped) = step_structural_place_at_hop(module, legalized_plan, hop, place)
            {
                for target_place in stepped {
                    if !next_places.contains(&target_place) {
                        next_places.push(target_place);
                    }
                }
            }
        }
        if next_places.is_empty() {
            return None;
        }
        current_places = next_places;
    }

    let owner_fn = legalized_function(legalized_plan, chain.last()?.callee)?;
    let mut lengths = Vec::new();
    for place in current_places {
        if let Some(length_value) =
            entry_lengths::canonical_parameter_length(module, owner_fn, place)
            && !lengths.contains(&length_value)
        {
            lengths.push(length_value);
        }
    }
    (lengths.len() == 1).then(|| lengths[0])
}

fn step_structural_place_at_hop(
    module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    hop: InlinedCalleeRecord,
    caller_place: PlaceId,
) -> Option<Vec<PlaceId>> {
    let caller_fn = legalized_function(legalized_plan, hop.caller)?;
    let callee_fn = legalized_function(legalized_plan, hop.callee)?;
    let caller_contract = caller_fn.structural.as_ref()?;
    let callee_contract = callee_fn.structural.as_ref()?;
    let caller_shape = entry_lengths::fixed_shape(module, caller_contract, caller_place)?;
    let call = legalized_authored_call(legalized_plan, hop)?;
    let mut results = Vec::new();
    let mut structural_index = 0usize;
    for argument in &call.arguments {
        if let LegalizedScalarArgument::Structural {
            semantic,
            target,
            indices,
        } = argument
        {
            if semantic.place == caller_place
                && target.place == caller_place
                && semantic.path.is_empty()
                && target.path.is_empty()
                && indices.is_empty()
                && semantic.access == StructuralAccess::SharedBorrow
                && target.access == StructuralAccess::SharedBorrow
                && let Some(callee_param) = callee_contract.parameters.get(structural_index)
                && let Some(callee_shape) =
                    entry_lengths::fixed_shape(module, callee_contract, callee_param.semantic.place)
                && same_view_family(caller_shape, callee_shape)
                && !results.contains(&callee_param.semantic.place)
            {
                results.push(callee_param.semantic.place);
            }
            structural_index += 1;
        }
    }
    (!results.is_empty()).then_some(results)
}

#[cfg(test)]
mod tests {
    use super::super::AcceptedObligationFactIdentity;
    use super::super::{
        ExactArithmeticKind, ExactOperationTokenRecord, FactTransportAuditReport,
        OperandDefinitions, collect_selected_exact_tokens,
        reconcile_selected_tokens_with_provenance,
    };
    use abstract_operations::AbstractResult;
    use calling_conventions::{
        CallSignature, CallingPolicy, ValueLocation, ValuePlacement, ValueShape, evaluate_call_plan,
    };
    use legalized_operations::{
        LegalizedCallUnitParameter, LegalizedExactIntegerOperator, LegalizedFunctionAbi,
        LegalizedOperationPlan, LegalizedScalarArgument, LegalizedScalarBlock, LegalizedScalarCall,
        LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
        LegalizedScalarParameter, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedStructuralContract, LegalizedValueDefinition,
        NativeCallOrigin,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use operation_evidence::value_ranges::ProvedValueRanges;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        InlinedCalleeRecord, SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionPlan, SelectedInstructionProvenance,
        SelectedInstructionProvenanceData, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
        SelectedMemoryAccessRole, SelectedOperand, SelectedProgramContracts, SelectedTerminator,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, MachineId, ObligationId,
        OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId, ValueId,
    };
    use target_operations::execution_facts::ReachableCallableInvocations;
    use target_operations::{
        NativeCallTarget, NativeExecutionFacts, NativeExecutionRoots, NativeFunctionPublication,
        NativePublicationFacts, TargetStructuralArgument, TargetStructuralArgumentSource,
        TargetStructuralParameter, TerminalPsiProvenance,
    };
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralArgument, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex, TerminalModule,
    };

    fn slice_type_decl(
        slice_type_id: StructuralTypeId,
        access: Option<StructuralAccess>,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: slice_type_id,
            identity: TerminalIdentityIndex(0),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            requires: Vec::new(),
            scalar_restriction: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }),
        }
    }

    fn make_module_with_slice(
        slice_type_id: StructuralTypeId,
        access: Option<StructuralAccess>,
    ) -> TerminalModule {
        let mut module = TerminalModule::declarations();
        module
            .types
            .structural_types
            .push(slice_type_decl(slice_type_id, access));
        module
    }

    fn make_structural_contract(
        slice_type_id: StructuralTypeId,
        access: Option<StructuralAccess>,
        places: &[(PlaceId, StructuralAccess)],
    ) -> LegalizedStructuralContract {
        let decl = slice_type_decl(slice_type_id, access);
        let descriptor_shape = ValueShape::integer(16, 8);
        let dummy_placement = ValuePlacement {
            shape: descriptor_shape,
            locations: vec![ValueLocation::Stack {
                stack_byte_offset: 0,
                value_byte_offset: 0,
                byte_size: 16,
                alignment: 8,
            }],
        };
        let mut parameters = Vec::new();
        let mut structural_places = Vec::new();
        for (position, &(place, param_access)) in places.iter().enumerate() {
            let semantic = StructuralParameterDeclaration {
                position: position as u32,
                place,
                structural_type: slice_type_id,
                access: param_access,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            };
            structural_places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter {
                    position: position as u32,
                },
            });
            parameters.push(LegalizedCallUnitParameter {
                semantic,
                target: TargetStructuralParameter {
                    place,
                    structural_type: slice_type_id,
                    access: param_access,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    projected_qualifications: Vec::new(),
                    shape: descriptor_shape,
                    placement: dummy_placement.clone(),
                },
            });
        }
        LegalizedStructuralContract {
            result: None,
            structural_types: vec![decl].into(),
            parameters,
            structural_places,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
        }
    }

    #[test]
    fn inlined_exact_subtraction_verifies_caller_load64pair_and_rejects_descriptor_or_offset_changes()
     {
        let caller_machine = MachineId::new(13).unwrap();
        let callee_machine = MachineId::new(8).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let call_op = OperationId::new(10).unwrap();
        let len_op = OperationId::new(20).unwrap();
        let sub_op = OperationId::new(21).unwrap();
        let place_a = PlaceId::new(1).unwrap();
        let place_b = PlaceId::new(2).unwrap();
        let callee_place = PlaceId::new(1).unwrap();
        let slice_type_id = StructuralTypeId::new(1).unwrap();
        let callee_len_val = ValueId::new(24).unwrap();
        let callee_rhs_val = ValueId::new(25).unwrap();
        let callee_diff_val = ValueId::new(26).unwrap();
        let sub_obligation = ObligationId::new(77).unwrap();
        let sub_digest = AcceptedObligationFactIdentity::from_bytes([0x5Au8; 32]);
        let u64_closed =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_scalar = u64_closed.as_checking();
        let no_effect = EffectLink {
            input: 0,
            output: 0,
        };

        let module = make_module_with_slice(slice_type_id, None);
        let placeholder = selected_instructions::test_support::placeholder_plan(1);
        let target = placeholder.target;
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let sub_row = env.constraint(keys.add_i64).unwrap();
        let load_row = env.constraint(keys.load64.unwrap()).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gp_class = sub_row.operands[0].class;

        let unit_call_plan = evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let descriptor_shape = ValueShape::integer(16, 8);
        let descriptor_placement = ValuePlacement {
            shape: descriptor_shape,
            locations: vec![ValueLocation::Stack {
                stack_byte_offset: 0,
                value_byte_offset: 0,
                byte_size: 16,
                alignment: 8,
            }],
        };
        let empty_return = LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(1).unwrap(),
            value: LegalizedScalarReturnValue::Unit,
            work: Vec::new(),
            effect: no_effect,
            ownership: Vec::new(),
        });

        let build_legalized_plan = |caller_access: StructuralAccess, passed_place: PlaceId| {
            let caller_contract = make_structural_contract(
                slice_type_id,
                None,
                &[
                    (place_a, caller_access),
                    (place_b, StructuralAccess::SharedBorrow),
                ],
            );
            let callee_contract = make_structural_contract(
                slice_type_id,
                None,
                &[(callee_place, StructuralAccess::SharedBorrow)],
            );
            LegalizedOperationPlan {
                psi: placeholder.psi,
                optimization_unit:
                    optimization_core::OptimizationUnitIdentity::from_canonical_bytes(
                        b"inlined_load64pair",
                    ),
                work_schedule: placeholder.work_schedule,
                target,
                profile: None,
                entry: caller_machine,
                invariant_scalar_parameters: Default::default(),
                installation_operations: Vec::new(),
                function_abis: std::sync::Arc::from([]),
                borrowed_storage_layouts: Default::default(),
                publication: Default::default(),
                execution: None,
                proved_value_ranges: ProvedValueRanges::empty(),
                scalar_functions: vec![
                    LegalizedScalarFunction {
                        machine: caller_machine,
                        attachment: None,
                        call_plan: unit_call_plan.clone(),
                        parameters: Vec::new(),
                        entry_block: block_id,
                        blocks: vec![LegalizedScalarBlock {
                            id: block_id,
                            parameters: Vec::new(),
                            structural_parameters: Default::default(),
                            instructions: vec![LegalizedScalarInstruction {
                                operation: call_op,
                                result: None,
                                kind: LegalizedScalarInstructionKind::Call(LegalizedScalarCall {
                                    suspension_crossing: None,
                                    descriptor_origins: Vec::new(),
                                    access_bindings: Vec::new(),
                                    source: NativeCallOrigin::Authored,
                                    target: NativeCallTarget::Machine(callee_machine),
                                    call_plan: unit_call_plan.clone(),
                                    arguments: vec![LegalizedScalarArgument::Structural {
                                        semantic: StructuralArgument {
                                            place: passed_place,
                                            path: Vec::new(),
                                            access: caller_access,
                                        },
                                        target: TargetStructuralArgument {
                                            opened_referent: None,
                                            place: passed_place,
                                            path: Vec::new(),
                                            root_structural_type: slice_type_id,
                                            structural_type: slice_type_id,
                                            access: caller_access,
                                            shape: descriptor_shape,
                                            source_byte_offset: 0,
                                            fixed_array_length: None,
                                            element_stride: None,
                                            indices: Vec::new(),
                                            source: TargetStructuralArgumentSource::Placement(
                                                descriptor_placement.clone(),
                                            ),
                                            destination: descriptor_placement.clone(),
                                        },
                                        indices: Vec::new(),
                                    }],
                                    result_placement: None,
                                    structural_result: None,
                                    claim_transfers: Vec::new(),
                                    requirement_obligations: Vec::new(),
                                    crash_continuations: Vec::new(),
                                }),
                                work: Vec::new(),
                                effect: no_effect,
                                ownership: Vec::new(),
                            }],
                            terminator: empty_return.clone(),
                        }],
                        structural: Some(caller_contract),
                        provenance: TerminalPsiProvenance::default(),
                    },
                    LegalizedScalarFunction {
                        machine: callee_machine,
                        attachment: None,
                        call_plan: unit_call_plan.clone(),
                        parameters: Vec::new(),
                        entry_block: block_id,
                        blocks: vec![LegalizedScalarBlock {
                            id: block_id,
                            parameters: Vec::new(),
                            structural_parameters: Default::default(),
                            instructions: vec![
                                LegalizedScalarInstruction {
                                    operation: len_op,
                                    result: Some(LegalizedValueDefinition {
                                        value: callee_len_val,
                                        scalar_type: u64_closed,
                                        definition_site: ValueDefinitionSite::Node {
                                            block: block_id,
                                            node: 0,
                                        },
                                    }),
                                    kind: LegalizedScalarInstructionKind::ByteSequenceLength {
                                        source: StructuralArgument {
                                            place: callee_place,
                                            path: Vec::new(),
                                            access: StructuralAccess::SharedBorrow,
                                        },
                                        indices: Vec::new(),
                                        length_byte_offset: 8,
                                    },
                                    work: Vec::new(),
                                    effect: no_effect,
                                    ownership: Vec::new(),
                                },
                                LegalizedScalarInstruction {
                                    operation: sub_op,
                                    result: Some(LegalizedValueDefinition {
                                        value: callee_diff_val,
                                        scalar_type: u64_closed,
                                        definition_site: ValueDefinitionSite::Node {
                                            block: block_id,
                                            node: 1,
                                        },
                                    }),
                                    kind: LegalizedScalarInstructionKind::ExactBinary {
                                        operator: LegalizedExactIntegerOperator::Subtract,
                                        left: callee_len_val,
                                        right: callee_rhs_val,
                                        obligation: sub_obligation,
                                        accepted_fact: sub_digest,
                                    },
                                    work: Vec::new(),
                                    effect: no_effect,
                                    ownership: Vec::new(),
                                },
                            ],
                            terminator: empty_return.clone(),
                        }],
                        structural: Some(callee_contract),
                        provenance: TerminalPsiProvenance::default(),
                    },
                ],
            }
        };

        let make_abi = |machine: MachineId| LegalizedFunctionAbi {
            machine,
            call_plan: unit_call_plan.clone(),
            entry_scalar_codecs: Vec::new(),
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            scalar: None,
            mixed_structural_scalar: None,
            assembly_return: None,
            assembly_register_versions: Vec::new(),
            assembly_hardware_entry: None,
        };
        let make_pub = |machine: MachineId| NativeFunctionPublication {
            machine,
            operation_count: 0,
            sites: Vec::new(),
            byte_literals: Vec::new(),
            call_targets: Vec::new(),
        };
        let publication = NativePublicationFacts::seal(
            vec![make_pub(callee_machine), make_pub(caller_machine)],
            Default::default(),
        )
        .unwrap();
        let empty_reach = ReachableCallableInvocations {
            roots: vec![caller_machine],
            reached_machines: vec![caller_machine],
            invocations: Vec::new(),
            inputs: Vec::new(),
        };
        let legalized_plan = build_legalized_plan(StructuralAccess::SharedBorrow, place_a);
        let execution = NativeExecutionFacts::seal(
            NativeExecutionRoots {
                psi: placeholder.psi,
                optimization_unit: legalized_plan.optimization_unit,
                work_schedule: placeholder.work_schedule,
                selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3u8; 32]),
                budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1)
                    .unwrap(),
                entry: caller_machine,
            },
            std::sync::Arc::new(empty_reach.clone()),
            Vec::new(),
        )
        .unwrap();
        let base_contracts = SelectedProgramContracts::new(
            Default::default(),
            None,
            std::sync::Arc::from([make_abi(callee_machine), make_abi(caller_machine)]),
            publication,
            Some(execution),
        )
        .unwrap()
        .with_entry_exclusions(Vec::new(), &empty_reach);

        let record = InlinedCalleeRecord {
            callee: callee_machine,
            caller: caller_machine,
            call_operation: call_op,
        };

        let run_case = |plan_leg: &LegalizedOperationPlan,
                        include_record: bool,
                        load_offset: u32,
                        base_place: PlaceId,
                        base_param_idx: usize,
                        sub_left_vreg: VirtualRegisterId,
                        rt_len_origin_operand: u16,
                        accesses: Vec<SelectedMemoryAccess>|
         -> Option<ValueId> {
            let mut inlined_sub_prov =
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    operations: vec![call_op],
                    ..Default::default()
                });
            inlined_sub_prov.set_inlined_machine(callee_machine);
            inlined_sub_prov.set_inlined_call_chain(vec![record]);
            inlined_sub_prov.push_inlined_obligation(callee_machine, sub_obligation);

            let v_base = VirtualRegisterId(0);
            let v_ptr = VirtualRegisterId(1);
            let v_len = VirtualRegisterId(2);
            let v_rhs = VirtualRegisterId(3);
            let v_diff = VirtualRegisterId(4);
            let load_id = SelectedInstructionId(10);
            let sub_id = SelectedInstructionId(11);
            let ret_id = SelectedInstructionId(12);

            let caller_fn = SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: caller_machine,
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: accesses,
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_base,
                            scalar_type: u64_scalar,
                            class: gp_class,
                            origin: VirtualRegisterOrigin::StructuralParameter {
                                place: base_place,
                                parameter_index: base_param_idx,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_ptr,
                            scalar_type: u64_scalar,
                            class: gp_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: load_id,
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_len,
                            scalar_type: u64_scalar,
                            class: gp_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: load_id,
                                operand: rt_len_origin_operand,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_rhs,
                            scalar_type: u64_scalar,
                            class: gp_class,
                            origin: VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(99),
                                source_value: callee_rhs_val,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_diff,
                            scalar_type: u64_scalar,
                            class: gp_class,
                            origin: VirtualRegisterOrigin::InstructionResult {
                                instruction: sub_id,
                                source_value: callee_diff_val,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(block_id),
                    instructions: vec![
                        SelectedInstruction {
                            id: load_id,
                            kind: SelectedInstructionKind::Load64Pair {
                                byte_offset: load_offset,
                            },
                            constraint: load_row.key,
                            operands: vec![
                                SelectedOperand {
                                    operand: 0,
                                    virtual_register: v_base,
                                    class: gp_class,
                                    access: RegisterOperandAccess::Use,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                                SelectedOperand {
                                    operand: 1,
                                    virtual_register: if rt_len_origin_operand == 1 {
                                        v_len
                                    } else {
                                        v_ptr
                                    },
                                    class: gp_class,
                                    access: RegisterOperandAccess::Def,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                                SelectedOperand {
                                    operand: 2,
                                    virtual_register: if rt_len_origin_operand == 1 {
                                        v_ptr
                                    } else {
                                        v_len
                                    },
                                    class: gp_class,
                                    access: RegisterOperandAccess::Def,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                            ],
                            implicit_uses: load_row.implicit_uses.clone(),
                            implicit_defs: load_row.implicit_defs.clone(),
                            clobbers: load_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: sub_id,
                            kind: SelectedInstructionKind::ExactSubtractI64 {
                                obligation: sub_obligation,
                                accepted_fact: sub_digest,
                            },
                            constraint: sub_row.key,
                            operands: vec![
                                SelectedOperand {
                                    operand: 0,
                                    virtual_register: sub_left_vreg,
                                    class: gp_class,
                                    access: RegisterOperandAccess::Use,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                                SelectedOperand {
                                    operand: 1,
                                    virtual_register: v_rhs,
                                    class: gp_class,
                                    access: RegisterOperandAccess::Use,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                                SelectedOperand {
                                    operand: 2,
                                    virtual_register: v_diff,
                                    class: gp_class,
                                    access: RegisterOperandAccess::Def,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                            ],
                            implicit_uses: sub_row.implicit_uses.clone(),
                            implicit_defs: sub_row.implicit_defs.clone(),
                            clobbers: sub_row.clobbers.clone(),
                            provenance: inlined_sub_prov,
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: ret_id,
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_row.key,
                            operands: Vec::new(),
                            implicit_uses: ret_row.implicit_uses.clone(),
                            implicit_defs: ret_row.implicit_defs.clone(),
                            clobbers: ret_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            };

            let contracts = if include_record {
                base_contracts.with_inlined_callees(vec![record])
            } else {
                base_contracts.clone()
            };
            let selected_plan = SelectedInstructionPlan {
                contracts: std::sync::Arc::new(contracts),
                psi: plan_leg.psi,
                work_schedule: plan_leg.work_schedule,
                target,
                entry: caller_machine,
                functions: vec![caller_fn].into(),
            };
            let mut report = FactTransportAuditReport::default();
            let tokens = collect_selected_exact_tokens(
                &module,
                plan_leg,
                &selected_plan,
                &OperandDefinitions::default(),
                &[],
                &mut report,
            );
            assert_eq!(tokens.len(), 1);
            assert_eq!(tokens[0].record.machine, callee_machine);
            assert_eq!(tokens[0].record.obligation, sub_obligation);
            if include_record {
                assert_eq!(tokens[0].record.right_value, Some(callee_rhs_val));
            } else {
                assert_eq!(tokens[0].record.right_value, None);
            }
            tokens[0].record.left_value
        };

        let load_id = SelectedInstructionId(10);
        let valid_pair_accesses =
            |place: PlaceId, origin: SelectedMemoryAccessOrigin, off0: u32, off1: u32| {
                vec![
                    SelectedMemoryAccess {
                        instruction: load_id,
                        origin,
                        place,
                        byte_offset: off0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadPlace,
                    },
                    SelectedMemoryAccess {
                        instruction: load_id,
                        origin,
                        place,
                        byte_offset: off1,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadPlace,
                    },
                ]
            };
        let block_origin = SelectedMemoryAccessOrigin::Block(block_id);
        let call_origin = SelectedMemoryAccessOrigin::Operation(call_op);

        // Positive 1: Load64Pair { byte_offset: 0 } operand 2 binds caller 13's
        // paired scratch output to callee 8's value 24 and passes reconciliation.
        let resolved = run_case(
            &legalized_plan,
            true,
            0,
            place_a,
            0,
            VirtualRegisterId(2),
            2,
            valid_pair_accesses(place_a, block_origin, 0, 8),
        );
        assert_eq!(resolved, Some(callee_len_val));
        let upstream = vec![ExactOperationTokenRecord {
            machine: callee_machine,
            operator: ExactArithmeticKind::Subtract,
            obligation: sub_obligation,
            accepted_fact: sub_digest,
            left_value: Some(callee_len_val),
            right_value: Some(callee_rhs_val),
        }];
        let mut clean_report = FactTransportAuditReport::default();
        let selected_valid = vec![super::super::SelectedExactTokenRecord {
            record: ExactOperationTokenRecord {
                machine: callee_machine,
                operator: ExactArithmeticKind::Subtract,
                obligation: sub_obligation,
                accepted_fact: sub_digest,
                left_value: resolved,
                right_value: Some(callee_rhs_val),
            },
            literals: [None, None],
        }];
        let reconcile = reconcile_selected_tokens_with_provenance(
            &upstream,
            &[],
            &OperandDefinitions::default(),
            &[],
            &[],
            selected_valid,
            true,
        );
        clean_report.merge(&reconcile);
        assert!(clean_report.is_clean(true));

        // Positive 2: Load64Pair { byte_offset: 8 } operand 1 with paired access at 16.
        assert_eq!(
            run_case(
                &legalized_plan,
                true,
                8,
                place_a,
                0,
                VirtualRegisterId(2),
                1,
                valid_pair_accesses(place_a, block_origin, 8, 16),
            ),
            Some(callee_len_val)
        );

        // Positive 3: Inlined callee ReadPlace (Operation(call_op), callee_place)
        // paired on caller's base_a register.
        assert_eq!(
            run_case(
                &legalized_plan,
                true,
                0,
                place_a,
                0,
                VirtualRegisterId(2),
                2,
                vec![
                    SelectedMemoryAccess {
                        instruction: load_id,
                        origin: block_origin,
                        place: place_a,
                        byte_offset: 0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadPlace,
                    },
                    SelectedMemoryAccess {
                        instruction: load_id,
                        origin: call_origin,
                        place: callee_place,
                        byte_offset: 8,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadPlace,
                    },
                ],
            ),
            Some(callee_len_val)
        );

        // Negative 1: Changed descriptor on Load64Pair base (place_b instead of place_a).
        assert_eq!(
            run_case(
                &legalized_plan,
                true,
                0,
                place_b,
                1,
                VirtualRegisterId(2),
                2,
                valid_pair_accesses(place_b, block_origin, 0, 8),
            ),
            None
        );

        // Negative 2: Changed descriptor on memory_access.place (place_b on base place_a).
        assert_eq!(
            run_case(
                &legalized_plan,
                true,
                0,
                place_a,
                0,
                VirtualRegisterId(2),
                2,
                valid_pair_accesses(place_b, block_origin, 0, 8),
            ),
            None
        );

        // Negative 3: Changed Load64Pair byte_offset (16 instead of 0).
        assert_eq!(
            run_case(
                &legalized_plan,
                true,
                16,
                place_a,
                0,
                VirtualRegisterId(2),
                2,
                valid_pair_accesses(place_a, block_origin, 0, 8),
            ),
            None
        );

        // Negative 4: Reading operand 1 (ptr at offset 0) instead of operand 2 (len at offset 8).
        assert_eq!(
            run_case(
                &legalized_plan,
                true,
                0,
                place_a,
                0,
                VirtualRegisterId(1),
                2,
                valid_pair_accesses(place_a, block_origin, 0, 8),
            ),
            None
        );

        // Negative 5: Changed memory_access byte_offset (16 instead of 8).
        assert_eq!(
            run_case(
                &legalized_plan,
                true,
                0,
                place_a,
                0,
                VirtualRegisterId(2),
                2,
                valid_pair_accesses(place_a, block_origin, 0, 16),
            ),
            None
        );

        // Negative 6: Missing verified InlinedCalleeRecord.
        assert_eq!(
            run_case(
                &legalized_plan,
                false,
                0,
                place_a,
                0,
                VirtualRegisterId(2),
                2,
                valid_pair_accesses(place_a, block_origin, 0, 8),
            ),
            None
        );

        // Negative 7: Mutable borrow descriptor rejected fail-closed.
        let mutable_plan = build_legalized_plan(StructuralAccess::MutableBorrow, place_a);
        assert_eq!(
            run_case(
                &mutable_plan,
                true,
                0,
                place_a,
                0,
                VirtualRegisterId(2),
                2,
                valid_pair_accesses(place_a, block_origin, 0, 8),
            ),
            None
        );
    }

    #[test]
    fn inlined_exact_arithmetic_verifies_transitive_scalar_binding_and_rejects_unbound_caller_reg()
    {
        let root_machine = MachineId::new(1).unwrap();
        let middle_machine = MachineId::new(2).unwrap();
        let leaf_machine = MachineId::new(3).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let call_mid_op = OperationId::new(10).unwrap();
        let call_leaf_op = OperationId::new(20).unwrap();
        let sub_op = OperationId::new(30).unwrap();
        let root_bound_val = ValueId::new(1).unwrap();
        let root_other_val = ValueId::new(2).unwrap();
        let middle_param_val = ValueId::new(11).unwrap();
        let leaf_param_val = ValueId::new(24).unwrap();
        let leaf_rhs_val = ValueId::new(25).unwrap();
        let leaf_diff_val = ValueId::new(26).unwrap();
        let sub_obligation = ObligationId::new(88).unwrap();
        let sub_digest = AcceptedObligationFactIdentity::from_bytes([0xA5u8; 32]);
        let u64_closed =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_scalar = u64_closed.as_checking();
        let no_effect = EffectLink {
            input: 0,
            output: 0,
        };
        let placeholder = selected_instructions::test_support::placeholder_plan(1);
        let target = placeholder.target;
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let sub_row = env.constraint(keys.add_i64).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gp_class = sub_row.operands[0].class;

        let unit_call_plan = evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let dummy_placement = ValuePlacement {
            shape: ValueShape::for_internal_scalar(u64_scalar).unwrap(),
            locations: vec![ValueLocation::Stack {
                stack_byte_offset: 0,
                value_byte_offset: 0,
                byte_size: 8,
                alignment: 8,
            }],
        };
        let scalar_arg = |value: ValueId| LegalizedScalarArgument::Scalar {
            source: AbstractResult {
                value,
                scalar_type: u64_scalar,
            },
            placement: dummy_placement.clone(),
        };
        let scalar_param = |value: ValueId, position: u32| LegalizedScalarParameter {
            value,
            scalar_type: u64_closed,
            definition_site: ValueDefinitionSite::Node {
                block: block_id,
                node: position,
            },
            placement: dummy_placement.clone(),
        };
        let empty_return = LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(1).unwrap(),
            value: LegalizedScalarReturnValue::Unit,
            work: Vec::new(),
            effect: no_effect,
            ownership: Vec::new(),
        });

        let legalized_plan = LegalizedOperationPlan {
            psi: placeholder.psi,
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_canonical_bytes(
                b"inlined_transitive_scalar",
            ),
            work_schedule: placeholder.work_schedule,
            target,
            profile: None,
            entry: root_machine,
            invariant_scalar_parameters: Default::default(),
            installation_operations: Vec::new(),
            function_abis: std::sync::Arc::from([]),
            borrowed_storage_layouts: Default::default(),
            publication: Default::default(),
            execution: None,
            proved_value_ranges: ProvedValueRanges::empty(),
            scalar_functions: vec![
                LegalizedScalarFunction {
                    machine: root_machine,
                    attachment: None,
                    call_plan: unit_call_plan.clone(),
                    parameters: vec![
                        scalar_param(root_bound_val, 0),
                        scalar_param(root_other_val, 1),
                    ],
                    entry_block: block_id,
                    blocks: vec![LegalizedScalarBlock {
                        id: block_id,
                        parameters: Vec::new(),
                        structural_parameters: Default::default(),
                        instructions: vec![LegalizedScalarInstruction {
                            operation: call_mid_op,
                            result: None,
                            kind: LegalizedScalarInstructionKind::Call(LegalizedScalarCall {
                                suspension_crossing: None,
                                descriptor_origins: Vec::new(),
                                access_bindings: Vec::new(),
                                source: NativeCallOrigin::Authored,
                                target: NativeCallTarget::Machine(middle_machine),
                                call_plan: unit_call_plan.clone(),
                                arguments: vec![scalar_arg(root_bound_val)],
                                result_placement: None,
                                structural_result: None,
                                claim_transfers: Vec::new(),
                                requirement_obligations: Vec::new(),
                                crash_continuations: Vec::new(),
                            }),
                            work: Vec::new(),
                            effect: no_effect,
                            ownership: Vec::new(),
                        }],
                        terminator: empty_return.clone(),
                    }],
                    structural: None,
                    provenance: TerminalPsiProvenance::default(),
                },
                LegalizedScalarFunction {
                    machine: middle_machine,
                    attachment: None,
                    call_plan: unit_call_plan.clone(),
                    parameters: vec![scalar_param(middle_param_val, 0)],
                    entry_block: block_id,
                    blocks: vec![LegalizedScalarBlock {
                        id: block_id,
                        parameters: Vec::new(),
                        structural_parameters: Default::default(),
                        instructions: vec![LegalizedScalarInstruction {
                            operation: call_leaf_op,
                            result: None,
                            kind: LegalizedScalarInstructionKind::Call(LegalizedScalarCall {
                                suspension_crossing: None,
                                descriptor_origins: Vec::new(),
                                access_bindings: Vec::new(),
                                source: NativeCallOrigin::Authored,
                                target: NativeCallTarget::Machine(leaf_machine),
                                call_plan: unit_call_plan.clone(),
                                arguments: vec![scalar_arg(middle_param_val)],
                                result_placement: None,
                                structural_result: None,
                                claim_transfers: Vec::new(),
                                requirement_obligations: Vec::new(),
                                crash_continuations: Vec::new(),
                            }),
                            work: Vec::new(),
                            effect: no_effect,
                            ownership: Vec::new(),
                        }],
                        terminator: empty_return.clone(),
                    }],
                    structural: None,
                    provenance: TerminalPsiProvenance::default(),
                },
                LegalizedScalarFunction {
                    machine: leaf_machine,
                    attachment: None,
                    call_plan: unit_call_plan.clone(),
                    parameters: vec![scalar_param(leaf_param_val, 0)],
                    entry_block: block_id,
                    blocks: vec![LegalizedScalarBlock {
                        id: block_id,
                        parameters: Vec::new(),
                        structural_parameters: Default::default(),
                        instructions: vec![LegalizedScalarInstruction {
                            operation: sub_op,
                            result: Some(LegalizedValueDefinition {
                                value: leaf_diff_val,
                                scalar_type: u64_closed,
                                definition_site: ValueDefinitionSite::Node {
                                    block: block_id,
                                    node: 0,
                                },
                            }),
                            kind: LegalizedScalarInstructionKind::ExactBinary {
                                operator: LegalizedExactIntegerOperator::Subtract,
                                left: leaf_param_val,
                                right: leaf_rhs_val,
                                obligation: sub_obligation,
                                accepted_fact: sub_digest,
                            },
                            work: Vec::new(),
                            effect: no_effect,
                            ownership: Vec::new(),
                        }],
                        terminator: empty_return,
                    }],
                    structural: None,
                    provenance: TerminalPsiProvenance::default(),
                },
            ],
        };

        let make_abi = |machine: MachineId| LegalizedFunctionAbi {
            machine,
            call_plan: unit_call_plan.clone(),
            entry_scalar_codecs: Vec::new(),
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            scalar: None,
            mixed_structural_scalar: None,
            assembly_return: None,
            assembly_register_versions: Vec::new(),
            assembly_hardware_entry: None,
        };
        let make_pub = |machine: MachineId| NativeFunctionPublication {
            machine,
            operation_count: 0,
            sites: Vec::new(),
            byte_literals: Vec::new(),
            call_targets: Vec::new(),
        };
        let publication = NativePublicationFacts::seal(
            vec![
                make_pub(root_machine),
                make_pub(middle_machine),
                make_pub(leaf_machine),
            ],
            Default::default(),
        )
        .unwrap();
        let empty_reach = ReachableCallableInvocations {
            roots: vec![root_machine],
            reached_machines: vec![root_machine],
            invocations: Vec::new(),
            inputs: Vec::new(),
        };
        let execution = NativeExecutionFacts::seal(
            NativeExecutionRoots {
                psi: placeholder.psi,
                optimization_unit: legalized_plan.optimization_unit,
                work_schedule: placeholder.work_schedule,
                selection: optimization_core::OptimizationSelectionIdentity::from_bytes([5u8; 32]),
                budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1)
                    .unwrap(),
                entry: root_machine,
            },
            std::sync::Arc::new(empty_reach.clone()),
            Vec::new(),
        )
        .unwrap();
        let hop1 = InlinedCalleeRecord {
            callee: middle_machine,
            caller: root_machine,
            call_operation: call_mid_op,
        };
        let hop2 = InlinedCalleeRecord {
            callee: leaf_machine,
            caller: middle_machine,
            call_operation: call_leaf_op,
        };
        let contracts = SelectedProgramContracts::new(
            Default::default(),
            None,
            std::sync::Arc::from([
                make_abi(root_machine),
                make_abi(middle_machine),
                make_abi(leaf_machine),
            ]),
            publication,
            Some(execution),
        )
        .unwrap()
        .with_entry_exclusions(Vec::new(), &empty_reach)
        .with_inlined_callees(vec![hop1, hop2]);

        let run_scalar =
            |left_vreg: VirtualRegisterId, chain: Vec<InlinedCalleeRecord>| -> Option<ValueId> {
                let mut prov =
                    SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                        operations: vec![call_mid_op],
                        ..Default::default()
                    });
                prov.set_inlined_machine(leaf_machine);
                prov.set_inlined_call_chain(chain);
                prov.push_inlined_obligation(leaf_machine, sub_obligation);

                let root_fn = SelectedFunction {
                    contracts: std::sync::Arc::new(SelectedFunctionContracts {
                        machine: root_machine,
                        attachment: None,
                        provenance: TerminalPsiProvenance::default(),
                        structural: None,
                        structural_block_parameters: Vec::new(),
                        local_storage_slots: Vec::new(),
                        outgoing_arguments: Vec::new(),
                        calls: Vec::new(),
                        normalized_foreign_calls: Vec::new(),
                        memory_accesses: Vec::new(),
                        boundary_settlements: Vec::new(),
                        virtual_registers: vec![
                            VirtualRegister {
                                id: VirtualRegisterId(0),
                                scalar_type: u64_scalar,
                                class: gp_class,
                                origin: VirtualRegisterOrigin::EntryParameter {
                                    source_value: root_bound_val,
                                    parameter_index: 0,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                            VirtualRegister {
                                id: VirtualRegisterId(1),
                                scalar_type: u64_scalar,
                                class: gp_class,
                                origin: VirtualRegisterOrigin::EntryParameter {
                                    source_value: root_other_val,
                                    parameter_index: 1,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                            VirtualRegister {
                                id: VirtualRegisterId(2),
                                scalar_type: u64_scalar,
                                class: gp_class,
                                origin: VirtualRegisterOrigin::InstructionResult {
                                    instruction: SelectedInstructionId(99),
                                    source_value: leaf_rhs_val,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                            VirtualRegister {
                                id: VirtualRegisterId(3),
                                scalar_type: u64_scalar,
                                class: gp_class,
                                origin: VirtualRegisterOrigin::InstructionResult {
                                    instruction: SelectedInstructionId(10),
                                    source_value: leaf_diff_val,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                        ],
                    }),
                    entry_block: SelectedBlockId(0),
                    blocks: vec![SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(block_id),
                        instructions: vec![SelectedInstruction {
                            id: SelectedInstructionId(10),
                            kind: SelectedInstructionKind::ExactSubtractI64 {
                                obligation: sub_obligation,
                                accepted_fact: sub_digest,
                            },
                            constraint: sub_row.key,
                            operands: vec![
                                SelectedOperand {
                                    operand: 0,
                                    virtual_register: left_vreg,
                                    class: gp_class,
                                    access: RegisterOperandAccess::Use,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                                SelectedOperand {
                                    operand: 1,
                                    virtual_register: VirtualRegisterId(2),
                                    class: gp_class,
                                    access: RegisterOperandAccess::Use,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                                SelectedOperand {
                                    operand: 2,
                                    virtual_register: VirtualRegisterId(3),
                                    class: gp_class,
                                    access: RegisterOperandAccess::Def,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                            ],
                            implicit_uses: sub_row.implicit_uses.clone(),
                            implicit_defs: sub_row.implicit_defs.clone(),
                            clobbers: sub_row.clobbers.clone(),
                            provenance: prov,
                        }],
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(11),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: ret_row.key,
                                operands: Vec::new(),
                                implicit_uses: ret_row.implicit_uses.clone(),
                                implicit_defs: ret_row.implicit_defs.clone(),
                                clobbers: ret_row.clobbers.clone(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(1).unwrap(),
                        },
                    }]
                    .into(),
                };
                let selected_plan = SelectedInstructionPlan {
                    contracts: std::sync::Arc::new(contracts.clone()),
                    psi: legalized_plan.psi,
                    work_schedule: legalized_plan.work_schedule,
                    target,
                    entry: root_machine,
                    functions: vec![root_fn].into(),
                };
                let mut report = FactTransportAuditReport::default();
                let tokens = collect_selected_exact_tokens(
                    &TerminalModule::declarations(),
                    &legalized_plan,
                    &selected_plan,
                    &OperandDefinitions::default(),
                    &[],
                    &mut report,
                );
                assert_eq!(tokens.len(), 1);
                tokens[0].record.left_value
            };

        // Positive: bound root_bound_val translates root -> middle -> leaf_param_val (24).
        assert_eq!(
            run_scalar(VirtualRegisterId(0), vec![hop1, hop2]),
            Some(leaf_param_val)
        );
        // Negative 1: unbound root_other_val rejected fail-closed.
        assert_eq!(run_scalar(VirtualRegisterId(1), vec![hop1, hop2]), None);
        // Negative 2: forged call chain rejected fail-closed.
        let forged_hop2 = InlinedCalleeRecord {
            callee: leaf_machine,
            caller: middle_machine,
            call_operation: OperationId::new(999).unwrap(),
        };
        assert_eq!(
            run_scalar(VirtualRegisterId(0), vec![hop1, forged_hop2]),
            None
        );

        // Negative 3: InstructionScratch claiming a CopyI64 def_id that defines a
        // different register must NOT follow that copy's source register.
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let mut bad_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![call_mid_op],
                ..Default::default()
            });
        bad_prov.set_inlined_machine(leaf_machine);
        bad_prov.set_inlined_call_chain(vec![hop1, hop2]);
        bad_prov.push_inlined_obligation(leaf_machine, sub_obligation);
        let bad_fn = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: root_machine,
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_scalar,
                        class: gp_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: root_bound_val,
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_scalar,
                        class: gp_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: root_other_val,
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        scalar_type: u64_scalar,
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(8),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(3),
                        scalar_type: u64_scalar,
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(8),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(4),
                        scalar_type: u64_scalar,
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(99),
                            source_value: leaf_rhs_val,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(5),
                        scalar_type: u64_scalar,
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(10),
                            source_value: leaf_diff_val,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                instructions: vec![
                    // Instruction 8 copies v0 -> v2 (bound value).
                    SelectedInstruction {
                        id: SelectedInstructionId(8),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: copy_row.key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                class: gp_class,
                                access: RegisterOperandAccess::Use,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(2),
                                class: gp_class,
                                access: RegisterOperandAccess::Def,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    // Instruction 9 actually defines v3 from v1 (unbound value),
                    // even though v3's origin points at instruction 8!
                    SelectedInstruction {
                        id: SelectedInstructionId(9),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: copy_row.key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(1),
                                class: gp_class,
                                access: RegisterOperandAccess::Use,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(3),
                                class: gp_class,
                                access: RegisterOperandAccess::Def,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(10),
                        kind: SelectedInstructionKind::ExactSubtractI64 {
                            obligation: sub_obligation,
                            accepted_fact: sub_digest,
                        },
                        constraint: sub_row.key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(3),
                                class: gp_class,
                                access: RegisterOperandAccess::Use,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(4),
                                class: gp_class,
                                access: RegisterOperandAccess::Use,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: VirtualRegisterId(5),
                                class: gp_class,
                                access: RegisterOperandAccess::Def,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: sub_row.implicit_uses.clone(),
                        implicit_defs: sub_row.implicit_defs.clone(),
                        clobbers: sub_row.clobbers.clone(),
                        provenance: bad_prov,
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(11),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_row.key,
                        operands: Vec::new(),
                        implicit_uses: ret_row.implicit_uses.clone(),
                        implicit_defs: ret_row.implicit_defs.clone(),
                        clobbers: ret_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };
        let bad_plan = SelectedInstructionPlan {
            contracts: std::sync::Arc::new(contracts),
            psi: legalized_plan.psi,
            work_schedule: legalized_plan.work_schedule,
            target,
            entry: root_machine,
            functions: vec![bad_fn].into(),
        };
        let mut report = FactTransportAuditReport::default();
        let bad_tokens = collect_selected_exact_tokens(
            &TerminalModule::declarations(),
            &legalized_plan,
            &bad_plan,
            &OperandDefinitions::default(),
            &[],
            &mut report,
        );
        assert_eq!(bad_tokens.len(), 1);
        assert_eq!(
            bad_tokens[0].record.left_value, None,
            "mismatched CopyI64 def_id must not resolve operand to another copy's source"
        );
    }
}
