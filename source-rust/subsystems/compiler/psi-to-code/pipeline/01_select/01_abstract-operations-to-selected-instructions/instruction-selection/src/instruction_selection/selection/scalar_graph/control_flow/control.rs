// Block terminator lowering, successor edge transport, and branch-suffix fusion planning (`BranchPlan`).

use super::super::arithmetic::scoped_ranges::{BooleanGuard, BooleanGuards};
use super::super::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, RegisterConstraintKey, SelectedBlockId,
    SelectedInstruction, SelectedInstructionKind, SelectedInstructionProvenance, ValueLocation,
    VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::row;
use legalized_operations::{
    LegalizedScalarBlock, LegalizedScalarComparison as Comparison, LegalizedScalarReturnValue,
    LegalizedScalarSuccessor, LegalizedScalarTerminator,
};
use selected_instructions::{SelectedSuccessor, SelectedTerminator};
use selected_instructions::{SelectedValueBinding, SelectedValueTransport};

pub(crate) fn build(
    branch: &BranchPlan<'_>,
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &LegalizedScalarBlock,
    selected_positions: &[usize],
    builder: &mut Builder<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<SelectedTerminator, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let constraints = builder.constraints;
    let keys = constraints;
    match &block.terminator {
        LegalizedScalarTerminator::InvokeNoNormal { .. } => {
            super::super::no_normal::build(function, source, block, builder, environment)
        }
        LegalizedScalarTerminator::ExternalCompletion { .. } => Err(invalid()),
        LegalizedScalarTerminator::EliminateEmpty { psi_edge, work, .. } => {
            // Valid inputs cannot take this edge. Keep a physical trap as
            // a defensive invariant check, without source crash authority.
            let (kind, key) = builder.crash_form()?;
            Ok(SelectedTerminator::EliminateEmpty {
                instruction: terminal(
                    builder,
                    kind,
                    key,
                    &[],
                    SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            edges: vec![*psi_edge],
                            work: work.clone(),
                            ..Default::default()
                        },
                    ),
                )?,
                psi_edge: *psi_edge,
            })
        }
        LegalizedScalarTerminator::Crash {
            psi_edge,
            cause,
            site_guard,
            frontier_lower_bound,
            work,
            ..
        } => {
            let (kind, key) = builder.crash_form()?;
            Ok(SelectedTerminator::Crash {
                instruction: terminal(
                    builder,
                    kind,
                    key,
                    &[],
                    SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            edges: vec![*psi_edge],
                            work: work.clone(),
                            ..Default::default()
                        },
                    ),
                )?,
                psi_edge: *psi_edge,
                cause: *cause,
                site_guard: site_guard.clone(),
                frontier_lower_bound: frontier_lower_bound.clone(),
            })
        }
        LegalizedScalarTerminator::PrivilegeExit {
            psi_edge,
            kind,
            operands,
            restored_registers,
            work,
            ..
        } => {
            if kind.restores_register_block() != restored_registers.is_some() {
                return Err(SelectedInstructionError::custody());
            }
            let key = match kind {
                terminal_psi::PrivilegeExitKind::InterruptReturn => {
                    builder.constraints.privilege_interrupt_return
                }
                terminal_psi::PrivilegeExitKind::InterruptReturnFullContext => {
                    builder.constraints.privilege_interrupt_return_full_context
                }
                terminal_psi::PrivilegeExitKind::SystemReturn => {
                    builder.constraints.privilege_system_return
                }
                terminal_psi::PrivilegeExitKind::SystemReturnFullContext => {
                    builder.constraints.privilege_system_return_full_context
                }
            }
            .ok_or_else(invalid)?;
            let mut selected_operands =
                Vec::with_capacity(operands.len() + usize::from(restored_registers.is_some()));
            for value in operands {
                let (_, register, _, scalar) = builder
                    .resolve(*value)
                    .ok_or_else(SelectedInstructionError::custody)?;
                if !matches!(
                    scalar,
                    semantic_vocabulary::ClosedScalarType::Integer(integer)
                        if !integer.is_address()
                            && integer.bits() == 64
                            && integer.sign() == IntegerSign::Unsigned
                ) {
                    return Err(SelectedInstructionError::custody());
                }
                selected_operands.push(register);
            }
            if let Some(regs) = restored_registers {
                source.structural.as_ref().ok_or_else(invalid)?;
                let root = crate::instruction_selection::selection::reference_input::root_type(
                    source,
                    regs.source,
                )
                .ok_or_else(invalid)?;
                let geometry = crate::instruction_selection::structural_inputs::structural_reference_input::storage_address_geometry(
                    root,
                    &regs.path,
                    source.geometry(),
                )
                .ok_or_else(invalid)?;
                if !crate::instruction_selection::structural_inputs::runtime_indices_match(
                    &regs.indices,
                    &geometry.elements,
                ) || geometry
                    .pointer_slots
                    .iter()
                    .any(|slot| slot.scalar_descriptor)
                {
                    return Err(invalid());
                }
                let address_provenance = SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        edges: vec![*psi_edge],
                        ..Default::default()
                    },
                );
                let pointer = super::super::structural::place_pointer_at_site(
                    builder,
                    address_provenance.clone(),
                    regs.source,
                    0,
                )?;
                let (pointer, leaf) =
                    super::super::structural::runtime_address::cross_references_at_site(
                        builder,
                        address_provenance.clone(),
                        selected_instructions::SelectedMemoryAccessOrigin::Edge(*psi_edge),
                        regs.source,
                        pointer,
                        &regs.indices,
                        &geometry.pointer_slots,
                    )?;
                let pointer = super::super::structural::runtime_address::scale_at_site(
                    builder,
                    address_provenance.clone(),
                    regs.source,
                    geometry.byte_offset,
                    pointer,
                    regs.indices.get(leaf..).ok_or_else(invalid)?,
                )?;
                let address = if geometry.byte_offset == 0 {
                    pointer
                } else {
                    let output = super::super::structural::transport_register(
                        builder,
                        regs.source,
                        geometry.byte_offset,
                    )?;
                    super::super::structural::transport_at_byte_offset(
                        builder,
                        pointer,
                        output,
                        geometry.byte_offset,
                        address_provenance,
                    )?
                };
                super::super::structural::memory_at_origin(
                    builder,
                    selected_instructions::SelectedMemoryAccessOrigin::Edge(*psi_edge),
                    regs.source,
                    geometry.byte_offset,
                    120,
                    selected_instructions::SelectedMemoryAccessRole::ReadPlace,
                )?;
                selected_operands.push(address);
            }
            Ok(SelectedTerminator::PrivilegeExit {
                instruction: terminal(
                    builder,
                    SelectedInstructionKind::RegisterAccess {
                        operation: terminal_psi::RegisterOperation::PrivilegeExit(*kind),
                    },
                    key,
                    &selected_operands,
                    SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            edges: vec![*psi_edge],
                            work: work.clone(),
                            ..Default::default()
                        },
                    ),
                )?,
                psi_edge: *psi_edge,
                kind: *kind,
            })
        }
        LegalizedScalarTerminator::StructuralCase { .. } => {
            super::super::structural_case::build(source, block, selected_positions, builder)
        }
        LegalizedScalarTerminator::Return(returned)
        | LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
            let calls =
                if let LegalizedScalarTerminator::ReturnCleanup { calls, .. } = &block.terminator {
                    if calls.is_empty()
                        || calls
                            .iter()
                            .any(|(owner, _)| owner.edge() != Some(returned.edge))
                    {
                        return Err(invalid());
                    }
                    calls.as_slice()
                } else {
                    &[]
                };
            let scalar = match returned.value {
                LegalizedScalarReturnValue::Structural { .. }
                | LegalizedScalarReturnValue::StructuralParameter { .. }
                | LegalizedScalarReturnValue::SharedDescriptor { .. } => {
                    return super::super::aggregate_return::build(
                        function,
                        source,
                        block,
                        returned,
                        builder,
                        calls,
                        environment,
                    );
                }
                LegalizedScalarReturnValue::Unit => None,
                LegalizedScalarReturnValue::Value { value, scalar_type } => {
                    if let Some(integer) = super::super::wide_integer::is_wide_integer(scalar_type)
                    {
                        return super::super::wide_integer::abi::emit_wide_return(
                            function,
                            source,
                            returned,
                            value,
                            integer,
                            calls,
                            builder,
                            environment,
                        );
                    }
                    Some((value, scalar_type))
                }
            };
            for (owner, call) in calls {
                super::super::cleanup_call::emit(
                    function,
                    source,
                    *owner,
                    call,
                    returned.effect,
                    builder,
                    environment,
                )?;
            }
            let (kind, key, operand, values) = if let Some((value, scalar_type)) = scalar {
                let result = source.call_plan.result.as_ref().ok_or_else(invalid)?;
                let [
                    ValueLocation::Register {
                        register,
                        value_byte_offset: 0,
                        byte_size,
                    },
                ] = result.locations.as_slice()
                else {
                    return Err(invalid());
                };
                if calling_conventions::ValueShape::for_internal_scalar(scalar_type)
                    != Some(result.shape)
                    || *byte_size != result.shape.byte_size
                {
                    return Err(invalid());
                }
                let keys_for_result = if matches!(
                    scalar_type,
                    semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
                ) {
                    keys.return_float.as_slice()
                } else {
                    std::slice::from_ref(&keys.return_i64)
                };
                let key = keys_for_result.iter().copied().find(|key| row(builder.catalog, *key).is_ok_and(|row| matches!(row.operands.as_slice(), [operand] if operand.fixed_view.is_some() && operand.fixed_view == environment.fixed_register_view(*register)))).ok_or_else(invalid)?;
                let output = if calls.is_empty()
                    && matches!(
                        scalar_type,
                        semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
                    )
                    && let Some(reg_keys) = builder.scalar_float_plan.keys
                    && super::super::ieee_float_arithmetic::is_register_float_placement(result)
                    && let Some((vec_input, site, value_type)) =
                        builder.live_float_registers.lookup_with_site(value)
                {
                    if value_type != scalar_type {
                        return Err(invalid());
                    }
                    let output = builder.register(value, site, value_type)?;
                    builder.registers[output.0 as usize].class = reg_keys.float64_class;
                    let (bridge_kind, bridge_key) = reg_keys.arith_bridge_to_float64();
                    let prov = builder.value_provenance(value);
                    builder.emit(bridge_kind, bridge_key, &[vec_input, output], prov)?;
                    output
                } else if calls.is_empty()
                    && matches!(
                        scalar_type,
                        semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
                    )
                    && let Some(reg_keys) = builder.scalar_float_plan.keys
                    && let Some(copy_key) = reg_keys.copy_float64_key
                    && super::super::ieee_float_arithmetic::is_register_float_placement(result)
                    && let Some((_, f64_input, site, value_type)) = builder.resolve_float64(value)
                {
                    if value_type != scalar_type {
                        return Err(invalid());
                    }
                    let output = builder.register(value, site, value_type)?;
                    builder.registers[output.0 as usize].class = reg_keys.float64_class;
                    let prov = builder.value_provenance(value);
                    builder.emit(
                        SelectedInstructionKind::CopyFloat64,
                        copy_key,
                        &[f64_input, output],
                        prov,
                    )?;
                    output
                } else {
                    let (_, input, site, value_type) =
                        builder.resolve(value).ok_or_else(invalid)?;
                    if value_type != scalar_type {
                        return Err(invalid());
                    }
                    if let Some((kind, transfer_key)) =
                        crate::instruction_selection::selection::scalar_call_abi::outgoing_float_transfer(
                            value_type.as_checking(),
                            keys,
                        )
                    {
                        let output = builder.register(value, site, value_type)?;
                        builder.registers[output.0 as usize].class =
                            row(builder.catalog, transfer_key)?
                                .operands
                                .get(1)
                                .ok_or_else(invalid)?
                                .class;
                        let prov = builder.value_provenance(value);
                        builder.emit(kind, transfer_key, &[input, output], prov)?;
                        output
                    } else if builder.instructions.last().is_some_and(|instruction| {
                        matches!(instruction.kind, SelectedInstructionKind::MaterializeI64 { .. })
                            && matches!(instruction.operands.as_slice(), [definition] if definition.virtual_register == input)
                    }) {
                        // This literal can be materialized directly in the required return register.
                        input
                    } else {
                        builder.copy(input, value, site, value_type)?
                    }
                };
                (
                    SelectedInstructionKind::ReturnScalar,
                    key,
                    Some(output),
                    vec![value],
                )
            } else {
                (
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    None,
                    Vec::new(),
                )
            };
            let instruction = terminal(
                builder,
                kind,
                key,
                operand.as_slice(),
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        values,
                        edges: vec![returned.edge],
                        work: returned.work.clone(),
                        ..Default::default()
                    },
                ),
            )?;
            Ok(SelectedTerminator::Return {
                instruction,
                psi_return_edge: returned.edge,
            })
        }
        LegalizedScalarTerminator::Jump {
            successor: next, ..
        } => {
            let successor = successor(source, selected_positions, builder, next)?;
            let instruction = terminal(
                builder,
                SelectedInstructionKind::Jump,
                keys.jump,
                &[],
                Default::default(),
            )?;
            Ok(SelectedTerminator::Jump {
                instruction,
                successor,
            })
        }
        LegalizedScalarTerminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            let base = branch.base.ok_or_else(invalid)?;
            let mut inverted = branch.inverted;
            let not_rows = &branch.guards;
            let comparison = branch.comparison;
            #[derive(Clone, Copy, PartialEq, Eq)]
            enum BranchPredicate {
                Equal,
                LessThan,
                LessOrEqual,
                U64LessOrEqual,
            }
            let (predicate, operand_type) = if let Some(row) = comparison
                && let LegalizedScalarInstructionKind::Compare {
                    predicate,
                    operand_type,
                    ..
                } = row.kind
            {
                if let Some((decided, compare_provenance)) = builder.static_branch_result.take() {
                    let taken = decided ^ inverted;
                    let chosen = if taken { when_true } else { when_false };
                    let successor = successor_with_known_condition(
                        source,
                        selected_positions,
                        builder,
                        chosen,
                        Some((*condition, taken)),
                    )?;
                    let provenance = super::super::boolean_value::merge_static_branch_provenance(
                        compare_provenance,
                        not_rows,
                        *condition,
                    );
                    let instruction = terminal(
                        builder,
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        &[],
                        provenance,
                    )?;
                    return Ok(SelectedTerminator::Jump {
                        instruction,
                        successor,
                    });
                }
                inverted ^= std::mem::take(&mut builder.branch_compare_inverted);
                let branch_predicate = match predicate {
                    Comparison::Equal => BranchPredicate::Equal,
                    Comparison::LessThan => BranchPredicate::LessThan,
                    Comparison::LessOrEqual => BranchPredicate::LessOrEqual,
                };
                (branch_predicate, operand_type)
            } else if let Some(row) = comparison
                && let Some((_, cmp)) = super::super::ieee_float_arithmetic::fusable_branch_compare(
                    row,
                    environment.target(),
                )
            {
                builder.branch_compare_inverted = false;
                builder.static_branch_result = None;
                let u64_type = semantic_vocabulary::ClosedScalarType::Integer(
                    semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                        .map_err(|_| invalid())?,
                );
                match (environment.target().architecture, cmp) {
                    (
                        target::Architecture::Aarch64,
                        semantic_vocabulary::IeeeFloatComparisonOperation::Equal,
                    ) => (
                        BranchPredicate::Equal,
                        semantic_vocabulary::ClosedScalarType::Boolean,
                    ),
                    (
                        target::Architecture::Aarch64,
                        semantic_vocabulary::IeeeFloatComparisonOperation::NotEqual,
                    ) => {
                        inverted = !inverted;
                        (
                            BranchPredicate::Equal,
                            semantic_vocabulary::ClosedScalarType::Boolean,
                        )
                    }
                    (
                        target::Architecture::Aarch64,
                        semantic_vocabulary::IeeeFloatComparisonOperation::Less
                        | semantic_vocabulary::IeeeFloatComparisonOperation::Greater,
                    ) => (BranchPredicate::LessThan, u64_type),
                    (
                        target::Architecture::Aarch64,
                        semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual
                        | semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual,
                    ) => {
                        // On AArch64 `fcmp` sets C=0 || Z=1 iff ordered and lhs <= rhs
                        // (with GreaterOrEqual emitted as swapped `rhs, lhs`). `b.ls`
                        // (`U64LessOrEqual`) is taken for true and `b.hi` (`U64GreaterThan`)
                        // for false/NaN.
                        (BranchPredicate::U64LessOrEqual, u64_type)
                    }
                    (
                        target::Architecture::X86_64,
                        semantic_vocabulary::IeeeFloatComparisonOperation::Less
                        | semantic_vocabulary::IeeeFloatComparisonOperation::Greater,
                    ) => {
                        // On x86-64 `vucomisd`/`vucomiss` sets CF=0 && ZF=0 iff ordered and
                        // lhs > rhs (with Less emitted as swapped `rhs, lhs`). Inverted
                        // `U64LessOrEqual` emits `ja` (`U64GreaterThan`) for true and `jbe`
                        // (`U64LessOrEqual`) for false/NaN.
                        inverted = !inverted;
                        (BranchPredicate::U64LessOrEqual, u64_type)
                    }
                    (
                        target::Architecture::X86_64,
                        semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual
                        | semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual,
                    ) => {
                        // On x86-64 `vucomisd`/`vucomiss` sets CF=0 iff ordered and lhs >= rhs
                        // (with LessOrEqual emitted as swapped `rhs, lhs`). Inverted `U64 <`
                        // emits `jae` (CF=0) for true and `jb` (CF=1) for false/NaN.
                        inverted = !inverted;
                        (BranchPredicate::LessThan, u64_type)
                    }
                    _ => return Err(invalid()),
                }
            } else {
                builder.branch_compare_inverted = false;
                builder.static_branch_result = None;
                let (_, input, _, scalar_type) = builder.resolve(base).ok_or_else(invalid)?;
                if !matches!(
                    scalar_type,
                    semantic_vocabulary::ClosedScalarType::BooleanBits(_)
                ) {
                    return Err(invalid());
                }
                // `MaterializeBoolean*` reads CPU flags without modifying them on
                // both AArch64 (`cset`) and x86-64 (`setcc; movzx`). When it was
                // the very last instruction emitted in this block and defined
                // `base`, reuse those live flags directly instead of re-testing
                // the materialized boolean against zero.
                let live_flag_predicate = builder.instructions.last().and_then(|last| {
                    if last.operands.first().map(|operand| operand.virtual_register) != Some(input) {
                        return None;
                    }
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                    )]
                    match last.kind {
                        SelectedInstructionKind::MaterializeBooleanEqual => Some((
                            BranchPredicate::Equal,
                            semantic_vocabulary::ClosedScalarType::Boolean,
                        )),
                        SelectedInstructionKind::MaterializeBooleanU64LessThan => Some((
                            BranchPredicate::LessThan,
                            semantic_vocabulary::ClosedScalarType::Integer(
                                semantic_vocabulary::ClosedIntegerType::new(
                                    IntegerSign::Unsigned,
                                    64,
                                )
                                .ok()?,
                            ),
                        )),
                        SelectedInstructionKind::MaterializeBooleanI64LessThan => Some((
                            BranchPredicate::LessThan,
                            semantic_vocabulary::ClosedScalarType::Integer(
                                semantic_vocabulary::ClosedIntegerType::new(
                                    IntegerSign::Signed,
                                    64,
                                )
                                .ok()?,
                            ),
                        )),
                        SelectedInstructionKind::MaterializeBooleanU64LessOrEqual => Some((
                            BranchPredicate::U64LessOrEqual,
                            semantic_vocabulary::ClosedScalarType::Integer(
                                semantic_vocabulary::ClosedIntegerType::new(
                                    IntegerSign::Unsigned,
                                    64,
                                )
                                .ok()?,
                            ),
                        )),
                        _ => None,
                    }
                });
                if let Some((pred, ty)) = live_flag_predicate {
                    (pred, ty)
                } else {
                    builder.emit(
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[input],
                        super::super::value_provenance(base),
                    )?;
                    inverted = !inverted;
                    (
                        BranchPredicate::Equal,
                        semantic_vocabulary::ClosedScalarType::Boolean,
                    )
                }
            };
            let branch_provenance = if not_rows.is_empty() {
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        values: vec![*condition],
                        ..Default::default()
                    },
                )
            } else {
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        operations: not_rows.iter().map(|row| row.operation).collect(),
                        values: std::iter::once(base)
                            .chain(not_rows.iter().filter_map(|row| {
                                row.result.as_ref().map(|result_info| result_info.value)
                            }))
                            .collect(),
                        work: not_rows
                            .iter()
                            .flat_map(|row| row.work.iter().copied())
                            .collect(),
                        ..Default::default()
                    },
                )
            };
            let when_true = successor_with_known_condition(
                source,
                selected_positions,
                builder,
                when_true,
                Some((*condition, true)),
            )?;
            let when_false = successor_with_known_condition(
                source,
                selected_positions,
                builder,
                when_false,
                Some((*condition, false)),
            )?;
            let (when_true, when_false) = if inverted {
                (when_false, when_true)
            } else {
                (when_true, when_false)
            };
            let signed = matches!(operand_type, semantic_vocabulary::ClosedScalarType::Integer(integer) if integer.sign() == IntegerSign::Signed);
            // Keep `orig_true` as the taken branch and `orig_false` as the fallthrough
            // so guard clauses and short-circuit `||` chains keep the continuation inline.
            let prefer_branch_on_zero = predicate == BranchPredicate::Equal && !inverted;
            let prefer_greater_or_equal = (predicate == BranchPredicate::LessOrEqual) ^ inverted;
            let kind = match predicate {
                BranchPredicate::Equal if prefer_branch_on_zero => {
                    SelectedInstructionKind::ConditionalBranchZero
                }
                BranchPredicate::Equal => SelectedInstructionKind::ConditionalBranchNonZero,
                BranchPredicate::U64LessOrEqual if inverted => {
                    SelectedInstructionKind::ConditionalBranchU64GreaterThan
                }
                BranchPredicate::U64LessOrEqual => {
                    SelectedInstructionKind::ConditionalBranchU64LessOrEqual
                }
                BranchPredicate::LessThan | BranchPredicate::LessOrEqual
                    if prefer_greater_or_equal && signed =>
                {
                    SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
                }
                BranchPredicate::LessThan | BranchPredicate::LessOrEqual
                    if prefer_greater_or_equal =>
                {
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                }
                BranchPredicate::LessThan | BranchPredicate::LessOrEqual if signed => {
                    SelectedInstructionKind::ConditionalBranchI64LessThan
                }
                BranchPredicate::LessThan | BranchPredicate::LessOrEqual => {
                    SelectedInstructionKind::ConditionalBranchU64LessThan
                }
            };
            let instruction = terminal(
                builder,
                kind,
                keys.conditional_branch,
                &[],
                branch_provenance,
            )?;
            Ok(match predicate {
                BranchPredicate::Equal if prefer_branch_on_zero => {
                    SelectedTerminator::ConditionalBranchZero {
                        instruction,
                        when_zero: when_true,
                        when_nonzero: when_false,
                    }
                }
                BranchPredicate::Equal => SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero: when_false,
                    when_zero: when_true,
                },
                BranchPredicate::U64LessOrEqual if inverted => {
                    SelectedTerminator::ConditionalBranchU64GreaterThan {
                        instruction,
                        when_greater: when_false,
                        when_less_or_equal: when_true,
                    }
                }
                BranchPredicate::U64LessOrEqual => {
                    SelectedTerminator::ConditionalBranchU64LessOrEqual {
                        instruction,
                        when_less_or_equal: when_true,
                        when_greater: when_false,
                    }
                }
                BranchPredicate::LessThan | BranchPredicate::LessOrEqual => {
                    let (when_less, when_not_less) = if predicate == BranchPredicate::LessOrEqual {
                        (when_false, when_true)
                    } else {
                        (when_true, when_false)
                    };
                    if prefer_greater_or_equal {
                        if signed {
                            SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                                instruction,
                                when_not_less,
                                when_less,
                            }
                        } else {
                            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                                instruction,
                                when_not_less,
                                when_less,
                            }
                        }
                    } else if signed {
                        SelectedTerminator::ConditionalBranchI64LessThan {
                            instruction,
                            when_less,
                            when_not_less,
                        }
                    } else {
                        SelectedTerminator::ConditionalBranchU64LessThan {
                            instruction,
                            when_less,
                            when_not_less,
                        }
                    }
                }
            })
        }
    }
}

fn terminal(
    builder: &mut Builder<'_>,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    operands: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
) -> Result<SelectedInstruction, SelectedInstructionError> {
    builder.emit(kind, key, operands, provenance)?;
    builder
        .instructions
        .last()
        .cloned()
        .ok_or(SelectedInstructionError::custody())
}

pub(crate) fn successor(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    selected_positions: &[usize],
    builder: &mut Builder<'_>,
    next: &LegalizedScalarSuccessor,
) -> Result<SelectedSuccessor, SelectedInstructionError> {
    successor_with_known_condition(source, selected_positions, builder, next, None)
}

fn successor_with_known_condition(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    selected_positions: &[usize],
    builder: &mut Builder<'_>,
    next: &LegalizedScalarSuccessor,
    known_condition: Option<(semantic_vocabulary::ValueId, bool)>,
) -> Result<SelectedSuccessor, SelectedInstructionError> {
    let preparation_start = builder.instructions.len();
    builder.block_body_end.get_or_insert(preparation_start);
    let pending_provenance = std::mem::take(&mut builder.pending_provenance);
    let position = source
        .block_index(next.target)
        .and_then(|index| selected_positions.get(index).copied())
        .ok_or(SelectedInstructionError::custody())?;
    let mut promoted_vector_bindings: Vec<selected_instructions::SelectedValueBinding> = Vec::new();
    let mut structural_bindings = Vec::with_capacity(next.structural_bindings.len());
    for binding in &next.structural_bindings {
        let semantic = &binding.semantic;
        if let Some(promoted) = builder
            .transport
            .vector_ssa
            .block_parameter(next.target, semantic.parameter)
            .copied()
        {
            let chunk_count = usize::from(promoted.chunk_count);
            let mut arg_regs = [VirtualRegisterId(0); 2];
            if builder.transport.has_packed_vector(semantic.argument.place) {
                for (chunk_idx, slot) in arg_regs.iter_mut().take(chunk_count).enumerate() {
                    let cursor = (chunk_idx as u32) * promoted.spec.chunk_bytes;
                    *slot = builder
                        .transport
                        .packed_vector_chunk(
                            semantic.argument.place,
                            cursor,
                            promoted.spec.chunk_bytes,
                        )
                        .ok_or_else(SelectedInstructionError::custody)?;
                }
            } else {
                let root_ptr = builder
                    .transport
                    .pointers
                    .iter()
                    .find(|(place, _)| *place == semantic.argument.place)
                    .map(|(_, pointer_reg)| *pointer_reg)
                    .ok_or_else(SelectedInstructionError::custody)?;
                arg_regs = super::super::structural::vector_ssa::load_chunks_from_memory(
                    builder,
                    selected_instructions::SelectedMemoryAccessOrigin::Edge(next.edge),
                    SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            edges: vec![next.edge],
                            ..Default::default()
                        },
                    ),
                    semantic.argument.place,
                    root_ptr,
                    0,
                    promoted.spec,
                )?;
            }
            let scalar_type = super::super::structural::vector_ssa::vector_scalar_type(
                promoted.spec.chunk_bytes,
            )?;
            for chunk_idx in 0..chunk_count {
                let (param_value, param_vreg) = promoted.chunks[chunk_idx];
                promoted_vector_bindings.push(selected_instructions::SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        parameter: param_value,
                        argument: param_value,
                        scalar_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: arg_regs[chunk_idx],
                        parameter: param_vreg,
                    },
                });
            }
            continue;
        }
        let projection = if let Some((_, parameter)) =
                    crate::instruction_selection::selection::address_join_input::join(source, semantic.parameter)
                {
                    crate::instruction_selection::selection::address_join_input::projection(
                        source,
                        next.target,
                        parameter,
                        &semantic.argument,
                        &binding.indices,
                        &builder.transport.pointers,
                        &builder.transport.local_slots,
                        &builder.transport.element_views,
                        &builder.transport.views,
                    )
                } else {
                    let parameter = source
                        .block(next.target)
                        .and_then(|block| block.structural_parameter(semantic.parameter))
                        .ok_or(SelectedInstructionError::custody())?;
                    crate::instruction_selection::selection::aggregate_result_input::block_parameter_transport(
                        source,
                        next.target,
                        parameter,
                        &semantic.argument,
                        &binding.indices,
                        &builder.transport.pointers,
                        &builder.transport.local_slots,
                        &builder.transport.element_views,
                        &builder.transport.views,
                    )
                }
                .ok_or_else(|| {
                    SelectedInstructionError::custody_because(
                        "structural edge argument has no transport from its retained source storage",
                    )
                })?;
        let (transport, source_indices) =
            project_block_storage(builder, next.edge, semantic.argument.place, projection)?;
        structural_bindings.push(selected_instructions::SelectedStructuralBinding {
            semantic: semantic.clone(),
            transport,
            source_indices,
        });
    }
    let mut bindings: Vec<selected_instructions::SelectedValueBinding> = next
            .bindings
            .iter()
            .map(|semantic| {
                let transport = if builder.required_values.contains(&semantic.parameter) {
                    if builder.resolve_wide(semantic.parameter).is_some() {
                        super::super::wide_integer::abi::emit_edge_copy(
                            next.edge,
                            semantic.argument,
                            semantic.parameter,
                            builder,
                        )?;
                        SelectedValueTransport::Unused
                    } else if let Some((cond_val, bool_val)) = known_condition
                        && semantic.argument == cond_val
                        && matches!(semantic.scalar_type,semantic_vocabulary::ScalarType::BooleanBits(_))
                        && builder.resolve(semantic.argument).is_none()
                    {
                        let (_, parameter, _, parameter_type) = builder
                            .resolve(semantic.parameter)
                            .ok_or(SelectedInstructionError::custody())?;
                        if parameter_type.as_checking() != semantic.scalar_type {
                            return Err(SelectedInstructionError::custody());
                        }
                        let argument = VirtualRegisterId(
                            builder
                                .registers
                                .len()
                                .try_into()
                                .map_err(|_| SelectedInstructionError::custody())?,
                        );
                        let instruction = selected_instructions::SelectedInstructionId(
                            builder
                                .instructions
                                .len()
                                .try_into()
                                .map_err(|_| SelectedInstructionError::custody())?,
                        );
                        builder.registers.push(selected_instructions::VirtualRegister {
                            id: argument,
                            scalar_type: semantic.scalar_type,
                            class: builder.class,
                            origin: selected_instructions::VirtualRegisterOrigin::InstructionScratch {
                                instruction,
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        builder.emit_materialize_i64(
                            semantic_vocabulary::IntegerValue::Unsigned(u128::from(bool_val)),
                            argument,
                            SelectedInstructionProvenance::from_data(
                                selected_instructions::SelectedInstructionProvenanceData {
                                    edges: vec![next.edge],
                                    values: vec![semantic.argument],
                                    ..Default::default()
                                },
                            ),
                        )?;
                        SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        }
                    } else if let Some((_, parameter, _, parameter_type)) =
                        builder.resolve_float64(semantic.parameter)
                    {
                        if parameter_type.as_checking() != semantic.scalar_type {
                            return Err(SelectedInstructionError::custody());
                        }
                        let argument = if let Some((_, argument, _, argument_type)) =
                            builder.resolve_float64(semantic.argument)
                        {
                            if argument_type.as_checking() != semantic.scalar_type {
                                return Err(SelectedInstructionError::custody());
                            }
                            argument
                        } else {
                            let (_, gpr_argument, site, argument_type) = builder
                                .resolve(semantic.argument)
                                .ok_or(SelectedInstructionError::custody())?;
                            if argument_type.as_checking() != semantic.scalar_type {
                                return Err(SelectedInstructionError::custody());
                            }
                            let (kind, transfer_key) = crate::instruction_selection::selection::scalar_call_abi::outgoing_float_transfer(
                                argument_type.as_checking(),
                                builder.constraints,
                            )
                            .ok_or(SelectedInstructionError::custody())?;
                            let converted =
                                builder.register(semantic.argument, site, argument_type)?;
                            builder.registers[converted.0 as usize].class =
                                row(builder.catalog, transfer_key)?
                                    .operands
                                    .get(1)
                                    .ok_or(SelectedInstructionError::custody())?
                                    .class;
                            builder.emit(
                                kind,
                                transfer_key,
                                &[gpr_argument, converted],
                                SelectedInstructionProvenance::from_data(
                                    selected_instructions::SelectedInstructionProvenanceData {
                                        edges: vec![next.edge],
                                        values: vec![semantic.argument],
                                        ..Default::default()
                                    },
                                ),
                            )?;
                            converted
                        };
                        SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        }
                    } else {
                        let (_, argument, _, argument_type) = builder
                            .resolve_or_materialize_gpr(semantic.argument)?
                            .ok_or(SelectedInstructionError::custody())?;
                        let (_, parameter, _, parameter_type) = builder
                            .resolve(semantic.parameter)
                            .ok_or(SelectedInstructionError::custody())?;
                        if argument_type.as_checking() != semantic.scalar_type
                            || parameter_type.as_checking() != semantic.scalar_type
                        {
                            return Err(SelectedInstructionError::custody());
                        }
                        SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        }
                    }
                } else {
                    SelectedValueTransport::Unused
                };
                Ok(SelectedValueBinding {
                    semantic: *semantic,
                    transport,
                })
            })
            .collect::<Result<Vec<_>, SelectedInstructionError>>()?;
    bindings.extend(promoted_vector_bindings);
    let successor = SelectedSuccessor {
        structural_case: None,
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        psi_edge: Some(next.edge),
        block: SelectedBlockId(
            u32::try_from(position).map_err(|_| SelectedInstructionError::custody())?,
        ),
        source_target: next.target,
        structural_bindings,
        bindings,
        work: next.work.clone(),
    };
    if preparation_start < builder.instructions.len() {
        let preparation = builder.instructions[preparation_start..].to_vec();
        builder
            .edge_work_at(next.edge)?
            .preparation
            .extend(preparation);
    }
    builder.pending_provenance = pending_provenance;
    Ok(successor)
}

fn project_block_storage(
    builder: &mut Builder<'_>,
    edge: semantic_vocabulary::EdgeId,
    place: semantic_vocabulary::PlaceId,
    projection: crate::instruction_selection::selection::aggregate_result_input::BlockParameterProjection,
) -> Result<
    (
        selected_instructions::SelectedStructuralTransport,
        Vec<legalized_operations::LegalizedRuntimeIndexOperand>,
    ),
    SelectedInstructionError,
> {
    use selected_instructions::{SelectedAddressBase, SelectedStructuralTransport};
    let mut transport = projection.transport;
    if transport == SelectedStructuralTransport::Unused
        || (projection.pointer_slots.is_empty()
            && projection.indices.is_empty()
            && projection.base_byte_offset.is_none())
    {
        return Ok((transport, Vec::new()));
    }
    let mut base = match transport {
        SelectedStructuralTransport::Address { base, .. }
        | SelectedStructuralTransport::ScalarReference { base, .. } => base,
        SelectedStructuralTransport::WholeValue { argument, .. } => {
            SelectedAddressBase::Register(argument)
        }
        _ => return Err(SelectedInstructionError::custody()),
    };
    let provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            edges: vec![edge],
            ..Default::default()
        },
    );
    let mut pointer = match base {
        SelectedAddressBase::Register(pointer) => pointer,
        SelectedAddressBase::Local(slot) => {
            let pointer = super::super::structural::transport_register(builder, place, 0)?;
            builder.emit_local_frame_address(slot, pointer, provenance.clone())?;
            pointer
        }
    };
    if let Some(offset) = projection.base_byte_offset {
        let output = super::super::structural::transport_register(builder, place, 0)?;
        builder.emit_byte_view_address(pointer, offset, output, provenance.clone())?;
        pointer = output;
    }
    let (pointer, tail_start) =
        super::super::structural::runtime_address::cross_references_at_site(
            builder,
            provenance.clone(),
            selected_instructions::SelectedMemoryAccessOrigin::Edge(edge),
            place,
            pointer,
            &projection.indices,
            &projection.pointer_slots,
        )?;
    let source_indices = projection
        .indices
        .get(tail_start..)
        .ok_or(SelectedInstructionError::custody())?;
    let pointer = super::super::structural::runtime_address::scale_at_site(
        builder,
        provenance,
        place,
        0,
        pointer,
        source_indices,
    )?;
    base = SelectedAddressBase::Register(pointer);
    match &mut transport {
        SelectedStructuralTransport::Address {
            base: destination, ..
        }
        | SelectedStructuralTransport::ScalarReference {
            base: destination, ..
        } => *destination = base,
        SelectedStructuralTransport::WholeValue { argument, .. } => *argument = pointer,
        _ => return Err(SelectedInstructionError::custody()),
    }
    Ok((transport, source_indices.to_vec()))
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum InstructionUseState {
    #[default]
    None,
    One {
        block: semantic_vocabulary::BlockId,
        instruction_index: usize,
    },
    Multiple,
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum TerminatorUseState {
    #[default]
    None,
    One(semantic_vocabulary::BlockId),
    Multiple,
}

#[derive(Clone, Copy, Default)]
struct ValueUseSummary {
    instructions: InstructionUseState,
    terminators: TerminatorUseState,
}

pub(crate) struct BranchUseSummary {
    by_value: Vec<ValueUseSummary>,
}

impl BranchUseSummary {
    pub(crate) fn analyze(
        source: &legalized_operations::LegalizedScalarFunction,
        is_required: impl Fn(semantic_vocabulary::ValueId) -> bool,
    ) -> Self {
        if !source.blocks.iter().any(|block| {
            matches!(
                block.terminator,
                LegalizedScalarTerminator::Conditional { .. }
            )
        }) {
            return Self {
                by_value: Vec::new(),
            };
        }
        let mut summary = Self {
            by_value: Vec::new(),
        };
        for owner in &source.blocks {
            for (instruction_index, consumer) in owner.instructions.iter().enumerate() {
                if !crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar_with(
                    consumer,
                    &is_required,
                ) {
                    consumer.visit_scalar_operands(|value| {
                        summary.record_instruction_use(value, owner.id, instruction_index);
                    });
                }
            }
            visit_terminator_required_values(&owner.terminator, &is_required, |value| {
                summary.record_terminator_use(value, owner.id);
            });
        }
        summary
    }

    fn slot_mut(&mut self, value: semantic_vocabulary::ValueId) -> &mut ValueUseSummary {
        let value_index = value.get() as usize;
        if value_index >= self.by_value.len() {
            self.by_value
                .resize(value_index + 1, ValueUseSummary::default());
        }
        &mut self.by_value[value_index]
    }

    fn record_instruction_use(
        &mut self,
        value: semantic_vocabulary::ValueId,
        block: semantic_vocabulary::BlockId,
        instruction_index: usize,
    ) {
        let slot = self.slot_mut(value);
        slot.instructions = match slot.instructions {
            InstructionUseState::None => InstructionUseState::One {
                block,
                instruction_index,
            },
            InstructionUseState::One {
                block: existing_block,
                instruction_index: existing_index,
            } if existing_block == block && existing_index == instruction_index => {
                slot.instructions
            }
            InstructionUseState::One { .. } | InstructionUseState::Multiple => {
                InstructionUseState::Multiple
            }
        };
    }

    fn record_terminator_use(
        &mut self,
        value: semantic_vocabulary::ValueId,
        block: semantic_vocabulary::BlockId,
    ) {
        let slot = self.slot_mut(value);
        slot.terminators = match slot.terminators {
            TerminatorUseState::None => TerminatorUseState::One(block),
            TerminatorUseState::One(existing_block) if existing_block == block => slot.terminators,
            TerminatorUseState::One(_) | TerminatorUseState::Multiple => {
                TerminatorUseState::Multiple
            }
        };
    }

    fn has_external_live_use(
        &self,
        value: semantic_vocabulary::ValueId,
        block: semantic_vocabulary::BlockId,
        next_live_position: usize,
        plan_starts_at_end: bool,
    ) -> bool {
        let Some(slot) = self.by_value.get(value.get() as usize) else {
            return false;
        };
        let has_other_instruction = match slot.instructions {
            InstructionUseState::None => false,
            InstructionUseState::One {
                block: use_block,
                instruction_index,
            } => use_block != block || instruction_index != next_live_position,
            InstructionUseState::Multiple => true,
        };
        if has_other_instruction {
            return true;
        }
        match slot.terminators {
            TerminatorUseState::None => false,
            TerminatorUseState::One(use_block) => !(plan_starts_at_end && use_block == block),
            TerminatorUseState::Multiple => true,
        }
    }

    fn value_only_consumed_by(
        &self,
        block: semantic_vocabulary::BlockId,
        consumer_index: usize,
        value: semantic_vocabulary::ValueId,
    ) -> bool {
        let Some(slot) = self.by_value.get(value.get() as usize) else {
            return true;
        };
        if slot.terminators != TerminatorUseState::None {
            return false;
        }
        if slot.instructions == InstructionUseState::Multiple {
            return false;
        }
        if let InstructionUseState::One {
            block: use_block,
            instruction_index,
        } = slot.instructions
        {
            return use_block == block && instruction_index == consumer_index;
        }
        true
    }
}

fn visit_successor_required_values(
    successor: &LegalizedScalarSuccessor,
    is_required: &impl Fn(semantic_vocabulary::ValueId) -> bool,
    visit: &mut impl FnMut(semantic_vocabulary::ValueId),
) {
    for binding in &successor.bindings {
        if is_required(binding.parameter) {
            visit(binding.argument);
        }
    }
    for binding in &successor.structural_bindings {
        super::super::arithmetic::integer_arithmetic::visit_path_runtime_indices(
            &binding.semantic.argument.path,
            visit,
        );
        for index in &binding.indices {
            visit(index.operand.value);
        }
    }
}

fn visit_terminator_required_values(
    terminator: &LegalizedScalarTerminator,
    is_required: &impl Fn(semantic_vocabulary::ValueId) -> bool,
    mut visit: impl FnMut(semantic_vocabulary::ValueId),
) {
    for (_, call) in terminator.cleanup_calls() {
        super::super::arithmetic::integer_arithmetic::visit_call_values(call, &mut visit);
    }
    match terminator {
        LegalizedScalarTerminator::Jump { successor, .. } => {
            visit_successor_required_values(successor, is_required, &mut visit);
        }
        LegalizedScalarTerminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            visit(*condition);
            visit_successor_required_values(when_true, is_required, &mut visit);
            visit_successor_required_values(when_false, is_required, &mut visit);
        }
        LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
            super::super::arithmetic::integer_arithmetic::visit_call_values(call, &mut visit);
        }
        LegalizedScalarTerminator::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments {
                visit(argument.source.source_value());
            }
            for argument in structural_arguments {
                super::super::arithmetic::integer_arithmetic::visit_path_runtime_indices(
                    &argument.path,
                    &mut visit,
                );
            }
        }
        LegalizedScalarTerminator::EliminateEmpty { path, .. } => {
            super::super::arithmetic::integer_arithmetic::visit_path_runtime_indices(
                path, &mut visit,
            );
        }
        LegalizedScalarTerminator::Crash { .. } => {}
        LegalizedScalarTerminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for &operand in operands {
                visit(operand);
            }
            if let Some(regs) = restored_registers {
                super::super::arithmetic::integer_arithmetic::visit_path_runtime_indices(
                    &regs.path, &mut visit,
                );
                for index in &regs.indices {
                    visit(index.operand.value);
                }
            }
        }
        LegalizedScalarTerminator::StructuralCase {
            path,
            cases,
            indices,
            ..
        } => {
            super::super::arithmetic::integer_arithmetic::visit_path_runtime_indices(
                path, &mut visit,
            );
            for index in indices {
                visit(index.operand.value);
            }
            for case in cases {
                for binding in &case.structural_bindings {
                    super::super::arithmetic::integer_arithmetic::visit_path_runtime_indices(
                        &binding.semantic.argument.path,
                        &mut visit,
                    );
                    for index in &binding.indices {
                        visit(index.operand.value);
                    }
                }
            }
        }
        LegalizedScalarTerminator::Return(returned)
        | LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
            if let LegalizedScalarReturnValue::Value { value, .. } = returned.value {
                visit(value);
            }
        }
    }
}

/// Walk backward from the branch condition. An extra live use stops folding at
/// that result, but later negations can still use the branch flags. Dead pure
/// scalar instructions (such as proof-only `BooleanNot` in a false successor)
/// will not be emitted and do not prevent fusing the comparison.
#[cfg(test)]
pub(crate) fn branch_suffix_start(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &LegalizedScalarBlock,
    is_required: impl Fn(semantic_vocabulary::ValueId) -> bool,
) -> usize {
    plan_branch(
        &BooleanGuards::analyze(source),
        source,
        block,
        None,
        is_required,
        &mut Vec::new(),
    )
    .start
}

/// The choice of which operations a branch absorbs depends on the complete
/// live-use set. Keep that decision with the polarity and original rows so
/// neither instruction selection nor provenance emission repeats the proof.
#[derive(Default)]
pub(crate) struct BranchPlan<'a> {
    pub(crate) start: usize, // First instruction index absorbed into the branch suffix; `block.instructions.len()` if none.
    pub(crate) materialized_compare: Option<usize>, // Last live `Compare(LessOrEqual)` before `start` whose flags can still be reused.
    base: Option<semantic_vocabulary::ValueId>, // Underlying Boolean value tested after stripping `guards`.
    inverted: bool, // Accumulated polarity flip from absorbed `BooleanNot` / `BooleanGuard` rows.
    comparison: Option<&'a legalized_operations::LegalizedScalarInstruction>, // Fused integer or float comparison at `start`, if any.
    guards: Vec<&'a legalized_operations::LegalizedScalarInstruction>, // Absorbed `BooleanNot` / `BooleanGuard` rows in source order.
}

#[cfg(test)]
pub(crate) fn plan_branch<'a>(
    guards: &BooleanGuards,
    source: &legalized_operations::LegalizedScalarFunction,
    block: &'a LegalizedScalarBlock,
    float_branch_target: Option<target::NativeTarget>,
    is_required: impl Fn(semantic_vocabulary::ValueId) -> bool,
    absorbed_constants: &mut Vec<semantic_vocabulary::OperationId>,
) -> BranchPlan<'a> {
    if !matches!(
        block.terminator,
        LegalizedScalarTerminator::Conditional { .. }
    ) {
        return BranchPlan {
            start: block.instructions.len(),
            ..Default::default()
        };
    }
    let uses = BranchUseSummary::analyze(source, &is_required);
    plan_branch_with_uses(
        guards,
        &uses,
        block,
        float_branch_target,
        is_required,
        absorbed_constants,
    )
}

pub(crate) fn plan_branch_with_uses<'a>(
    guards: &BooleanGuards,
    uses: &BranchUseSummary,
    block: &'a LegalizedScalarBlock,
    float_branch_target: Option<target::NativeTarget>,
    is_required: impl Fn(semantic_vocabulary::ValueId) -> bool,
    absorbed_constants: &mut Vec<semantic_vocabulary::OperationId>,
) -> BranchPlan<'a> {
    let mut plan = BranchPlan {
        start: block.instructions.len(),
        ..Default::default()
    };
    let LegalizedScalarTerminator::Conditional {
        condition,
        when_true,
        when_false,
        ..
    } = &block.terminator
    else {
        return plan;
    };
    // Scalar Boolean bindings of `*condition` on `when_true` / `when_false`
    // (short-circuit `&&` / `||` joins) materialize constant `1` / `0` on the
    // taken/fallthrough edge bridge without keeping `*condition` in a register.
    // Non-Boolean bindings, structural index uses, or edge cleanup calls that
    // consume `*condition` still prevent fusion.
    if [when_true, when_false].into_iter().any(|edge| {
        edge.bindings.iter().any(|binding| {
            is_required(binding.parameter)
                && binding.argument == *condition
                && !matches!(
                    binding.scalar_type,
                    semantic_vocabulary::ScalarType::BooleanBits(_)
                )
        }) || edge.structural_bindings.iter().any(|binding| {
            binding
                .indices
                .iter()
                .any(|index| index.operand.value == *condition)
                || binding.semantic.argument.path.iter().any(|segment| {
                    segment
                        .runtime_index()
                        .is_some_and(|(index, _)| index == *condition)
                })
        }) || edge.cleanup_calls.iter().any(|(_, call)| {
            let mut uses_condition = false;
            super::super::arithmetic::integer_arithmetic::visit_call_values(call, &mut |value| {
                if value == *condition {
                    uses_condition = true;
                }
            });
            uses_condition
        })
    }) {
        plan.base = Some(*condition);
        plan.materialized_compare =
            materialized_branch_compare_index(block, plan.start, *condition, &[], &is_required);
        return plan;
    }
    let mut required = *condition;
    let mut next_live_position = block.instructions.len();
    let first_literal = absorbed_constants.len();
    for (position, row) in block.instructions.iter().enumerate().rev() {
        let Some(result) = row.result else { break };
        if result.value != required {
            if crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar_with(
                row,
                &is_required,
            ) || absorbed_constants[first_literal..].contains(&row.operation)
            {
                continue;
            }
            break;
        }
        let (preceding, literal, invert) = if let Some(BooleanGuard {
            operand,
            constant,
            constant_operation,
            invert,
        }) = guards.get(row)
        {
            (Some(operand), Some((constant, constant_operation)), invert)
        } else {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            match &row.kind {
                LegalizedScalarInstructionKind::Compare {
                    operand_type,
                    right_operand_type,
                    ..
                } if operand_type == right_operand_type
                    && !matches!(operand_type, semantic_vocabulary::ClosedScalarType::Integer(integer) if integer.bits() > 64) =>
                {
                    (None, None, false)
                }
                LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                    if float_branch_target.is_some_and(|target| {
                        super::super::ieee_float_arithmetic::fusable_branch_compare(row, target)
                            .is_some()
                    }) =>
                {
                    (None, None, false)
                }
                LegalizedScalarInstructionKind::BooleanNot { operand }
                    if matches!(
                        result.scalar_type,
                        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
                    ) =>
                {
                    (Some(*operand), None, true)
                }
                _ => break,
            }
        };
        if uses.has_external_live_use(
            required,
            block.id,
            next_live_position,
            plan.start == block.instructions.len(),
        ) {
            break;
        }
        if let Some((value, operation)) = literal
            && uses.value_only_consumed_by(block.id, position, value)
        {
            absorbed_constants.push(operation);
        }
        plan.start = position;
        let Some(operand) = preceding else {
            plan.comparison = Some(row);
            break;
        };
        plan.inverted ^= invert;
        plan.guards.push(row);
        next_live_position = position;
        required = operand;
    }
    if plan.guards.len() > 1 {
        plan.guards.reverse();
    }
    plan.base = Some(required);
    if plan.comparison.is_none() {
        plan.materialized_compare = materialized_branch_compare_index(
            block,
            plan.start,
            required,
            &absorbed_constants[first_literal..],
            &is_required,
        );
    }
    plan
}

/// The last live operation before the selected suffix may already leave
/// reusable comparison flags, even when the result has another live use.
fn materialized_branch_compare_index(
    block: &LegalizedScalarBlock,
    suffix_start: usize,
    base: semantic_vocabulary::ValueId,
    absorbed_constants: &[semantic_vocabulary::OperationId],
    is_required: &impl Fn(semantic_vocabulary::ValueId) -> bool,
) -> Option<usize> {
    let (index, row) = block.instructions[..suffix_start]
        .iter()
        .enumerate()
        .rev()
        .find(|(_, row)| {
            !crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar_with(
                row,
                is_required,
            ) && !absorbed_constants.contains(&row.operation)
        })?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match row.kind {
        LegalizedScalarInstructionKind::Compare {
            predicate: Comparison::LessOrEqual,
            operand_type,
            right_operand_type,
            ..
        } if operand_type == right_operand_type
            && row.result.is_some_and(|result| result.value == base) =>
        {
            Some(index)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{BooleanGuard, BooleanGuards, branch_suffix_start};
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
    use crate::instruction_selection::selection::value_transport;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::*;
    use operation_operands::values::ValueBinding;
    use semantic_vocabulary::{
        BlockId, ClosedScalarType, EdgeId, IntegerSign, IntegerType, MachineId, OperationId,
        ScalarType, ValueId,
    };
    use target_lowering::test_support::HOST;

    #[test]
    fn branch_suffix_start_fuses_compare_when_successor_binding_is_unused() {
        let i64_ty = ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap(),
        );
        let bool_ty = ClosedScalarType::Boolean;
        let v_lhs = ValueId::new(1).unwrap();
        let v_rhs = ValueId::new(2).unwrap();
        let v_cond = ValueId::new(3).unwrap();
        let v_param = ValueId::new(4).unwrap();
        let effect = operation_evidence::provenance::EffectLink {
            input: 0,
            output: 0,
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(HOST()),
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap();
        let make_block = |unused_binding_target_used: bool| LegalizedScalarBlock {
            id: BlockId::new(1).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: v_cond,
                    scalar_type: bool_ty,
                    definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    },
                }),
                kind: LegalizedScalarInstructionKind::Compare {
                    predicate: LegalizedScalarComparison::LessOrEqual,
                    operand_type: i64_ty,
                    right_operand_type: i64_ty,
                    left: v_lhs,
                    right: v_rhs,
                },
                work: vec![],
                effect,
                ownership: vec![],
            }],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond,
                when_true: LegalizedScalarSuccessor {
                    edge: EdgeId::new(1).unwrap(),
                    target: BlockId::new(2).unwrap(),
                    bindings: vec![ValueBinding {
                        parameter: v_param,
                        argument: v_cond,
                        scalar_type: ScalarType::Boolean,
                    }],
                    structural_bindings: vec![],
                    work: vec![],
                    cleanup_calls: vec![],
                },
                when_false: LegalizedScalarSuccessor {
                    edge: EdgeId::new(2).unwrap(),
                    target: BlockId::new(3).unwrap(),
                    bindings: if unused_binding_target_used {
                        vec![ValueBinding {
                            parameter: v_param,
                            argument: v_lhs,
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Signed, 64).unwrap(),
                            ),
                        }]
                    } else {
                        vec![]
                    },
                    structural_bindings: vec![],
                    work: vec![],
                    cleanup_calls: vec![],
                },
                effect,
                ownership: vec![],
            },
        };
        let block = make_block(false);
        let function = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: vec![],
            entry_block: BlockId::new(1).unwrap(),
            structural: None,
            blocks: vec![block.clone()],
        };
        let geometry = NativeGeometry::new(&[], HOST()).unwrap();
        let source = NativeFunction::new(&function, &geometry);

        // Positive: `v_param` is unused in the join block, so `Compare(LessOrEqual)` fuses into the branch suffix.
        assert_eq!(branch_suffix_start(&source, &block, |_| false), 0);

        // Positive (short-circuit): `v_param` is required, and `v_cond` is only forwarded as a
        // `Boolean` binding on `when_true`, so Stage 05 materializes `1` on that edge and fuses `Compare`.
        assert_eq!(
            branch_suffix_start(&source, &block, |value_id| value_id == v_param),
            0
        );

        // Negative: when another block reads `v_cond` directly outside the conditional edge bindings,
        // `Compare` must materialize the boolean value first.
        let mut with_external_use = function.clone();
        with_external_use.blocks.push(LegalizedScalarBlock {
            id: BlockId::new(2).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![LegalizedScalarInstruction {
                operation: OperationId::new(2).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: ValueId::new(5).unwrap(),
                    scalar_type: bool_ty,
                    definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    },
                }),
                kind: LegalizedScalarInstructionKind::BooleanNot { operand: v_cond },
                work: vec![],
                effect,
                ownership: vec![],
            }],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(3).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: ValueId::new(5).unwrap(),
                    scalar_type: bool_ty,
                },
                work: vec![],
                effect,
                ownership: vec![],
            }),
        });
        let external_source = NativeFunction::new(&with_external_use, &geometry);
        let v_ext = ValueId::new(5).unwrap();
        assert_eq!(
            branch_suffix_start(&external_source, &block, |value_id| value_id == v_param
                || value_id == v_ext),
            1
        );
    }

    #[test]
    fn branch_suffix_start_fuses_compare_when_false_branch_boolean_not_is_dead() {
        let i64_ty = ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap(),
        );
        let bool_ty = ClosedScalarType::Boolean;
        let v_lhs = ValueId::new(1).unwrap();
        let v_rhs = ValueId::new(2).unwrap();
        let v_cond = ValueId::new(3).unwrap();
        let v_not = ValueId::new(4).unwrap();
        let effect = operation_evidence::provenance::EffectLink {
            input: 0,
            output: 0,
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(HOST()),
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap();
        let build = |return_not: bool| {
            let entry = LegalizedScalarBlock {
                id: BlockId::new(1).unwrap(),
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![LegalizedScalarInstruction {
                    operation: OperationId::new(1).unwrap(),
                    result: Some(LegalizedValueDefinition {
                        value: v_cond,
                        scalar_type: bool_ty,
                        definition_site:
                            operation_evidence::provenance::ValueDefinitionSite::Node {
                                block: BlockId::new(1).unwrap(),
                                node: 0,
                            },
                    }),
                    kind: LegalizedScalarInstructionKind::Compare {
                        predicate: LegalizedScalarComparison::LessThan,
                        operand_type: i64_ty,
                        right_operand_type: i64_ty,
                        left: v_lhs,
                        right: v_rhs,
                    },
                    work: vec![],
                    effect,
                    ownership: vec![],
                }],
                terminator: LegalizedScalarTerminator::Conditional {
                    condition: v_cond,
                    when_true: LegalizedScalarSuccessor {
                        target: BlockId::new(2).unwrap(),
                        edge: EdgeId::new(1).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                        cleanup_calls: vec![],
                    },
                    when_false: LegalizedScalarSuccessor {
                        target: BlockId::new(3).unwrap(),
                        edge: EdgeId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                        cleanup_calls: vec![],
                    },
                    effect,
                    ownership: vec![],
                },
            };
            let true_block = LegalizedScalarBlock {
                id: BlockId::new(2).unwrap(),
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(3).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_lhs,
                        scalar_type: i64_ty,
                    },
                    work: vec![],
                    effect,
                    ownership: vec![],
                }),
            };
            let false_block = LegalizedScalarBlock {
                id: BlockId::new(3).unwrap(),
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![LegalizedScalarInstruction {
                    operation: OperationId::new(2).unwrap(),
                    result: Some(LegalizedValueDefinition {
                        value: v_not,
                        scalar_type: bool_ty,
                        definition_site:
                            operation_evidence::provenance::ValueDefinitionSite::Node {
                                block: BlockId::new(3).unwrap(),
                                node: 0,
                            },
                    }),
                    kind: LegalizedScalarInstructionKind::BooleanNot { operand: v_cond },
                    work: vec![],
                    effect,
                    ownership: vec![],
                }],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(4).unwrap(),
                    value: if return_not {
                        LegalizedScalarReturnValue::Value {
                            value: v_not,
                            scalar_type: bool_ty,
                        }
                    } else {
                        LegalizedScalarReturnValue::Value {
                            value: v_rhs,
                            scalar_type: i64_ty,
                        }
                    },
                    work: vec![],
                    effect,
                    ownership: vec![],
                }),
            };
            LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan: call_plan.clone(),
                parameters: vec![],
                entry_block: BlockId::new(1).unwrap(),
                structural: None,
                blocks: vec![entry, true_block, false_block],
            }
        };

        let geometry = NativeGeometry::new(&[], HOST()).unwrap();
        // Positive: dead `BooleanNot(v_cond)` in the false block is not required and does not block branch fusion.
        let dead_fn = build(false);
        let dead_req = value_transport::required_values(&dead_fn, &[], Default::default());
        assert!(!dead_req.contains(&v_not));
        let dead_src = NativeFunction::new(&dead_fn, &geometry);
        assert_eq!(
            branch_suffix_start(&dead_src, &dead_fn.blocks[0], |value_id| dead_req
                .contains(&value_id)),
            0
        );

        // Negative: live `BooleanNot(v_cond)` returned by the false block keeps `v_cond` materialized.
        let live_fn = build(true);
        let live_req = value_transport::required_values(&live_fn, &[], Default::default());
        assert!(live_req.contains(&v_not));
        let live_src = NativeFunction::new(&live_fn, &geometry);
        assert_eq!(
            branch_suffix_start(&live_src, &live_fn.blocks[0], |value_id| live_req
                .contains(&value_id)),
            1
        );
    }

    #[test]
    fn full_context_privilege_exit_selects_register_block_pointer_and_read_access_on_x86_64() {
        use crate::instruction_selection::selection::construction::scalar_graph::structural::access_lifecycles::tests::with_builder;
        use calling_conventions::{ValueLocation, ValuePlacement, ValueShape};
        use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
        use semantic_vocabulary::{
            ClosedIntegerType, ClosedScalarType, PlaceId, ServiceId, StructuralPlaceKind,
            StructuralTypeId,
        };
        use structural_storage::structural_type_catalog::StructuralTypeCatalog;
        use target::NativeTarget;
        use target_vocabulary::TargetStructuralParameter;
        use terminal_psi::{
            ArrayExtent, PrivilegeExitKind, StructuralAccess, StructuralMultiplicity,
            StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalIdentityIndex,
        };

        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_closed =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let regs_ty = StructuralTypeId::new(2).unwrap();
        let types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: elem_ty,
                identity: TerminalIdentityIndex(1),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: regs_ty,
                identity: TerminalIdentityIndex(2),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::FixedArray {
                    element: elem_ty,
                    length: ArrayExtent::Literal(15),
                },
            },
        ];
        let regs_place = PlaceId::new(1).unwrap();
        let edge = EdgeId::new(1).unwrap();
        let make_function = |kind: PrivilegeExitKind, with_regs: bool| {
            let operands: Vec<ValueId> = (1..=kind.input_count() as u64)
                .map(|raw_id| ValueId::new(raw_id).unwrap())
                .collect();
            let block = LegalizedScalarBlock {
                id: BlockId::new(1).unwrap(),
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![],
                terminator: LegalizedScalarTerminator::PrivilegeExit {
                    psi_edge: edge,
                    machine_control: ServiceId::new(1).unwrap(),
                    interrupt_control: ServiceId::new(2).unwrap(),
                    kind,
                    operands,
                    restored_registers: with_regs.then(|| LegalizedPrivilegeExitRegisters {
                        source: regs_place,
                        access: StructuralAccess::SharedBorrow,
                        path: vec![],
                        indices: vec![],
                    }),
                    work: vec![],
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![],
                },
            };
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(NativeTarget::linux_x64()),
                &CallSignature {
                    parameters: vec![],
                    result: None,
                },
            )
            .unwrap();
            let semantic_param = StructuralParameterDeclaration {
                place: regs_place,
                position: 0,
                structural_type: regs_ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: Vec::new(),
            };
            let shape = ValueShape::integer(8, 8);
            let target_param = TargetStructuralParameter {
                place: regs_place,
                structural_type: regs_ty,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                projected_qualifications: vec![],
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![ValueLocation::stack(0, 0, 8, 8)],
                },
            };
            let function = LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                parameters: vec![],
                entry_block: BlockId::new(1).unwrap(),
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: StructuralTypeCatalog::new(types.clone(), vec![]),
                    parameters: vec![LegalizedCallUnitParameter {
                        semantic: semantic_param,
                        target: target_param,
                    }],
                    structural_places: vec![StructuralPlaceDeclaration {
                        id: regs_place,
                        kind: StructuralPlaceKind::Parameter { position: 0 },
                    }],
                    entry_claims: vec![],
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: vec![],
                }),
                blocks: vec![block.clone()],
            };
            (function, block)
        };

        let x64_env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let arm_env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
                .unwrap();

        for kind in [
            PrivilegeExitKind::InterruptReturnFullContext,
            PrivilegeExitKind::SystemReturnFullContext,
        ] {
            let (function, block) = make_function(kind, true);
            let geometry = NativeGeometry::new(&types, NativeTarget::linux_x64()).unwrap();
            let source = NativeFunction::new(&function, &geometry);
            with_builder(NativeTarget::linux_x64(), |builder, _| {
                let mut expected_regs = Vec::new();
                for raw_id in 1..=kind.input_count() as u64 {
                    let value_id = ValueId::new(raw_id).unwrap();
                    let site = ValueDefinitionSite::FunctionParameter(raw_id as u32);
                    let reg = builder.register(value_id, site, u64_closed).unwrap();
                    builder.definitions.push((value_id, reg, site, u64_closed));
                    expected_regs.push(reg);
                }
                let ptr_val = ValueId::new(99).unwrap();
                let ptr_reg = builder
                    .register(
                        ptr_val,
                        ValueDefinitionSite::FunctionParameter(0),
                        u64_closed,
                    )
                    .unwrap();
                builder.transport.pointers.push((regs_place, ptr_reg));
                expected_regs.push(ptr_reg);

                let selected = super::build(
                    &super::BranchPlan::default(),
                    0,
                    &source,
                    &block,
                    &[],
                    builder,
                    &x64_env,
                )
                .unwrap();
                let selected_instructions::SelectedTerminator::PrivilegeExit {
                    instruction,
                    kind: selected_kind,
                    ..
                } = selected
                else {
                    panic!("expected SelectedTerminator::PrivilegeExit");
                };
                assert_eq!(selected_kind, kind);
                assert_eq!(
                    instruction.kind,
                    selected_instructions::SelectedInstructionKind::RegisterAccess {
                        operation: terminal_psi::RegisterOperation::PrivilegeExit(kind),
                    }
                );
                let actual_regs: Vec<_> = instruction
                    .operands
                    .iter()
                    .map(|operand| operand.virtual_register)
                    .collect();
                assert_eq!(actual_regs.len(), kind.input_count() + 1);
                assert_eq!(
                    &actual_regs[..kind.input_count()],
                    &expected_regs[..kind.input_count()]
                );
                let regs_ptr_reg = *actual_regs.last().unwrap();
                assert!(
                    regs_ptr_reg == ptr_reg
                        || builder.instructions.iter().any(|inst| {
                            inst.kind == selected_instructions::SelectedInstructionKind::CopyI64
                                && inst.operands[0].virtual_register == ptr_reg
                                && inst.operands[1].virtual_register == regs_ptr_reg
                        })
                );
                assert_eq!(builder.transport.memory.len(), 1);
                assert_eq!(builder.transport.memory[0].place, regs_place);
                assert_eq!(builder.transport.memory[0].byte_count, 120);
                assert_eq!(
                    builder.transport.memory[0].role,
                    selected_instructions::SelectedMemoryAccessRole::ReadPlace
                );
            });

            // Negative: AArch64 refuses x86-64 full-context privilege exits.
            let arm_geometry = NativeGeometry::new(&types, NativeTarget::linux_arm64()).unwrap();
            let arm_source = NativeFunction::new(&function, &arm_geometry);
            with_builder(NativeTarget::linux_arm64(), |builder, _| {
                for raw_id in 1..=kind.input_count() as u64 {
                    let value_id = ValueId::new(raw_id).unwrap();
                    let site = ValueDefinitionSite::FunctionParameter(raw_id as u32);
                    let reg = builder.register(value_id, site, u64_closed).unwrap();
                    builder.definitions.push((value_id, reg, site, u64_closed));
                }
                let ptr_reg = builder
                    .register(
                        ValueId::new(99).unwrap(),
                        ValueDefinitionSite::FunctionParameter(0),
                        u64_closed,
                    )
                    .unwrap();
                builder.transport.pointers.push((regs_place, ptr_reg));
                assert!(
                    super::build(
                        &super::BranchPlan::default(),
                        0,
                        &arm_source,
                        &block,
                        &[],
                        builder,
                        &arm_env
                    )
                    .is_err()
                );
            });
        }

        // Negative: full-context exit missing its register-block borrow is refused.
        let (missing_fn, missing_block) =
            make_function(PrivilegeExitKind::SystemReturnFullContext, false);
        let geometry = NativeGeometry::new(&types, NativeTarget::linux_x64()).unwrap();
        let source = NativeFunction::new(&missing_fn, &geometry);
        with_builder(NativeTarget::linux_x64(), |builder, _| {
            for raw_id in 1..=3u64 {
                let value_id = ValueId::new(raw_id).unwrap();
                let site = ValueDefinitionSite::FunctionParameter(raw_id as u32);
                let reg = builder.register(value_id, site, u64_closed).unwrap();
                builder.definitions.push((value_id, reg, site, u64_closed));
            }
            assert!(
                super::build(
                    &super::BranchPlan::default(),
                    0,
                    &source,
                    &missing_block,
                    &[],
                    builder,
                    &x64_env
                )
                .is_err()
            );
        });
    }

    #[test]
    fn exact_control_hardware_entry_binds_activation_base_frame_and_skips_unused_linear_ack() {
        use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
        use calling_conventions::{
            CallSignature, CallingPolicy, ValuePlacement, ValueShape, evaluate_call_plan,
        };
        use legalized_operations::{
            LegalizedCallUnitParameter, LegalizedScalarBlock, LegalizedScalarFunction,
            LegalizedScalarTerminator, LegalizedStructuralContract,
        };
        use operation_evidence::provenance::EffectLink;
        use selected_instructions::{FrameStorageSlotId, SelectedInstructionKind};
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, PlaceId, ScalarType, ServiceId,
            StructuralPlaceKind, StructuralTypeId, ValueId,
        };
        use structural_storage::structural_type_catalog::StructuralTypeCatalog;
        use target::NativeTarget;
        use target_vocabulary::TargetStructuralParameter;
        use terminal_psi::{
            ArrayExtent, AssemblyHardwareEntry, PrivilegeExitKind, StructuralAccess,
            StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
            StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        };

        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let elem_ty = StructuralTypeId::new(1).unwrap();
        let frame5_ty = StructuralTypeId::new(2).unwrap();
        let frame6_ty = StructuralTypeId::new(3).unwrap();
        let ack_ty = StructuralTypeId::new(4).unwrap();
        let types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: elem_ty,
                identity: TerminalIdentityIndex(1),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: frame5_ty,
                identity: TerminalIdentityIndex(2),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::FixedArray {
                    element: elem_ty,
                    length: ArrayExtent::Literal(5),
                },
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: frame6_ty,
                identity: TerminalIdentityIndex(3),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::FixedArray {
                    element: elem_ty,
                    length: ArrayExtent::Literal(6),
                },
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: ack_ty,
                identity: TerminalIdentityIndex(4),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Linear,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::Opaque,
            },
        ];

        let frame_place = PlaceId::new(1).unwrap();
        let ack_place = PlaceId::new(2).unwrap();
        let make_fn = |frame_ty: StructuralTypeId, frame_bytes: u32, with_ack: bool| {
            let block = LegalizedScalarBlock {
                id: BlockId::new(1).unwrap(),
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![],
                terminator: LegalizedScalarTerminator::PrivilegeExit {
                    psi_edge: EdgeId::new(1).unwrap(),
                    machine_control: ServiceId::new(1).unwrap(),
                    interrupt_control: ServiceId::new(2).unwrap(),
                    kind: PrivilegeExitKind::InterruptReturnFullContext,
                    operands: (1..=5)
                        .map(|raw_id| ValueId::new(raw_id).unwrap())
                        .collect(),
                    restored_registers: Some(
                        legalized_operations::LegalizedPrivilegeExitRegisters {
                            source: frame_place,
                            access: StructuralAccess::SharedBorrow,
                            path: vec![],
                            indices: vec![],
                        },
                    ),
                    work: vec![],
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![],
                },
            };
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(NativeTarget::linux_x64()),
                &CallSignature {
                    parameters: vec![],
                    result: None,
                },
            )
            .unwrap();
            let frame_shape = ValueShape::borrowed_reference(frame_bytes, 8);
            let mut params = vec![LegalizedCallUnitParameter {
                semantic: StructuralParameterDeclaration {
                    place: frame_place,
                    position: 0,
                    structural_type: frame_ty,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: vec![],
                    projected_qualifications: vec![],
                    additional_input_qualifications: Vec::new(),
                },
                target: TargetStructuralParameter {
                    place: frame_place,
                    structural_type: frame_ty,
                    access: StructuralAccess::SharedBorrow,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    projected_qualifications: vec![],
                    shape: frame_shape,
                    placement: ValuePlacement {
                        shape: frame_shape,
                        locations: vec![],
                    },
                },
            }];
            let mut places = vec![StructuralPlaceDeclaration {
                id: frame_place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }];
            if with_ack {
                let ack_shape = ValueShape::integer(0, 1);
                params.push(LegalizedCallUnitParameter {
                    semantic: StructuralParameterDeclaration {
                        place: ack_place,
                        position: 1,
                        structural_type: ack_ty,
                        multiplicity: StructuralMultiplicity::Linear,
                        access: StructuralAccess::Owned,
                        qualifications: vec![],
                        projected_qualifications: vec![],
                        additional_input_qualifications: Vec::new(),
                    },
                    target: TargetStructuralParameter {
                        place: ack_place,
                        structural_type: ack_ty,
                        access: StructuralAccess::Owned,
                        multiplicity: StructuralMultiplicity::Linear,
                        projected_qualifications: vec![],
                        shape: ack_shape,
                        placement: ValuePlacement {
                            shape: ack_shape,
                            locations: vec![],
                        },
                    },
                });
                places.push(StructuralPlaceDeclaration {
                    id: ack_place,
                    kind: StructuralPlaceKind::Parameter { position: 1 },
                });
            }
            LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                parameters: vec![],
                entry_block: BlockId::new(1).unwrap(),
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: StructuralTypeCatalog::new(types.clone(), vec![]),
                    parameters: params,
                    structural_places: places,
                    entry_claims: vec![],
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: vec![],
                }),
                blocks: vec![block],
            }
        };

        let x64_env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let arm_env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
                .unwrap();

        for (entry, frame_ty, bytes, with_ack) in [
            (
                AssemblyHardwareEntry::IdtNoErrorCode,
                frame5_ty,
                40u32,
                true,
            ),
            (AssemblyHardwareEntry::IdtErrorCode, frame6_ty, 48u32, false),
        ] {
            let function = make_fn(frame_ty, bytes, with_ack);
            let geometry = NativeGeometry::new(&types, NativeTarget::linux_x64()).unwrap();
            let source = NativeFunction::new(&function, &geometry);
            with_builder(NativeTarget::linux_x64(), |builder, _| {
                crate::instruction_selection::selection::structural::entry(
                    0,
                    &source,
                    Some(entry),
                    &x64_env,
                    builder,
                )
                .unwrap();
                assert!(builder.transport.local_slots.is_empty());
                assert_eq!(builder.transport.pointers.len(), 1);
                assert_eq!(builder.transport.pointers[0].0, frame_place);
                assert_eq!(builder.instructions.len(), 1);
                assert_eq!(
                    builder.instructions[0].kind,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::ActivationBase,
                        byte_offset: 0,
                    }
                );
            });

            // Negative: ARM64 refuses x86-64 exact-control hardware entries.
            let arm_geometry = NativeGeometry::new(&types, NativeTarget::linux_arm64()).unwrap();
            let arm_source = NativeFunction::new(&function, &arm_geometry);
            with_builder(NativeTarget::linux_arm64(), |builder, _| {
                assert!(
                    crate::instruction_selection::selection::structural::entry(
                        0,
                        &arm_source,
                        Some(entry),
                        &arm_env,
                        builder,
                    )
                    .is_err()
                );
            });
        }

        // Negative: 6-qword IDT arrival with a 5-qword (40-byte) frame rejects.
        let bad_function = make_fn(frame5_ty, 40, false);
        let geometry = NativeGeometry::new(&types, NativeTarget::linux_x64()).unwrap();
        let source = NativeFunction::new(&bad_function, &geometry);
        with_builder(NativeTarget::linux_x64(), |builder, _| {
            assert!(
                crate::instruction_selection::selection::structural::entry(
                    0,
                    &source,
                    Some(AssemblyHardwareEntry::IdtErrorCode),
                    &x64_env,
                    builder,
                )
                .is_err()
            );
        });
    }

    #[test]
    fn branch_suffix_start_with_float_fuses_strict_and_eq_only_on_aarch64() {
        use selected_instructions::IeeeFloatArithmeticOperation as FloatOp;
        use semantic_vocabulary::{
            BoundaryMachineId, IeeeFloatComparisonOperation as Rel, IeeeFloatFormat,
        };
        use target::NativeTarget;
        use target_vocabulary::NearestIeeeFloatArithmeticRealization;

        let v_lhs = ValueId::new(1).unwrap();
        let v_rhs = ValueId::new(2).unwrap();
        let v_cond = ValueId::new(3).unwrap();
        let effect = operation_evidence::provenance::EffectLink {
            input: 0,
            output: 0,
        };
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let b3 = BlockId::new(3).unwrap();
        let make_block = |cmp: Rel| LegalizedScalarBlock {
            id: b1,
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions: vec![LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: v_cond,
                    definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                        block: b1,
                        node: 0,
                    },
                    scalar_type: ClosedScalarType::Boolean,
                }),
                kind: LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    realization: NearestIeeeFloatArithmeticRealization {
                        operation: FloatOp::Compare(cmp),
                        format: IeeeFloatFormat::Binary64,
                        x86_scalar_fma: None,
                    },
                    arguments: vec![v_lhs, v_rhs],
                },
                work: vec![],
                effect,
                ownership: vec![],
            }],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond,
                when_true: LegalizedScalarSuccessor {
                    edge: EdgeId::new(1).unwrap(),
                    target: b2,
                    bindings: vec![],
                    work: vec![],
                    structural_bindings: vec![],
                    cleanup_calls: vec![],
                },
                when_false: LegalizedScalarSuccessor {
                    edge: EdgeId::new(2).unwrap(),
                    target: b3,
                    bindings: vec![],
                    work: vec![],
                    structural_bindings: vec![],
                    cleanup_calls: vec![],
                },
                effect,
                ownership: vec![],
            },
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::macos_arm64()),
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap();
        let geometry = NativeGeometry::new(&[], NativeTarget::macos_arm64()).unwrap();
        let run = |cmp: Rel, target: Option<NativeTarget>| {
            let block = make_block(cmp);
            let function = LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan: call_plan.clone(),
                parameters: vec![],
                entry_block: b1,
                structural: None,
                blocks: vec![block],
            };
            let source = NativeFunction::new(&function, &geometry);
            super::plan_branch(
                &BooleanGuards::analyze(&source),
                &source,
                &function.blocks[0],
                target,
                |_| true,
                &mut Vec::new(),
            )
            .start
        };
        let arm = Some(NativeTarget::macos_arm64());
        assert_eq!(run(Rel::Less, arm), 0);
        assert_eq!(run(Rel::Greater, arm), 0);
        assert_eq!(run(Rel::LessOrEqual, arm), 0);
        assert_eq!(run(Rel::GreaterOrEqual, arm), 0);
        assert_eq!(run(Rel::Equal, arm), 0);
        assert_eq!(run(Rel::NotEqual, arm), 0);
        let x64 = Some(NativeTarget::windows_x64());
        assert_eq!(run(Rel::Less, x64), 0);
        assert_eq!(run(Rel::Greater, x64), 0);
        assert_eq!(run(Rel::LessOrEqual, x64), 0);
        assert_eq!(run(Rel::GreaterOrEqual, x64), 0);
        // Negative: x86-64 Equal/NotEqual require a parity check for NaN, and disabled target must not fuse.
        assert_eq!(run(Rel::Equal, x64), 1);
        assert_eq!(run(Rel::NotEqual, x64), 1);
        assert_eq!(run(Rel::Less, None), 1);
    }

    #[test]
    fn materialized_branch_compare_reuses_live_flags_on_aarch64_and_x86_64() {
        use super::build;
        use crate::instruction_selection::selection::construction::scalar_graph::arithmetic::{
            boolean_value, integer_arithmetic,
        };
        use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
        use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
        use selected_instructions::{SelectedInstructionKind, SelectedTerminator};
        use semantic_vocabulary::{ClosedIntegerType, IntegerValue};
        use target::NativeTarget;

        let u64_ty =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let b3 = BlockId::new(3).unwrap();
        let v_x = ValueId::new(1).unwrap();
        let v_one = ValueId::new(2).unwrap();
        let v_cond = ValueId::new(3).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let make_block = |predicate: LegalizedScalarComparison| LegalizedScalarBlock {
            id: b1,
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions: vec![
                LegalizedScalarInstruction {
                    operation: OperationId::new(1).unwrap(),
                    kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
                    result: Some(LegalizedValueDefinition {
                        value: v_one,
                        definition_site: ValueDefinitionSite::Node { block: b1, node: 0 },
                        scalar_type: u64_ty,
                    }),
                    work: vec![],
                    effect,
                    ownership: vec![],
                },
                LegalizedScalarInstruction {
                    operation: OperationId::new(2).unwrap(),
                    kind: LegalizedScalarInstructionKind::Compare {
                        predicate,
                        operand_type: u64_ty,
                        right_operand_type: u64_ty,
                        left: v_x,
                        right: v_one,
                    },
                    result: Some(LegalizedValueDefinition {
                        value: v_cond,
                        definition_site: ValueDefinitionSite::Node { block: b1, node: 1 },
                        scalar_type: ClosedScalarType::Boolean,
                    }),
                    work: vec![],
                    effect,
                    ownership: vec![],
                },
            ],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond,
                when_true: LegalizedScalarSuccessor {
                    edge: EdgeId::new(1).unwrap(),
                    target: b2,
                    bindings: vec![],
                    work: vec![],
                    structural_bindings: vec![],
                    cleanup_calls: vec![],
                },
                when_false: LegalizedScalarSuccessor {
                    edge: EdgeId::new(2).unwrap(),
                    target: b3,
                    bindings: vec![],
                    work: vec![],
                    structural_bindings: vec![],
                    cleanup_calls: vec![],
                },
                effect,
                ownership: vec![],
            },
        };
        let empty_return = |id: BlockId, edge: u64| LegalizedScalarBlock {
            id,
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions: vec![],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(edge).unwrap(),
                value: LegalizedScalarReturnValue::Unit,
                work: vec![],
                effect,
                ownership: vec![],
            }),
        };

        let block_le = make_block(LegalizedScalarComparison::LessOrEqual);
        let block_lt = make_block(LegalizedScalarComparison::LessThan);
        let dummy_call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::macos_arm64()),
            &CallSignature {
                parameters: vec![calling_conventions::ValueShape::integer(8, 8)],
                result: None,
            },
        )
        .unwrap();
        let make_dummy_fn = |entry_block: LegalizedScalarBlock| LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: dummy_call_plan.clone(),
            parameters: vec![],
            entry_block: b1,
            structural: None,
            blocks: vec![entry_block, empty_return(b2, 3), empty_return(b3, 4)],
        };
        let shared = |mut function: LegalizedScalarFunction| {
            let LegalizedScalarTerminator::Return(returned) = &mut function.blocks[1].terminator
            else {
                unreachable!()
            };
            returned.value = LegalizedScalarReturnValue::Value {
                value: v_cond,
                scalar_type: ClosedScalarType::Boolean,
            };
            function
        };
        let materialized = |function: LegalizedScalarFunction| {
            super::plan_branch(
                &BooleanGuards::analyze(&function),
                &function,
                &function.blocks[0],
                None,
                |_| true,
                &mut Vec::new(),
            )
            .materialized_compare
        };
        assert_eq!(materialized(make_dummy_fn(block_le.clone())), None);
        assert_eq!(materialized(shared(make_dummy_fn(block_le))), Some(1));
        assert_eq!(materialized(shared(make_dummy_fn(block_lt))), None);

        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters: vec![calling_conventions::ValueShape::integer(8, 8)],
                    result: None,
                },
            )
            .unwrap();
            let function = LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan: call_plan.clone(),
                parameters: vec![legalized_operations::LegalizedScalarParameter {
                    value: v_x,
                    definition_site: ValueDefinitionSite::FunctionParameter(0),
                    scalar_type: u64_ty,
                    placement: call_plan.parameters[0].clone(),
                }],
                entry_block: b1,
                structural: None,
                blocks: vec![
                    make_block(LegalizedScalarComparison::LessOrEqual),
                    empty_return(b2, 3),
                    empty_return(b3, 4),
                ],
            };
            let function = shared(function);
            let geometry = NativeGeometry::new(&[], target).unwrap();
            let source = NativeFunction::new(&function, &geometry);
            let env = register_environment::baseline_target_register_environment(target).unwrap();
            with_builder(target, |builder, _| {
                let x_site = ValueDefinitionSite::FunctionParameter(0);
                let x_reg = builder.register(v_x, x_site, u64_ty).unwrap();
                builder.definitions.push((v_x, x_reg, x_site, u64_ty));
                builder.required_values =
                    crate::instruction_selection::selection::transport::value_transport::required_values(&function, &[], Default::default());
                let caps = integer_arithmetic::ImmediateCapabilities {
                    architecture: target.architecture,
                    add_i64_immediate: true,
                    subtract_i64_immediate: true,
                    compare_i64_immediate: true,
                };
                let branch = super::plan_branch(
                    &BooleanGuards::analyze(&source),
                    &source,
                    &function.blocks[0],
                    None,
                    |value| builder.required_values.contains(&value),
                    &mut Vec::new(),
                );
                let immediate_constants = integer_arithmetic::ImmediateConstants::analyze(
                    &source,
                    caps,
                    &[branch.start, 0, 0],
                    &[],
                    &builder.required_values,
                    None,
                );
                let compare_row = &function.blocks[0].instructions[1];
                let cond_reg = boolean_value::emit(
                    compare_row,
                    &immediate_constants,
                    builder,
                    branch.materialized_compare == Some(1),
                )
                .unwrap();
                builder.definitions.push((
                    v_cond,
                    cond_reg,
                    ValueDefinitionSite::Node { block: b1, node: 1 },
                    ClosedScalarType::Boolean,
                ));
                let terminator = build(
                    &branch,
                    0,
                    &source,
                    &function.blocks[0],
                    &[0, 1, 2],
                    builder,
                    &env,
                )
                .unwrap();
                assert!(
                    builder.instructions.iter().any(|inst| matches!(
                        inst.kind,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(2)
                        }
                    )),
                    "{target:?}: expected CompareI64Immediate(2), got {:?}",
                    builder.instructions
                );
                assert!(
                    builder.instructions.iter().any(|inst| {
                        inst.kind == SelectedInstructionKind::MaterializeBooleanU64LessThan
                    }),
                    "{target:?}: expected MaterializeBooleanU64LessThan"
                );
                assert!(
                    !builder
                        .instructions
                        .iter()
                        .any(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero),
                    "{target:?}: unexpected redundant CompareI64Zero after MaterializeBoolean"
                );
                assert!(
                    matches!(
                        terminator,
                        SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    ),
                    "{target:?}: expected ConditionalBranchU64LessThan, got {terminator:?}"
                );
            });
        }
    }

    #[test]
    fn boolean_constant_equality_fuses_into_branch_for_true_and_false() {
        use super::build;
        use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
        use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
        use selected_instructions::{SelectedInstructionKind, SelectedTerminator};
        use semantic_vocabulary::IntegerValue;
        use target::NativeTarget;

        let bool_ty = ClosedScalarType::Boolean;
        let v_b = ValueId::new(1).unwrap();
        let v_const = ValueId::new(2).unwrap();
        let v_eq = ValueId::new(3).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let b3 = BlockId::new(3).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let empty_return = |id: BlockId, edge: u64| LegalizedScalarBlock {
            id,
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions: vec![],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(edge).unwrap(),
                value: LegalizedScalarReturnValue::Unit,
                work: vec![],
                effect,
                ownership: vec![],
            }),
        };

        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            for (const_val, negate) in [(true, false), (false, false), (true, true), (false, true)]
            {
                let expect_branch_zero = !const_val ^ negate;
                let mut block = LegalizedScalarBlock {
                    id: b1,
                    parameters: Vec::new(),
                    structural_parameters: Default::default(),
                    instructions: vec![
                        LegalizedScalarInstruction {
                            operation: OperationId::new(1).unwrap(),
                            kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(
                                u128::from(const_val),
                            )),
                            result: Some(LegalizedValueDefinition {
                                value: v_const,
                                definition_site: ValueDefinitionSite::Node { block: b1, node: 0 },
                                scalar_type: bool_ty,
                            }),
                            work: vec![],
                            effect,
                            ownership: vec![],
                        },
                        LegalizedScalarInstruction {
                            operation: OperationId::new(2).unwrap(),
                            kind: LegalizedScalarInstructionKind::Compare {
                                predicate: LegalizedScalarComparison::Equal,
                                operand_type: bool_ty,
                                right_operand_type: bool_ty,
                                left: v_b,
                                right: v_const,
                            },
                            result: Some(LegalizedValueDefinition {
                                value: v_eq,
                                definition_site: ValueDefinitionSite::Node { block: b1, node: 1 },
                                scalar_type: bool_ty,
                            }),
                            work: vec![],
                            effect,
                            ownership: vec![],
                        },
                    ],
                    terminator: LegalizedScalarTerminator::Conditional {
                        condition: v_eq,
                        when_true: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: b2,
                            bindings: Vec::new(),
                            work: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_calls: Vec::new(),
                        },
                        when_false: LegalizedScalarSuccessor {
                            edge: EdgeId::new(2).unwrap(),
                            target: b3,
                            bindings: Vec::new(),
                            work: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_calls: Vec::new(),
                        },
                        effect,
                        ownership: Vec::new(),
                    },
                };
                if negate {
                    let negated = ValueId::new(4).unwrap();
                    block.instructions.push(LegalizedScalarInstruction {
                        operation: OperationId::new(3).unwrap(),
                        kind: LegalizedScalarInstructionKind::BooleanNot { operand: v_eq },
                        result: Some(LegalizedValueDefinition {
                            value: negated,
                            definition_site: ValueDefinitionSite::Node { block: b1, node: 2 },
                            scalar_type: bool_ty,
                        }),
                        work: vec![],
                        effect,
                        ownership: vec![],
                    });
                    let LegalizedScalarTerminator::Conditional { condition, .. } =
                        &mut block.terminator
                    else {
                        unreachable!()
                    };
                    *condition = negated;
                }
                let call_plan = evaluate_call_plan(
                    CallingPolicy::native_for_target(target),
                    &CallSignature {
                        parameters: vec![calling_conventions::ValueShape::integer(1, 1)],
                        result: None,
                    },
                )
                .unwrap();
                let function = LegalizedScalarFunction {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    call_plan: call_plan.clone(),
                    parameters: vec![legalized_operations::LegalizedScalarParameter {
                        value: v_b,
                        definition_site: ValueDefinitionSite::FunctionParameter(0),
                        scalar_type: bool_ty,
                        placement: call_plan.parameters[0].clone(),
                    }],
                    entry_block: b1,
                    structural: None,
                    blocks: vec![block, empty_return(b2, 3), empty_return(b3, 4)],
                };
                let geometry = NativeGeometry::new(&[], target).unwrap();
                let source = NativeFunction::new(&function, &geometry);
                let env =
                    register_environment::baseline_target_register_environment(target).unwrap();

                assert_eq!(
                    BooleanGuards::analyze(&function).get(&function.blocks[0].instructions[1]),
                    Some(BooleanGuard {
                        operand: v_b,
                        constant: v_const,
                        invert: !const_val,
                        constant_operation: OperationId::new(1).unwrap()
                    })
                );
                let mut absorbed = Vec::new();
                let branch = super::plan_branch(
                    &BooleanGuards::analyze(&function),
                    &function,
                    &function.blocks[0],
                    None,
                    |_| true,
                    &mut absorbed,
                );
                assert_eq!(absorbed, vec![OperationId::new(1).unwrap()]);
                // Negative check: when `v_const` is also returned from a successor,
                // it cannot be absorbed as a dead branch-only constant.
                let mut shared_const_fn = function.clone();
                shared_const_fn.blocks[1].terminator =
                    LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(3).unwrap(),
                        value: LegalizedScalarReturnValue::Value {
                            value: v_const,
                            scalar_type: bool_ty,
                        },
                        work: vec![],
                        effect,
                        ownership: vec![],
                    });
                let mut shared_literals = Vec::new();
                super::plan_branch(
                    &BooleanGuards::analyze(&shared_const_fn),
                    &shared_const_fn,
                    &shared_const_fn.blocks[0],
                    None,
                    |_| true,
                    &mut shared_literals,
                );
                assert!(
                    shared_literals.is_empty(),
                    "shared constant must not be absorbed"
                );

                with_builder(target, |builder, _| {
                    let b_site = ValueDefinitionSite::FunctionParameter(0);
                    let b_reg = builder.register(v_b, b_site, bool_ty).unwrap();
                    builder.definitions.push((v_b, b_reg, b_site, bool_ty));
                    builder.required_values =
                        crate::instruction_selection::selection::transport::value_transport::required_values(&function, &[], Default::default());
                    let terminator = build(
                        &branch,
                        0,
                        &source,
                        &function.blocks[0],
                        &[0, 1, 2],
                        builder,
                        &env,
                    )
                    .unwrap();
                    assert!(
                        !builder.instructions.iter().any(|inst| matches!(
                            inst.kind,
                            SelectedInstructionKind::MaterializeI64 { .. }
                                | SelectedInstructionKind::MaterializeBooleanEqual
                        )),
                        "{target:?} ({const_val}): expected no materialized constant or boolean, got {:?}",
                        builder.instructions
                    );
                    assert_eq!(
                        builder
                            .instructions
                            .iter()
                            .filter(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero)
                            .count(),
                        1,
                        "{target:?} ({const_val}): expected single CompareI64Zero"
                    );
                    let instruction = match &terminator {
                        SelectedTerminator::ConditionalBranchZero { instruction, .. }
                        | SelectedTerminator::ConditionalBranch { instruction, .. } => instruction,
                        SelectedTerminator::EliminateEmpty { .. }
                        | SelectedTerminator::InvokeNoNormal { .. }
                        | SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                        | SelectedTerminator::Crash { .. }
                        | SelectedTerminator::PrivilegeExit { .. }
                        | SelectedTerminator::HostedExitProcess { .. }
                        | SelectedTerminator::Jump { .. }
                        | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                        | SelectedTerminator::Return { .. }
                        | SelectedTerminator::TailCall { .. } => {
                            panic!("unexpected Boolean branch {terminator:?}")
                        }
                    };
                    let mut operations = vec![OperationId::new(2).unwrap()];
                    if negate {
                        operations.push(OperationId::new(3).unwrap());
                    }
                    assert_eq!(instruction.provenance.operations, operations);
                    assert_eq!(
                        matches!(terminator, SelectedTerminator::ConditionalBranchZero { .. }),
                        expect_branch_zero,
                        "{target:?} ({const_val}): unexpected terminator polarity {terminator:?}"
                    );
                });
            }
        }
    }

    #[test]
    fn plan_branch_stops_fusion_when_conditional_edge_cleanup_call_uses_condition() {
        let i64_ty = ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap(),
        );
        let bool_ty = ClosedScalarType::Boolean;
        let v_lhs = ValueId::new(1).unwrap();
        let v_rhs = ValueId::new(2).unwrap();
        let v_cond = ValueId::new(3).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(HOST()),
            &CallSignature {
                parameters: vec![calling_conventions::ValueShape::integer(1, 1)],
                result: None,
            },
        )
        .unwrap();
        let cleanup_call = (
            target_vocabulary::CallSiteOwner::CleanupAction {
                edge: EdgeId::new(1).unwrap(),
                action_ordinal: 0,
            },
            LegalizedScalarCall {
                suspension_crossing: None,
                descriptor_origins: Vec::new(),
                access_bindings: Vec::new(),
                source: target_vocabulary::NativeCallOrigin::Authored,
                target: target_vocabulary::NativeCallTarget::Machine(MachineId::new(2).unwrap()),
                call_plan: call_plan.clone(),
                arguments: vec![LegalizedScalarArgument::Scalar {
                    source: operation_operands::values::AbstractResult {
                        value: v_cond,
                        scalar_type: ScalarType::Boolean,
                    },
                    placement: call_plan.parameters[0].clone(),
                }],
                result_placement: None,
                structural_result: None,
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        let make_func = |cleanup_calls| LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            structural: None,
            parameters: Vec::new(),
            entry_block: b1,
            blocks: vec![
                LegalizedScalarBlock {
                    id: b1,
                    parameters: Vec::new(),
                    structural_parameters: std::sync::Arc::from([]),
                    instructions: vec![LegalizedScalarInstruction {
                        operation: OperationId::new(1).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: v_cond,
                            scalar_type: bool_ty,
                            definition_site:
                                operation_evidence::provenance::ValueDefinitionSite::Node {
                                    block: b1,
                                    node: 0,
                                },
                        }),
                        kind: LegalizedScalarInstructionKind::Compare {
                            predicate: LegalizedScalarComparison::LessThan,
                            operand_type: i64_ty,
                            right_operand_type: i64_ty,
                            left: v_lhs,
                            right: v_rhs,
                        },
                        work: Vec::new(),
                        effect: operation_evidence::provenance::EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new(),
                    }],
                    terminator: LegalizedScalarTerminator::Conditional {
                        condition: v_cond,
                        when_true: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: b2,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            work: Vec::new(),
                            cleanup_calls,
                        },
                        when_false: LegalizedScalarSuccessor {
                            edge: EdgeId::new(2).unwrap(),
                            target: b2,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            work: Vec::new(),
                            cleanup_calls: Vec::new(),
                        },
                        effect: operation_evidence::provenance::EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new(),
                    },
                },
                LegalizedScalarBlock {
                    id: b2,
                    parameters: Vec::new(),
                    structural_parameters: std::sync::Arc::from([]),
                    instructions: Vec::new(),
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(3).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new(),
                        effect: operation_evidence::provenance::EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new(),
                    }),
                },
            ],
        };

        let with_cleanup = make_func(vec![cleanup_call]);
        let guards = BooleanGuards::analyze(&with_cleanup);
        let plan_with_cleanup = super::plan_branch(
            &guards,
            &with_cleanup,
            &with_cleanup.blocks[0],
            None,
            |_| true,
            &mut Vec::new(),
        );
        assert_eq!(
            plan_with_cleanup.start, 1,
            "condition consumed by edge cleanup call must remain materialized"
        );

        let without_cleanup = make_func(Vec::new());
        let plan_without_cleanup = super::plan_branch(
            &guards,
            &without_cleanup,
            &without_cleanup.blocks[0],
            None,
            |_| true,
            &mut Vec::new(),
        );
        assert_eq!(
            plan_without_cleanup.start, 0,
            "condition without edge cleanup call still fuses into branch suffix"
        );
    }
}
