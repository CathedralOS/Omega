// Block terminator lowering, successor edge transport, and branch-suffix fusion planning (`BranchPlan`).

use super::super::arithmetic::scoped_ranges::{BooleanGuard, BooleanGuards};
use super::super::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, RegisterConstraintKey,
    SelectedInstruction, SelectedInstructionKind, SelectedInstructionProvenance, ValueLocation,
    VirtualRegisterId,
};
pub(crate) use super::successor_edges::successor;
use super::successor_edges::successor_with_known_condition;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::row;
use legalized_operations::{
    LegalizedScalarComparison as Comparison, LegalizedScalarReturnValue, LegalizedScalarSuccessor,
    LegalizedScalarTerminator,
};
use selected_instructions::SelectedTerminator;

pub(crate) fn build(
    branch: &BranchPlan<'_>,
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &legalized_operations::native_geometry::NativeBlock<'_>,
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
                            work: work.to_vec(),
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
                            work: work.to_vec(),
                            ..Default::default()
                        },
                    ),
                )?,
                psi_edge: *psi_edge,
                cause: *cause,
                site_guard: site_guard.to_vec(),
                frontier_lower_bound: frontier_lower_bound.to_vec(),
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
            for value in operands.iter() {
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
                            work: work.to_vec(),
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
                    calls.as_ref()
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
                        work: returned.work.to_vec(),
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
                } = *row.kind()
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
                    &row.kind(),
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
                        semantic_vocabulary::ClosedScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    ),
                    (
                        target::Architecture::Aarch64,
                        semantic_vocabulary::IeeeFloatComparisonOperation::NotEqual,
                    ) => {
                        inverted = !inverted;
                        (
                            BranchPredicate::Equal,
                            semantic_vocabulary::ClosedScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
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
                    let open = builder.open_block?;
                    if open.start >= builder.instructions.len() ||
                        last.operands.first().map(|operand| operand.virtual_register) != Some(input) {
                        return None;
                    }
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                    )]
                    match last.kind {
                        // A materialized inequality is true when Z is clear.
                        // Swap the logical successors just as for a nonzero test.
                        SelectedInstructionKind::MaterializeBooleanNotEqual => {
                            inverted = !inverted;
                            Some((BranchPredicate::Equal, semantic_vocabulary::ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)))
                        }
                        SelectedInstructionKind::MaterializeBooleanEqual => Some((
                            BranchPredicate::Equal,
                            semantic_vocabulary::ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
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
                        semantic_vocabulary::ClosedScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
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

#[derive(Default)]
pub(crate) struct BranchUseSummary {
    by_value: Vec<ValueUseSummary>,
}

impl BranchUseSummary {
    pub(crate) fn clear(&mut self) {
        self.by_value.clear();
    }

    pub(crate) fn analyze_into(
        &mut self,
        source: &legalized_operations::native_geometry::NativeBody<'_>,
        is_required: impl Fn(semantic_vocabulary::ValueId) -> bool,
    ) {
        self.by_value.clear();
        if !source.blocks.iter().any(|block| {
            matches!(
                block.terminator,
                LegalizedScalarTerminator::Conditional { .. }
            )
        }) {
            return;
        }
        for owner in &source.blocks {
            for (instruction_index, consumer) in owner.instructions.iter().enumerate() {
                if !crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar_with(
                    consumer,
                    &is_required,
                ) {
                    consumer.visit_scalar_operands(|value| {
                        self.record_instruction_use(value, owner.id, instruction_index);
                    });
                }
            }
            visit_terminator_required_values(&owner.terminator, &is_required, |value| {
                self.record_terminator_use(value, owner.id);
            });
        }
    }

    #[cfg(test)]
    pub(crate) fn analyze(
        source: &legalized_operations::native_geometry::NativeBody<'_>,
        is_required: impl Fn(semantic_vocabulary::ValueId) -> bool,
    ) -> Self {
        let mut summary = Self::default();
        summary.analyze_into(source, is_required);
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
        for index in binding.indices.iter() {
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
            for argument in arguments.iter() {
                visit(argument.source.source_value());
            }
            for argument in structural_arguments.iter() {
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
            for &operand in operands.iter() {
                visit(operand);
            }
            if let Some(regs) = restored_registers {
                super::super::arithmetic::integer_arithmetic::visit_path_runtime_indices(
                    &regs.path, &mut visit,
                );
                for index in regs.indices.iter() {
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
            for index in indices.iter() {
                visit(index.operand.value);
            }
            for case in cases.iter() {
                for binding in case.structural_bindings.iter() {
                    super::super::arithmetic::integer_arithmetic::visit_path_runtime_indices(
                        &binding.semantic.argument.path,
                        &mut visit,
                    );
                    for index in binding.indices.iter() {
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
    block: &legalized_operations::native_geometry::NativeBlock<'_>,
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
    comparison: Option<legalized_operations::native_geometry::NativeRow<'a>>, // Fused integer or float comparison at `start`, if any.
    guards: Box<[legalized_operations::native_geometry::NativeRow<'a>]>, // Absorbed `BooleanNot` / `BooleanGuard` rows in source order.
}

#[cfg(test)]
pub(crate) fn plan_branch<'a>(
    guards: &BooleanGuards,
    source: &legalized_operations::native_geometry::NativeBody<'_>,
    block: &legalized_operations::native_geometry::NativeBlock<'a>,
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
    block: &legalized_operations::native_geometry::NativeBlock<'a>,
    float_branch_target: Option<target::NativeTarget>,
    is_required: impl Fn(semantic_vocabulary::ValueId) -> bool,
    absorbed_constants: &mut Vec<semantic_vocabulary::OperationId>,
) -> BranchPlan<'a> {
    let mut absorbed_guards = Vec::new();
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
            match &*row.kind() {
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
                        super::super::ieee_float_arithmetic::fusable_branch_compare(
                            &row.kind(),
                            target,
                        )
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
        absorbed_guards.push(row);
        next_live_position = position;
        required = operand;
    }
    absorbed_guards.reverse();
    plan.guards = absorbed_guards.into_boxed_slice();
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
    block: &legalized_operations::native_geometry::NativeBlock<'_>,
    suffix_start: usize,
    base: semantic_vocabulary::ValueId,
    absorbed_constants: &[semantic_vocabulary::OperationId],
    is_required: &impl Fn(semantic_vocabulary::ValueId) -> bool,
) -> Option<usize> {
    let (index, row) = block
        .instructions
        .slice(0..suffix_start)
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
    match *row.kind() {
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
#[path = "control_tests.rs"]
mod tests;
