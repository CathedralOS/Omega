// Validates boundary call origins, external completions, and qualified numeric builtin executions against module and installation custody facts.

use super::{TargetOperationPlan, TargetUnitOperation};
use crate::preparation::LegalizationError;
use operation_evidence::provider_calls::InstalledProviderCallEvidence;
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId};
use target_operations::{ExternalCompletionBinding, NativeCallOrigin, TargetControlTerminator};

#[derive(Clone, Copy)]
pub(crate) struct NumericExecutionRow {
    pub boundary: BoundaryMachineId,
    pub execution: target_operations::BoundaryExecutionBinding,
    pub realization: target_operations::NearestIeeeFloatArithmeticRealization,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct InstalledCallKey {
    caller: MachineId,
    invocation_site: InvocationSite,
    boundary: BoundaryMachineId,
}

impl arena::FnvKey for InstalledCallKey {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        let hash = arena::fnv1a_mix_u64(0xcbf2_9ce4_8422_2325, self.caller.get());
        let hash = match self.invocation_site {
            InvocationSite::Operation(operation) => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(hash, 0), operation.get())
            }
            InvocationSite::ExternalCompletion(edge) => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(hash, 1), edge.get())
            }
            InvocationSite::InvokeNoNormal(edge) => {
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(hash, 2), edge.get())
            }
            InvocationSite::Cleanup {
                edge,
                action_ordinal,
            } => arena::fnv1a_mix_u32(
                arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(hash, 3), edge.get()),
                action_ordinal,
            ),
        };
        arena::fnv1a_mix_u64(hash, self.boundary.get())
    }
}

pub(crate) struct BoundaryOriginValidation {
    installed_calls: arena::FlatFnvMap<InstalledCallKey, InstalledProviderCallEvidence>,
}

impl BoundaryOriginValidation {
    pub(crate) fn prepare(
        native: &TargetOperationPlan,
        input: crate::preparation::BoundaryOriginFacts<'_>,
    ) -> Result<Self, LegalizationError> {
        let profile = input
            .target_context
            .map(|selection| target::TargetProfile::from_canonical_target_name(selection.target()))
            .transpose()
            .map_err(|cause| LegalizationError::custody_with_cause(cause))?;
        if native.profile != profile
            || profile.is_some_and(|profile| profile.native_realization() != Some(native.target))
            || input
                .target_context
                .is_some_and(|selection| selection.terminal_psi() != native.psi)
        {
            return Err(LegalizationError::custody());
        }
        let mut installed_calls = arena::FlatFnvMap::new();
        if let Some(installation) = input.installation {
            if installation.psi() != native.psi {
                return Err(LegalizationError::custody());
            }
            for call in installation.installed_provider_calls() {
                let key = InstalledCallKey {
                    caller: call.caller,
                    invocation_site: call.invocation_site,
                    boundary: call.boundary,
                };
                if installed_calls.insert(key, call).is_some() {
                    return Err(LegalizationError::custody());
                }
            }
        }
        Ok(Self { installed_calls })
    }

    pub(crate) fn check_operation(
        &self,
        machine: MachineId,
        operation: &TargetUnitOperation,
    ) -> Result<Option<NumericExecutionRow>, LegalizationError> {
        if let TargetUnitOperation::NearestIeeeFloatArithmetic {
            boundary,
            execution,
            realization,
            ..
        } = operation
        {
            return Ok(Some(NumericExecutionRow {
                boundary: *boundary,
                execution: *execution,
                realization: *realization,
            }));
        }
        let TargetUnitOperation::Call {
            psi_operation,
            origin,
            target,
            ..
        } = operation
        else {
            return Ok(None);
        };
        match origin {
            NativeCallOrigin::Authored => Ok(None),
            NativeCallOrigin::InstalledProvider {
                boundary,
                provider,
                completion_claim_sources,
                completion_receipts,
            } => {
                let key = InstalledCallKey {
                    caller: machine,
                    invocation_site: InvocationSite::Operation(*psi_operation),
                    boundary: *boundary,
                };
                let expected = self.installed_calls.get(key).ok_or_else(|| {
                    LegalizationError::custody().attributed(machine, Some(*psi_operation))
                })?;
                if expected.provider != *provider
                    || provider.boundary != *boundary
                    || *target
                        != target_operations::AbstractCallTarget::Machine(
                            expected.provider.candidate,
                        )
                    || expected.completion_claim_sources != *completion_claim_sources
                    || expected.completion_receipts != *completion_receipts
                {
                    return Err(
                        LegalizationError::custody().attributed(machine, Some(*psi_operation))
                    );
                }
                Ok(None)
            }
        }
    }

    pub(crate) fn check_block_terminator(
        &self,
        machine: MachineId,
        block: &target_operations::TargetControlBlock,
    ) -> Result<(), LegalizationError> {
        if let TargetControlTerminator::ExternalCompletion {
            psi_edge,
            boundary,
            binding: ExternalCompletionBinding::Checked { callee, origin, .. },
            ..
        } = &block.terminator
        {
            match origin.as_ref() {
                NativeCallOrigin::Authored => {
                    // External completions cross a module boundary, so they must trace back to a
                    // selected provider.
                    return Err(LegalizationError::custody().attributed(machine, None));
                }
                NativeCallOrigin::InstalledProvider {
                    boundary: origin_boundary,
                    provider,
                    completion_claim_sources,
                    completion_receipts,
                } => {
                    let key = InstalledCallKey {
                        caller: machine,
                        invocation_site: InvocationSite::ExternalCompletion(*psi_edge),
                        boundary: *boundary,
                    };
                    let expected = self
                        .installed_calls
                        .get(key)
                        .ok_or_else(|| LegalizationError::custody().attributed(machine, None))?;
                    if *origin_boundary != *boundary
                        || expected.provider != *provider
                        || provider.boundary != *boundary
                        || *callee != expected.provider.candidate
                        || expected.completion_claim_sources != *completion_claim_sources
                        || expected.completion_receipts != *completion_receipts
                    {
                        return Err(LegalizationError::custody().attributed(machine, None));
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn check_terminators(
        &self,
        function: &target_operations::TargetFunction,
    ) -> Result<(), LegalizationError> {
        for block in function.graph.blocks.iter() {
            self.check_block_terminator(function.machine, block)?;
        }
        Ok(())
    }
}

pub(crate) fn validate_boundary_origins(
    native: &TargetOperationPlan,
    input: crate::preparation::BoundaryOriginFacts<'_>,
) -> Result<(), LegalizationError> {
    let validation = BoundaryOriginValidation::prepare(native, input)?;
    validate_qualified_numeric_executions(
        native,
        &input.module.interfaces.boundary_machines,
        Some(input.module),
    )?;
    let check_function =
        |function: &target_operations::TargetFunction| -> Result<(), LegalizationError> {
            for operation in function.graph.operations() {
                let _ = validation.check_operation(function.machine, operation)?;
            }
            validation.check_terminators(function)
        };
    native.functions.iter().try_for_each(check_function)?;
    Ok(())
}

/// Check only numeric boundaries consumed by the selected target rows.
/// Each distinct qualified declaration is authenticated once; occurrences
/// then compare the full operation, including its conversion policy.
pub(crate) fn validate_qualified_numeric_executions(
    native: &TargetOperationPlan,
    declarations: &[terminal_psi::BoundaryMachineDeclaration],
    module: Option<&terminal_psi::TerminalModule>,
) -> Result<(), LegalizationError> {
    let scan_rows = |function: &target_operations::TargetFunction| -> Vec<NumericExecutionRow> {
        function
            .graph
            .operations()
            .filter_map(|operation| {
                if let TargetUnitOperation::NearestIeeeFloatArithmetic {
                    boundary,
                    execution,
                    realization,
                    ..
                } = operation
                {
                    Some(NumericExecutionRow {
                        boundary: *boundary,
                        execution: *execution,
                        realization: *realization,
                    })
                } else {
                    None
                }
            })
            .collect()
    };
    let rows: Vec<_> = native.functions.iter().flat_map(scan_rows).collect();
    validate_qualified_numeric_executions_with_rows(declarations, module, &rows)
}

pub(crate) fn validate_qualified_numeric_executions_with_rows(
    declarations: &[terminal_psi::BoundaryMachineDeclaration],
    module: Option<&terminal_psi::TerminalModule>,
    rows: &[NumericExecutionRow],
) -> Result<(), LegalizationError> {
    use semantic_vocabulary::BoundaryMachineId;
    use target_operations::{BoundaryExecutionBinding, CompilerBuiltinExecution};
    if rows.is_empty() {
        return Ok(());
    }
    let mut consumed: Vec<BoundaryMachineId> = rows.iter().map(|row| row.boundary).collect();
    if consumed.len() > 1 {
        if !consumed.is_sorted() {
            consumed.sort_unstable();
        }
        consumed.dedup();
    }
    let mut retained: Vec<_> = declarations.iter().collect();
    if !retained.is_sorted_by_key(|row| row.id) {
        retained.sort_unstable_by_key(|row| row.id);
    }
    // Fast path: when the caller passed `module.interfaces.boundary_machines` directly,
    // reuse our already-sorted `retained` index instead of cloning and re-sorting it.
    let declarations_alias_module = module.is_some_and(|module| {
        std::ptr::eq(
            declarations.as_ptr(),
            module.interfaces.boundary_machines.as_ptr(),
        ) && declarations.len() == module.interfaces.boundary_machines.len()
    });
    let mut canonical_owned = Vec::new();
    let canonical_slice: &[&terminal_psi::BoundaryMachineDeclaration] = if declarations_alias_module
    {
        &retained
    } else if let Some(module) = module {
        canonical_owned.extend(module.interfaces.boundary_machines.iter());
        if !canonical_owned.is_sorted_by_key(|row| row.id) {
            canonical_owned.sort_unstable_by_key(|row| row.id);
        }
        &canonical_owned
    } else {
        &[]
    };
    fn unique<'a>(
        rows: &[&'a terminal_psi::BoundaryMachineDeclaration],
        id: BoundaryMachineId,
    ) -> Result<&'a terminal_psi::BoundaryMachineDeclaration, LegalizationError> {
        let index = rows
            .binary_search_by_key(&id, |row| row.id)
            .map_err(|cause| LegalizationError::custody_with_cause(cause))?;
        // Binary search lands on an arbitrary match when duplicates exist, so we check
        // both neighbors to fail closed on duplicate boundary declarations.
        if index
            .checked_sub(1)
            .is_some_and(|previous| rows[previous].id == id)
            || rows.get(index + 1).is_some_and(|next| next.id == id)
        {
            return Err(LegalizationError::custody());
        }
        Ok(rows[index])
    }
    let mut executions = Vec::new();
    for id in consumed {
        let declaration = unique(&retained, id)?;
        let canonical_declaration = module.map(|_| unique(canonical_slice, id)).transpose()?;
        let is_qualified = |row: &terminal_psi::BoundaryMachineDeclaration| matches!(row.result, terminal_psi::BoundaryMachineResult::Scalar(result) if !result.qualifications.is_empty());
        if !is_qualified(declaration) && !canonical_declaration.is_some_and(is_qualified) {
            continue;
        }
        let module = module.ok_or_else(LegalizationError::custody)?;
        if canonical_declaration != Some(declaration) {
            return Err(LegalizationError::custody());
        }
        let execution = provider_admission::numeric_boundary_execution(module, declaration)
            .map_err(|cause| LegalizationError::custody_with_cause(cause))?;
        executions.push((id, execution));
    }
    if executions.is_empty() {
        return Ok(());
    }
    for row in rows {
        let Ok(index) = executions.binary_search_by_key(&row.boundary, |(id, _)| *id) else {
            continue;
        };
        let expected = executions[index].1;
        if expected
            != (CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
                operation: row.realization.operation,
                format: row.realization.format,
            })
            || row.execution != BoundaryExecutionBinding::CompilerBuiltin(expected)
        {
            return Err(LegalizationError::custody());
        }
    }
    Ok(())
}
