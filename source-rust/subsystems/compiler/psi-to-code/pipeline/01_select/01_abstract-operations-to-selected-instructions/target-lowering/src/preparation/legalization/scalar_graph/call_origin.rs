// Validates boundary call origins, external completions, and qualified numeric builtin executions against module and installation custody facts.

use super::{TargetOperationPlan, TargetUnitOperation};
use crate::preparation::LegalizationError;
use operation_evidence::provider_calls::InstalledProviderCallEvidence;
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId};
use target_operations::{ExternalCompletionBinding, NativeCallOrigin, TargetControlTerminator};

pub(crate) fn validate_boundary_origins(
    native: &TargetOperationPlan,
    input: crate::preparation::BoundaryOriginFacts<'_>,
) -> Result<(), LegalizationError> {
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
    let mut installed_calls: Vec<(
        (MachineId, InvocationSite, BoundaryMachineId),
        InstalledProviderCallEvidence,
    )> = Vec::new();
    if let Some(installation) = input.installation {
        if installation.psi() != native.psi {
            return Err(LegalizationError::custody());
        }
        for call in installation.installed_provider_calls() {
            let key = (call.caller, call.invocation_site, call.boundary);
            installed_calls.push((key, call));
        }
        if !installed_calls.is_sorted_by_key(|(key, _)| *key) {
            installed_calls.sort_unstable_by_key(|(key, _)| *key);
        }
        if installed_calls
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0)
        {
            return Err(LegalizationError::custody());
        }
    }
    validate_qualified_numeric_executions(
        native,
        &input.module.interfaces.boundary_machines,
        Some(input.module),
    )?;
    let check_function =
        |function: &target_operations::TargetFunction| -> Result<(), LegalizationError> {
            for operation in function.graph.operations() {
                if let TargetUnitOperation::Call {
                    psi_operation,
                    origin,
                    target,
                    ..
                } = operation
                {
                    match origin {
                        NativeCallOrigin::Authored => {}
                        NativeCallOrigin::ProgramEntry {
                            boundary,
                            entry,
                            source_signature,
                            ..
                        } => {
                            let binding = input.program_entry.ok_or_else(|| {
                                LegalizationError::custody()
                                    .attributed(function.machine, Some(*psi_operation))
                            })?;
                            if binding.boundary != *boundary
                                || binding.entry != *entry
                                || binding.source_signature != *source_signature
                                || *target != target_operations::NativeCallTarget::Machine(*entry)
                            {
                                return Err(LegalizationError::custody()
                                    .attributed(function.machine, Some(*psi_operation)));
                            }
                        }
                        NativeCallOrigin::InstalledProvider {
                            boundary,
                            provider,
                            completion_claim_sources,
                            completion_receipts,
                        } => {
                            let key = (
                                function.machine,
                                InvocationSite::Operation(*psi_operation),
                                *boundary,
                            );
                            let expected = installed_calls
                                .binary_search_by_key(&key, |(existing, _)| *existing)
                                .ok()
                                .map(|idx| &installed_calls[idx].1)
                                .ok_or_else(|| {
                                    LegalizationError::custody()
                                        .attributed(function.machine, Some(*psi_operation))
                                })?;
                            if expected.provider != *provider
                                || provider.boundary != *boundary
                                || *target
                                    != target_operations::NativeCallTarget::Machine(
                                        expected.provider.candidate,
                                    )
                                || expected.completion_claim_sources != *completion_claim_sources
                                || expected.completion_receipts != *completion_receipts
                            {
                                return Err(LegalizationError::custody()
                                    .attributed(function.machine, Some(*psi_operation)));
                            }
                        }
                    }
                }
            }
            for block in &function.graph.blocks {
                if let TargetControlTerminator::ExternalCompletion {
                    psi_edge,
                    boundary,
                    binding: ExternalCompletionBinding::Checked { callee, origin, .. },
                    ..
                } = &block.terminator
                {
                    match origin {
                        NativeCallOrigin::Authored => {
                            // External completions cross a module boundary, so they must trace back to a
                            // program entry or an installed provider rather than an authored local call.
                            return Err(
                                LegalizationError::custody().attributed(function.machine, None)
                            );
                        }
                        NativeCallOrigin::ProgramEntry {
                            boundary: origin_boundary,
                            entry,
                            source_signature,
                            ..
                        } => {
                            let binding = input.program_entry.ok_or_else(|| {
                                LegalizationError::custody().attributed(function.machine, None)
                            })?;
                            if *origin_boundary != *boundary
                                || binding.boundary != *boundary
                                || binding.entry != *entry
                                || binding.source_signature != *source_signature
                                || *callee != *entry
                            {
                                return Err(
                                    LegalizationError::custody().attributed(function.machine, None)
                                );
                            }
                        }
                        NativeCallOrigin::InstalledProvider {
                            boundary: origin_boundary,
                            provider,
                            completion_claim_sources,
                            completion_receipts,
                        } => {
                            let key = (
                                function.machine,
                                InvocationSite::ExternalCompletion(*psi_edge),
                                *boundary,
                            );
                            let expected = installed_calls
                                .binary_search_by_key(&key, |(existing, _)| *existing)
                                .ok()
                                .map(|idx| &installed_calls[idx].1)
                                .ok_or_else(|| {
                                    LegalizationError::custody().attributed(function.machine, None)
                                })?;
                            if *origin_boundary != *boundary
                                || expected.provider != *provider
                                || provider.boundary != *boundary
                                || *callee != expected.provider.candidate
                                || expected.completion_claim_sources != *completion_claim_sources
                                || expected.completion_receipts != *completion_receipts
                            {
                                return Err(
                                    LegalizationError::custody().attributed(function.machine, None)
                                );
                            }
                        }
                    }
                }
            }
            Ok(())
        };
    if worker_budget::current_workers() > 1 && native.functions.len() >= 2 {
        use worker_budget::prelude::*;
        native.functions.par_iter().try_for_each(check_function)?;
    } else {
        native.functions.iter().try_for_each(check_function)?;
    }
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
    use semantic_vocabulary::BoundaryMachineId;
    use target_operations::{BoundaryExecutionBinding, CompilerBuiltinExecution};
    let scan_consumed = |function: &target_operations::TargetFunction| -> Vec<BoundaryMachineId> {
        function
            .graph
            .operations()
            .filter_map(|operation| {
                if let TargetUnitOperation::NearestIeeeFloatArithmetic { boundary, .. } = operation
                {
                    Some(*boundary)
                } else {
                    None
                }
            })
            .collect()
    };
    let mut consumed: Vec<_> =
        if worker_budget::current_workers() > 1 && native.functions.len() >= 2 {
            use worker_budget::prelude::*;
            native
                .functions
                .par_iter()
                .map(scan_consumed)
                .collect::<Vec<_>>()
                .into_iter()
                .flatten()
                .collect()
        } else {
            native.functions.iter().flat_map(scan_consumed).collect()
        };
    if consumed.is_empty() {
        return Ok(());
    }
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
    for operation in native
        .functions
        .iter()
        .flat_map(|function| function.graph.operations())
    {
        let TargetUnitOperation::NearestIeeeFloatArithmetic {
            boundary,
            realization,
            execution,
            ..
        } = operation
        else {
            continue;
        };
        let Ok(index) = executions.binary_search_by_key(boundary, |(id, _)| *id) else {
            continue;
        };
        let expected = executions[index].1;
        if expected
            != (CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
                operation: realization.operation,
                format: realization.format,
            })
            || *execution != BoundaryExecutionBinding::CompilerBuiltin(expected)
        {
            return Err(LegalizationError::custody());
        }
    }
    Ok(())
}
