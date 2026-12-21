// Authorizes and validates lowered static-interrupt helper and installation
// operations against the separately admitted interrupt cohort and source calls.

use provider_admission::AdmittedInstalledInterruptCohort;
use provider_admission::installed_interrupt_helpers::{PreparedInstalledInterruptHelpers, Rows};
use semantic_vocabulary::{MachineId, OperationId};

pub(crate) struct PreparedInstallationSources<'a> {
    operations: Rows<&'a abstract_operations::AbstractOperation>,
}
impl<'a> PreparedInstallationSources<'a> {
    fn new(source: &'a abstract_operations::AbstractOperationPlan) -> Self {
        Self {
            operations: Rows::new(source.functions.iter().flat_map(|function| {
                function.operations().filter_map(move |row| {
                    if let abstract_operations::AbstractOperation::BoundaryCall {
                        psi_operation,
                        ..
                    } = row
                    {
                        Some(((function.machine, *psi_operation), row))
                    } else {
                        None
                    }
                })
            })),
        }
    }
    pub(crate) fn boundary_calls(
        &self,
        operation: (MachineId, OperationId),
    ) -> &[&'a abstract_operations::AbstractOperation] {
        self.operations.get(operation)
    }
}

/// Join retained execution to separately admitted installation authority.
/// Source-to-target operand preservation belongs to the independent audit.
pub(crate) fn authorize_target(
    target: &target_operations::TargetOperationPlan,
    helpers: &PreparedInstalledInterruptHelpers,
    cohort: &AdmittedInstalledInterruptCohort,
) -> Result<(), crate::preparation::LegalizationError> {
    use target_operations::{InstallationCallRole, TargetUnitOperation};
    let fail = |operation, reason| {
        crate::preparation::LegalizationError::InstalledInterruptAssociation { operation, reason }
    };
    if cohort.psi() != target.psi {
        return Err(fail(
            None,
            "interrupt helper cohort belongs to another Terminal program",
        ));
    }

    let mut scopes = None;
    for (machine, row) in target.functions.iter().flat_map(|function| {
        function
            .graph
            .operations()
            .map(move |row| (function.machine, row))
    }) {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 85+ variant TargetUnitOperation catalog"
        )]
        match row {
            TargetUnitOperation::StaticInterrupt {
                psi_operation,
                operation,
                ..
            } => helpers
                .verify((machine, *psi_operation), *operation)
                .map_err(|reason| fail(Some(*psi_operation), reason))?,
            TargetUnitOperation::InstallStaticInterrupt {
                psi_operation,
                boundary,
                arguments,
                calls,
                ..
            } => {
                let scopes = scopes.get_or_insert_with(|| {
                    Rows::new(
                        cohort
                            .scopes()
                            .iter()
                            .map(|scope| ((scope.machine(), scope.operation()), scope)),
                    )
                });
                let [scope] = scopes.get((machine, *psi_operation)) else {
                    return Err(fail(
                        Some(*psi_operation),
                        "installation has no unique admitted Scope",
                    ));
                };
                if scope.boundary() != *boundary
                    || scope.arguments() != arguments.as_slice()
                    || calls[0].role != InstallationCallRole::Validate
                    || calls[0].callee != scope.validator()
                    || calls[1].role != InstallationCallRole::Work
                    || calls[1].callee != scope.work()
                {
                    return Err(fail(
                        Some(*psi_operation),
                        "installation changed its admitted operands or selected helper calls",
                    ));
                }
                if !helpers.admits_installer(*boundary) {
                    return Err(fail(
                        Some(*psi_operation),
                        "installation changed its authenticated declaration",
                    ));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

pub(crate) fn validate_target(
    target: &target_operations::TargetOperationPlan,
    helpers: &PreparedInstalledInterruptHelpers,
    cohort: &AdmittedInstalledInterruptCohort,
    abstract_plan: &abstract_operations::AbstractOperationPlan,
) -> Result<(), crate::preparation::LegalizationError> {
    authorize_target(target, helpers, cohort)?;
    let has_interrupt_ops = target.functions.iter().any(|function| {
        function.graph.operations().any(|row| {
            matches!(
                row,
                target_operations::TargetUnitOperation::StaticInterrupt { .. }
                    | target_operations::TargetUnitOperation::InstallStaticInterrupt { .. }
            )
        })
    });
    if !has_interrupt_ops {
        return Ok(());
    }
    let fail = |operation, reason| {
        crate::preparation::LegalizationError::InstalledInterruptAssociation { operation, reason }
    };
    let sources = PreparedInstallationSources::new(abstract_plan);
    for (machine, row) in target.functions.iter().flat_map(|function| {
        function
            .graph
            .operations()
            .map(move |row| (function.machine, row))
    }) {
        if let target_operations::TargetUnitOperation::StaticInterrupt {
            psi_operation,
            boundary,
            token,
            ..
        } = row
            && !sources.boundary_calls((machine, *psi_operation)).iter().any(|source|
                matches!(source, abstract_operations::AbstractOperation::BoundaryCall { psi_operation: actual_operation, boundary: actual, arguments, structural_arguments, .. }
                    if actual_operation == psi_operation && actual == boundary && arguments.is_empty() && structural_arguments.as_slice() == std::slice::from_ref(token))) {
                return Err(fail(Some(*psi_operation), "interrupt helper changed its exact boundary or token operand"));
        }
    }
    crate::preparation::interrupt_installation::validate_target(target, &sources)
}
