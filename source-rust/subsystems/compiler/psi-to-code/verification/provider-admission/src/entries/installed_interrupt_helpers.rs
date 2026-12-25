// Support module pre-computing verified installed-interrupt helper answers once
// per cohort for stage 04 preparation without coupling stage 05 to admission.

use crate::AdmittedInstalledInterruptCohort;
use language_core::static_interrupts::StaticInterruptOperation;
use provider_cohorts::helpers::{
    Associations, HelperAnswer, OperationSite, PreparedHelperCohort, require_answer,
};
pub use provider_cohorts::helpers::{Rows, checked_helpers};
use terminal_psi::{OperationKind, TerminalModule, TerminalPsiIdentity};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedInstalledInterruptHelpers {
    installers: Vec<semantic_vocabulary::BoundaryMachineId>,
    psi: TerminalPsiIdentity, // Identity of the module being verified; must match `cohort_psi`.
    cohort_psi: TerminalPsiIdentity, // Identity recorded on the admitted cohort; mismatches reject in `verify`.
    answers: Vec<(OperationSite, HelperAnswer)>, // Pre-adjudicated `(kind, Result)` per helper site, ordered by `PreparedHelperCohort`.
}

impl PreparedInstalledInterruptHelpers {
    pub fn empty(psi: TerminalPsiIdentity) -> Self {
        Self {
            psi,
            cohort_psi: psi,
            installers: Vec::new(),
            answers: Vec::new(),
        }
    }
    pub fn new(
        psi: TerminalPsiIdentity,
        module: &TerminalModule,
        cohort: &AdmittedInstalledInterruptCohort,
    ) -> Self {
        let mut installers: Vec<_> = cohort
            .scopes()
            .iter()
            .map(|scope| scope.boundary())
            .collect();
        installers.sort_unstable();
        installers.dedup();
        installers.retain(|boundary| {
            module
                .boundary_machine(*boundary)
                .and_then(|row| row.declaration.as_ref())
                .and_then(|row| row.execution.static_interrupt_operation())
                == Some(StaticInterruptOperation::Install)
        });
        if cohort.helpers().is_empty() || psi != cohort.psi() {
            return Self {
                psi,
                cohort_psi: cohort.psi(),
                installers,
                answers: Vec::new(),
            };
        }
        let prepared = PreparedHelperCohort::new(cohort);
        let operations = Rows::new(module.machines.iter().flat_map(|machine| {
            machine
                .operations()
                .map(move |row| ((machine.id, row.id), row))
        }));
        let registrations = Rows::new(
            module
                .interfaces
                .installed_interrupt_registrations
                .iter()
                .map(|row| ((row.machine, row.operation), row)),
        );
        let callbacks = Associations::new(
            module
                .interfaces
                .installed_interrupt_registrations
                .iter()
                .flat_map(|row| {
                    row.callbacks.iter().map(move |callback| {
                        (
                            ((row.machine, row.operation), callback.application_index),
                            callback,
                        )
                    })
                }),
        );
        let mut answers = Vec::with_capacity(prepared.helper_groups().len());
        for (operation, helpers) in prepared.helper_groups() {
            let Some(first) = helpers.first() else {
                continue;
            };
            let kind = first.kind();
            let answer = (|| {
                prepared.require(operation, kind)?;
                let [source] = operations.get(operation) else {
                    return Err("interrupt helper lost its unique Terminal operation");
                };
                let OperationKind::BoundaryCall { boundary, .. } = source.kind else {
                    return Err("interrupt helper is no longer its admitted boundary call");
                };
                if module
                    .boundary_machine(boundary)
                    .and_then(|row| row.declaration.as_ref())
                    .and_then(|row| row.execution.static_interrupt_operation())
                    != Some(kind)
                {
                    return Err("interrupt helper changed its authenticated operation kind");
                }
                for helper in helpers {
                    let scope = prepared.scope(helper)?;
                    let [registration] = registrations.get((scope.machine(), scope.operation()))
                    else {
                        return Err(
                            "interrupt helper lost its unique retained installation request",
                        );
                    };
                    let [source] = operations.get((scope.machine(), scope.operation())) else {
                        return Err("interrupt helper installation has no unique source operation");
                    };
                    if !matches!(&source.kind, OperationKind::BoundaryCall { boundary, arguments, structural_arguments, .. }
                        if *boundary == scope.boundary() && arguments.is_empty() && structural_arguments.as_slice() == scope.arguments())
                        || registration.installer != scope.boundary()
                    {
                        return Err(
                            "interrupt helper installation changed its boundary or retained operands",
                        );
                    }
                    let callback = callbacks
                        .unique(
                            (scope.machine(), scope.operation()),
                            helper.callback_application(),
                        )
                        .ok_or("interrupt helper lost its designated acknowledgement entry")?;
                    let entry = prepared.entry(helper)?;
                    if !callback.entry_admitted
                        || callback.registrar_machine != scope.machine()
                        || callback.registrar != scope.operation()
                        || entry.placement.static_machine_ordinal != callback.static_machine_ordinal
                        || entry.placement.canonical_requirement_overload.as_ref()
                            != callback.requirement.as_ref()
                        || entry.placement.contract_commitment != callback.body.contract
                        || entry.callback_function.caller() != psi
                        || entry.callback_function.callback_thunk_placement_index()
                            != Some(entry.placement_index)
                    {
                        return Err(
                            "interrupt helper changed its admitted callback identity or contract",
                        );
                    }
                }
                Ok(())
            })();
            answers.push((operation, (kind, answer)));
        }
        Self {
            psi,
            cohort_psi: cohort.psi(),
            installers,
            answers,
        }
    }

    pub fn admits_installer(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        self.installers.binary_search(&boundary).is_ok()
    }

    pub fn verify(
        &self,
        operation: OperationSite,
        kind: StaticInterruptOperation,
    ) -> Result<(), &'static str> {
        if self.psi != self.cohort_psi {
            return Err("interrupt helper cohort belongs to another Terminal program");
        }
        require_answer(&self.answers, operation, kind)
    }
}
