// Binds a reference executor's demanded numeric imports to checked provider
// rows and exact published Psi, producing an `AdmittedTerminalIntrinsics`
// table sealed to the admitting `TerminalExecutionIdentity`.
//
// `admit_terminal_intrinsics` first checks that every retained external
// provider row belongs to its selected declaring owner
// (`selection::validate_external_provider_owners`). It then walks each demanded
// boundary via `visit_selected_intrinsics`, reconciles the selected external
// execution identity against `boundary.numeric_intrinsic`, maps it into the
// closed IEEE catalog (`catalog::catalog_realization`), verifies completion,
// termination, membership, and scalar/classification signature parity
// (`signature::boundary_contract_matches_selected_schema` and
// `signature::float_arithmetic_signature`), and rejects competing selections
// for the same `BoundaryMachineId`. Constant evaluation can further close
// compiler-owned `NumericPrimitive` calls via `direct::with_direct_numeric`.
//
// Scope boundary: this crate admits IEEE float numeric intrinsics only.
// Non-numeric compiler intrinsics are refused here and require separate host
// or physical admission.
//
// Unit tests live in `tests.rs` (custody sealing, numeric meaning
// reconciliation, demand-scoped owner checks, catalog conversions, and slot
// lookup) and in `direct.rs` (x86 AVX/FMA3 deployment feature checks).

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
mod catalog;
mod direct;
pub use catalog::catalog_realization;
pub use direct::direct_numeric_target;
pub mod selection;
pub mod signature;
use diagnostics::Diagnostic;
pub use provider_correspondence::CompilerIntrinsicPlanProvenance;
use selection::validate_external_provider_owners;
use target_vocabulary::NearestIeeeFloatArithmeticRealization;
#[derive(Debug, Clone)]
pub struct AdmittedTerminalIntrinsics {
    terminal: terminal_codec::TerminalExecutionIdentity, // Custody token; `operations_for` refuses any other artifact.
    operations: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        NearestIeeeFloatArithmeticRealization,
    )>, // Unique per `BoundaryMachineId`.
    operations_sorted: bool, // True while `operations` stays strictly ascending by `BoundaryMachineId`, enabling binary search in `find_operation_index`.
}

impl AdmittedTerminalIntrinsics {
    pub fn terminal(&self) -> &terminal_codec::TerminalExecutionIdentity {
        &self.terminal
    }

    /// Borrow the complete selected operation set only for the execution that admitted it.
    pub fn operations_for(
        &self,
        receiving: &terminal_codec::TerminalExecutionIdentity,
    ) -> Result<
        &[(
            semantic_vocabulary::BoundaryMachineId,
            NearestIeeeFloatArithmeticRealization,
        )],
        &'static str,
    > {
        if self.terminal() != receiving {
            return Err("semantic intrinsic admission belongs to another Terminal artifact");
        }
        Ok(&self.operations)
    }

    pub(crate) fn find_operation_index(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<usize> {
        if self.operations_sorted {
            self.operations
                .binary_search_by_key(&boundary, |(slot, _)| *slot)
                .ok()
        } else {
            self.operations
                .iter()
                .position(|(slot, _)| *slot == boundary)
        }
    }

    pub fn realizes(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        self.find_operation_index(boundary).is_some()
    }
}

pub fn admit_terminal_intrinsics<'selection>(
    artifact: terminal_codec::TerminalExecutionView<'_>,
    selected: &'selection build_providers::selections::SelectedProviderPlanFacts,
    provenance: impl ExactSizeIterator<Item = CompilerIntrinsicPlanProvenance<'selection>>,
    demanded: &[String],
) -> Result<AdmittedTerminalIntrinsics, Vec<Diagnostic>> {
    let module = artifact.module();
    validate_external_provider_owners(module, selected).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NumericIntrinsicInvalid),
        ]
    })?;
    let mut operations: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        NearestIeeeFloatArithmeticRealization,
    )> = Vec::with_capacity(demanded.len());
    let mut operations_sorted = true;
    provider_correspondence::intrinsic_selection::visit_selected_intrinsics(
        selected,
        provenance,
        demanded,
        module,
        |requirement, row, boundary, callable| {
            let plan = &selected.plans()[row.plan_index];
            let identity = provider_correspondence::selected_external_execution(
                &module.interfaces.external_providers,
                &module.identities,
                &callable.source.machine,
                plan,
                row.row,
                row.execution,
                row.external_realization,
            )
            .and_then(|identity| {
                provider_correspondence::external_providers::reconcile_numeric_meaning(
                    boundary.numeric_intrinsic,
                    identity,
                )
                .map_err(str::to_owned)?;
                Ok(identity)
            })
            .map_err(|reason| {
                Diagnostic::error(format!("Terminal boundary `{requirement}` {reason}"))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NumericIntrinsicInvalid)
            })?;
            let refuse = |reason: &str| {
                Diagnostic::error(format!(
                    "selected Terminal intrinsic `{}` {reason}",
                    row.requirement_identity
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::NumericIntrinsicInvalid)
            };
            let identity = identity.ok_or_else(|| refuse("has no closed catalog execution"))?;
            if !identity.is_numeric() {
                return Err(refuse("requires separate host or physical admission"));
            }
            let format = boundary
                .numeric_intrinsic
                .and_then(|meaning| meaning.builtin_format())
                .map(Into::into);
            let realization = catalog_realization(identity, format)
                .ok_or_else(|| refuse("has no closed catalog execution"))?;
            if !signature::boundary_contract_matches_selected_schema(
                module,
                boundary,
                plan,
                row.requirement_identity,
            ) || boundary.completion != semantic_vocabulary::BoundaryCompletion::NormalReturn
            {
                return Err(refuse(
                    "differs from its exact selected completion contract",
                ));
            }
            let realization = signature::float_arithmetic_signature(realization, boundary, module)
                .map_err(|reason| refuse(&reason))?;
            // Track whether boundary IDs arrive in strictly ascending order so
            // duplicate detection and later lookups stay O(log n) in the common
            // sorted case without paying for a sort upfront.
            if operations_sorted {
                if let Some(&(last_slot, _)) = operations.last() {
                    if boundary.id == last_slot {
                        return Err(refuse("has competing selected executions"));
                    }
                    if boundary.id < last_slot {
                        if operations
                            .binary_search_by_key(&boundary.id, |(slot, _)| *slot)
                            .is_ok()
                        {
                            return Err(refuse("has competing selected executions"));
                        }
                        operations_sorted = false;
                    }
                }
            } else if operations.iter().any(|(slot, _)| *slot == boundary.id) {
                return Err(refuse("has competing selected executions"));
            }
            operations.push((boundary.id, realization));
            Ok(())
        },
    )?;
    Ok(AdmittedTerminalIntrinsics {
        terminal: artifact.custody_identity(),
        operations,
        operations_sorted,
    })
}

#[cfg(test)]
mod tests;
