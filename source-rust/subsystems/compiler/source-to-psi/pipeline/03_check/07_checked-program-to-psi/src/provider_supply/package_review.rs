//! Close the package's source coordinates before target planning. The review
//! inventory includes every Build binding for this deployment, including rows
//! absent from a runnable entry's call graph.
use super::SourcePackageReviewRequirements;
use crate::{AcceptedTerminalSource, DeclaredBoundaryRequirement};
use diagnostics::Diagnostic;
use semantic_vocabulary::MachineId;

impl AcceptedTerminalSource {
    pub(super) fn source_package_review_requirements(
        &self,
        target: &str,
        supplies: &[provider_choice_inputs::NativeBuildSupply],
        declared: &[DeclaredBoundaryRequirement],
        provider_bodies: impl IntoIterator<Item = MachineId>,
        admitted_paths: Vec<psi_provider_selections::dependency_reach::AdmittedUnsafeCall>,
    ) -> SourcePackageReviewRequirements {
        let unavailable = |what: &str| {
            vec![
                Diagnostic::error(format!(
                    "package review cannot retain {what} from the accepted declaration"
                ))
                .with_refusal_kind(diagnostics::PublicationRefusalKind::PackageReviewRefused),
            ]
        };
        let numeric = self
            .publish_package_review_numeric_requirements(provider_bodies)
            .map_err(unavailable);
        let bindings = (|| {
            let mut supplies = supplies
                .iter()
                .filter(|supply| supply.selection.target.canonical_name() == target)
                .peekable();
            if supplies.peek().is_none() {
                return Ok(Default::default());
            }
            let key = |row: &DeclaredBoundaryRequirement| {
                (
                    row.slot.arena_index(),
                    row.slot.generation(),
                    row.requirement.arena_index(),
                    row.requirement.generation(),
                )
            };
            let mut sorted_declared = Vec::new();
            let use_borrowed = if declared.len() <= 1 {
                true
            } else if declared.is_sorted_by_key(key) {
                if declared
                    .windows(2)
                    .any(|pair| key(&pair[0]) == key(&pair[1]))
                {
                    return Err(unavailable(
                        "one accepted declaration for a native requirement",
                    ));
                }
                true
            } else {
                sorted_declared = declared.iter().collect();
                sorted_declared.sort_unstable_by_key(|row| key(row));
                if sorted_declared
                    .windows(2)
                    .any(|pair| key(pair[0]) == key(pair[1]))
                {
                    return Err(unavailable(
                        "one accepted declaration for a native requirement",
                    ));
                }
                false
            };
            let mut bindings = source_provider_publication::SourceNativeBindingInventory::default();
            let typed = self.source();
            for supply in supplies {
                let selection = &supply.selection;
                let generic_import = selection.application.is_none()
                    && matches!(
                        selection.locator,
                        semantic_vocabulary::NativeBindingLocator::Import(_)
                    )
                    && !typed
                        .declaration_type_parameters(selection.requirement)
                        .is_empty();
                let before = bindings.applications.len();
                let slot = (
                    selection.subject.arena_index(),
                    selection.subject.generation(),
                );
                let mut visit_row =
                    |row: &DeclaredBoundaryRequirement| -> Result<(), Vec<Diagnostic>> {
                        if generic_import && row.requirement == selection.requirement {
                            return Ok(());
                        }
                        let binding = supply.materialization_for(typed, row.requirement).map_err(
                            |reason| {
                                vec![Diagnostic::error(reason).with_refusal_kind(
                                    diagnostics::PublicationRefusalKind::PackageReviewRefused,
                                )]
                            },
                        )?;
                        if let Some(binding) = binding {
                            bindings.applications.push((row.boundary, binding));
                        }
                        Ok(())
                    };
                if use_borrowed {
                    let start = declared.partition_point(|row| {
                        (row.slot.arena_index(), row.slot.generation()) < slot
                    });
                    for row in declared[start..]
                        .iter()
                        .take_while(|row| row.slot == selection.subject)
                    {
                        visit_row(row)?;
                    }
                } else {
                    let start = sorted_declared.partition_point(|row| {
                        (row.slot.arena_index(), row.slot.generation()) < slot
                    });
                    for &row in sorted_declared[start..]
                        .iter()
                        .take_while(|row| row.slot == selection.subject)
                    {
                        visit_row(row)?;
                    }
                }
                if bindings.applications.len() == before {
                    if generic_import {
                        let materialization = supply
                            .materialization_for(typed, selection.requirement)
                            .map_err(|reason| {
                                vec![Diagnostic::error(reason).with_refusal_kind(
                                    diagnostics::PublicationRefusalKind::PackageReviewRefused,
                                )]
                            })?
                            .ok_or_else(|| {
                                unavailable("the generic import's checked declaration")
                            })?;
                        bindings.unused_generic_imports.push(materialization);
                        continue;
                    }
                    let name = typed.symbols.display_path(selection.requirement, "::");
                    let diagnostic = Diagnostic::error(format!(
                        "no accepted application of native requirement `{name}` for `{target}` during package review"
                    ))
                    .with_source_span(selection.source_span)
                    .with_refusal_kind(diagnostics::PublicationRefusalKind::PackageReviewRefused);
                    return Err(vec![diagnostic]);
                }
            }
            Ok(bindings)
        })();
        SourcePackageReviewRequirements {
            numeric,
            bindings,
            admitted_paths,
        }
    }
}
