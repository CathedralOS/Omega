//! Join a selected native provider plan to exports independently verified from a component.
// Role: validates that every row of a selected `ProviderPlan` is a checked adapter backed by an exported candidate in `VerifiedComponent` with no unresolved installation dependencies.

use build_providers::plans::{ProviderBinding, ProviderPlan};
use component_description::VerifiedComponent;

pub(super) fn selected_plan_export_positions(
    component: &VerifiedComponent,
    plan: &ProviderPlan,
) -> Result<Vec<usize>, IndependentRealizationMismatch> {
    if plan.provider_type.is_empty() {
        return Err(IndependentRealizationMismatch::EmptyProviderType {
            plan: std::sync::Arc::from(plan.name.as_ref()),
        });
    }
    let coverage = plan.validate_against_schema();
    if plan.rows.is_empty() || !coverage.is_empty() {
        return Err(IndependentRealizationMismatch::InvalidPlan {
            plan: std::sync::Arc::from(plan.name.as_ref()),
            detail: coverage.join("; ").into(),
        });
    }
    for row in &plan.rows {
        if !matches!(row.binding, ProviderBinding::CheckedAdapter { .. }) {
            return Err(IndependentRealizationMismatch::UncheckedRow {
                requirement_identity: std::sync::Arc::from(
                    plan.identities.text(row.requirement_identity),
                ),
            });
        }
    }
    let rows =
        target_provider_admission::selected_provider_candidate_rows(plan, component.module())
            .map_err(|detail| IndependentRealizationMismatch::InvalidPlan {
                plan: std::sync::Arc::from(plan.name.as_ref()),
                detail: detail.into(),
            })?;
    let mut exports = Vec::with_capacity(rows.len());
    for projected in rows {
        if projected.candidate_positions.is_empty() {
            return Err(IndependentRealizationMismatch::MissingRealization {
                requirement_identity: std::sync::Arc::from(
                    plan.identity_text(projected.row.requirement_identity),
                ),
            });
        }
        for position in projected.candidate_positions {
            let candidate = &component.module().interfaces.provider_candidates[position];
            let requirement = component
                .module()
                .identities
                .text(candidate.requirement_identity)
                .unwrap_or_default();
            if !component.exports_candidate_at(position) {
                return Err(IndependentRealizationMismatch::MissingExport {
                    requirement_identity: std::sync::Arc::from(requirement),
                });
            }
            exports.push(position);
        }
    }
    let dependencies = &component
        .module()
        .interfaces
        .root_service_reach
        .installation_dependencies;
    if !dependencies.is_empty() {
        let unresolved: Vec<std::sync::Arc<str>> = dependencies
            .iter()
            .map(|dependency| {
                std::sync::Arc::from(
                    component
                        .module()
                        .identities
                        .text(dependency.requirement_identity)
                        .unwrap_or_default(),
                )
            })
            .collect();
        return Err(IndependentRealizationMismatch::UnresolvedInstallationRows {
            requirement_identities: unresolved,
        });
    }
    Ok(exports)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum IndependentRealizationMismatch {
    EmptyProviderType {
        plan: std::sync::Arc<str>,
    },
    InvalidPlan {
        plan: std::sync::Arc<str>,
        detail: std::sync::Arc<str>,
    },
    UncheckedRow {
        requirement_identity: std::sync::Arc<str>,
    },
    MissingRealization {
        requirement_identity: std::sync::Arc<str>,
    },
    MissingExport {
        requirement_identity: std::sync::Arc<str>,
    },
    UnresolvedInstallationRows {
        requirement_identities: Vec<std::sync::Arc<str>>,
    },
}

impl std::fmt::Display for IndependentRealizationMismatch {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptyProviderType { plan } => {
                write!(formatter, "selected plan `{plan}` names no provider type")
            }
            Self::InvalidPlan { plan, detail } => {
                write!(
                    formatter,
                    "selected plan `{plan}` is not a valid selection: {detail}"
                )
            }
            Self::UncheckedRow {
                requirement_identity,
            } => write!(
                formatter,
                "requirement `{requirement_identity}` is not realized by a checked adapter"
            ),
            Self::MissingRealization {
                requirement_identity,
            } => write!(
                formatter,
                "verified component realizes no candidate for `{requirement_identity}`"
            ),
            Self::MissingExport {
                requirement_identity,
            } => write!(
                formatter,
                "description exports no realization row for `{requirement_identity}`"
            ),
            Self::UnresolvedInstallationRows {
                requirement_identities,
            } => {
                write!(
                    formatter,
                    "verified component retains {} unresolved installation-bound requirement row(s) (",
                    requirement_identities.len(),
                )?;
                for (index, identity) in requirement_identities.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(", ")?;
                    }
                    formatter.write_str(identity)?;
                }
                formatter.write_str(
                    "); its service bounds are obligations installation still owes, not resolved reach",
                )
            }
        }
    }
}

impl std::error::Error for IndependentRealizationMismatch {}
