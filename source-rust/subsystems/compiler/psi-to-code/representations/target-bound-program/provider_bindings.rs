// Scoped provider bindings and checked-adapter rows retained from selected Build provider plans for a native entry.

use crate::builtins::SelectedCompilerBuiltin;

/// Provider rows selected for the reachable boundaries of one native entry.
pub struct ScopedProviderBindings {
    pub external_bindings: Vec<calling_conventions::ExternalBindingRow>,
    pub demands: Vec<std::sync::Arc<str>>,
    pub compiler_builtins: Vec<SelectedCompilerBuiltin>,
    pub boundary_application_coverage: boundary_applications::TerminalBoundaryApplicationCoverage,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProviderAdapter {
    pub provider_declaration: std::sync::Arc<str>, // Selecting declaration, independent of the realizing callable.
    pub provider_plan_digest: semantic_vocabulary::provider_identity::ProviderPlanDigest, // Full originating plan identity; report fingerprints cannot select it.
    pub selected_requirement_identity: std::sync::Arc<str>, // Original row before specialization or target-family aliasing.
    pub requirement_identity: std::sync::Arc<str>,
    pub provider_identity: std::sync::Arc<str>,
    pub machine_identity: std::sync::Arc<str>,
}

/// Adapter rows derived from one selected provider closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProviderAdapters {
    selection: build_providers::selections::SelectedProviderClosureDigest, // Preserved even after `without_imports` or `with_direct_checked_adapters` adjusts `rows`.
    rows: std::sync::Arc<[SelectedProviderAdapter]>, // Shared across clones; replaced with a fresh `Arc` only when rows change.
}

impl SelectedProviderAdapters {
    pub fn from_selected_plans(
        selected: &build_providers::selections::SelectedProviderPlanFacts,
    ) -> Result<Self, String> {
        Ok(Self {
            rows: retain_selected_provider_adapters(selected)?.into(),
            selection: selected.identity_digest(),
        })
    }

    /// An independent requirement enters its installed supplier through an import.
    /// Keep the complete selection identity while excluding its local body from reach.
    pub fn without_imports(
        mut self,
        imported: &[semantic_vocabulary::provider_identity::ProviderPlanDigest],
    ) -> Self {
        if imported.is_empty() || self.rows.is_empty() {
            return self;
        }
        // Avoid allocating a sorted scratch buffer for tiny import lists; switch
        // to binary search once `imported` has more than 4 digests.
        let sorted_imported: Option<Vec<[u8; 32]>> =
            if imported.len() > 4 && !imported.is_sorted_by_key(|digest| *digest.as_bytes()) {
                let mut digests: Vec<[u8; 32]> =
                    imported.iter().map(|digest| *digest.as_bytes()).collect();
                digests.sort_unstable();
                digests.dedup();
                Some(digests)
            } else {
                None
            };
        let is_imported = |digest: &semantic_vocabulary::provider_identity::ProviderPlanDigest| {
            if let Some(sorted) = &sorted_imported {
                sorted.binary_search(digest.as_bytes()).is_ok()
            } else if imported.len() > 4 {
                imported
                    .binary_search_by_key(digest.as_bytes(), |entry| *entry.as_bytes())
                    .is_ok()
            } else {
                imported.contains(digest)
            }
        };
        if let Some(first_removed) = self
            .rows
            .iter()
            .position(|row| is_imported(&row.provider_plan_digest))
        {
            let mut retained = Vec::with_capacity(self.rows.len() - 1);
            retained.extend_from_slice(&self.rows[..first_removed]);
            retained.extend(
                self.rows[first_removed + 1..]
                    .iter()
                    .filter(|row| !is_imported(&row.provider_plan_digest))
                    .cloned(),
            );
            self.rows = retained.into();
        }
        self
    }

    /// Append checked-machine realizations owned by direct boundary leaves
    /// (such as target-realized checked float machines) while preserving the
    /// selected provider closure identity.
    pub fn with_direct_checked_adapters(
        mut self,
        direct_leaves: &[direct_boundary_bindings::DirectBoundaryLeaf],
    ) -> Result<Self, String> {
        let mut extra = Vec::new();
        for leaf in direct_leaves {
            let direct_boundary_bindings::DirectBoundaryExecution::CheckedMachine {
                provider_declaration,
                provider_identity,
                machine_identity,
            } = &leaf.execution
            else {
                continue;
            };
            let [row] = leaf.plan.rows.as_slice() else {
                return Err("checked direct leaf does not retain one callable row".into());
            };
            let build_providers::plans::ProviderBinding::CheckedAdapter {
                machine_identity: row_machine,
                machine_package_identity,
            } = &row.binding
            else {
                return Err("checked direct leaf lost its checked-adapter binding".into());
            };
            let requirement = leaf.plan.identities.text(row.requirement_identity);
            if provider_declaration.is_empty()
                || provider_identity.is_empty()
                || machine_identity.is_empty()
                || requirement.is_empty()
                || leaf.plan.provider_declaration.as_deref() != Some(provider_declaration.as_ref())
                || leaf.plan.provider_type.as_ref() != provider_identity.as_ref()
                || leaf.plan.identity_text(*row_machine) != machine_identity.as_ref()
                || *machine_package_identity != leaf.plan.origin_package_identity
            {
                return Err("checked direct leaf has incomplete checked-adapter custody".into());
            }
            let requirement: std::sync::Arc<str> = std::sync::Arc::from(requirement);
            extra.push(SelectedProviderAdapter {
                provider_declaration: std::sync::Arc::clone(provider_declaration),
                provider_plan_digest: leaf.plan.identity_digest(),
                selected_requirement_identity: std::sync::Arc::clone(&requirement),
                requirement_identity: requirement,
                provider_identity: std::sync::Arc::clone(provider_identity),
                machine_identity: std::sync::Arc::clone(machine_identity),
            });
        }
        if !extra.is_empty() {
            let mut rows = self.rows.to_vec();
            rows.extend(extra);
            self.rows = rows.into();
        }
        Ok(self)
    }

    pub fn require_selection(
        &self,
        selected: &build_providers::selections::SelectedProviderPlanFacts,
    ) -> Result<(), &'static str> {
        if self.selection != selected.identity_digest() {
            return Err("physical adapter rows belong to another provider selection");
        }
        Ok(())
    }

    pub(crate) const fn selection_digest(
        &self,
    ) -> build_providers::selections::SelectedProviderClosureDigest {
        self.selection
    }

    pub fn rows(&self) -> &[SelectedProviderAdapter] {
        &self.rows
    }
}

pub fn retain_selected_provider_adapters(
    selected: &build_providers::selections::SelectedProviderPlanFacts,
) -> Result<Vec<SelectedProviderAdapter>, String> {
    let mut adapters = Vec::new();
    for ((plan, report_fingerprint), plan_digest) in selected
        .plans_with_report_fingerprints()
        .zip(selected.plan_digests().iter().copied())
    {
        let mut owner: Option<std::sync::Arc<str>> = None;
        let mut provider_identity: Option<std::sync::Arc<str>> = None;
        for row in &plan.rows {
            let build_providers::plans::ProviderBinding::CheckedAdapter {
                machine_identity,
                machine_package_identity,
            } = &row.binding
            else {
                continue;
            };
            let selected_requirement_text = plan.identities.text(row.requirement_identity);
            if plan.provider_type.is_empty()
                || selected_requirement_text.is_empty()
                || plan.identity_text(*machine_identity).is_empty()
                || *machine_package_identity != plan.origin_package_identity
            {
                return Err(format!(
                    "selected ProviderPlan `{}` has incomplete checked-adapter custody",
                    plan.name
                ));
            }
            let owner = match &owner {
                Some(owner) => std::sync::Arc::clone(owner),
                None => {
                    let declared = plan
                        .provider_declaration
                        .as_deref()
                        .filter(|owner| !owner.is_empty())
                        .ok_or("native checked provider plan has no exact selecting declaration")?;
                    let shared: std::sync::Arc<str> = std::sync::Arc::from(declared);
                    owner = Some(std::sync::Arc::clone(&shared));
                    shared
                }
            };
            let provider_identity = match &provider_identity {
                Some(identity) => std::sync::Arc::clone(identity),
                None => {
                    let shared: std::sync::Arc<str> =
                        std::sync::Arc::from(plan.provider_type.as_ref());
                    provider_identity = Some(std::sync::Arc::clone(&shared));
                    shared
                }
            };
            let selected_requirement: std::sync::Arc<str> =
                std::sync::Arc::from(selected_requirement_text);
            for requirement in selected
                .selected_row_requirement_identities(report_fingerprint, selected_requirement_text)
            {
                let machine = selected
                    .specialized_requirement_row(requirement)
                    .map_or_else(
                        || plan.identity_text(*machine_identity),
                        |specialization| {
                            selected
                                .identities()
                                .text(specialization.machine_identity)
                                .unwrap_or_default()
                        },
                    );
                if machine.is_empty() {
                    return Err("selected checked realization has an empty machine identity".into());
                }
                let requirement_identity = if requirement == selected_requirement_text {
                    std::sync::Arc::clone(&selected_requirement)
                } else {
                    std::sync::Arc::from(requirement)
                };
                adapters.push(SelectedProviderAdapter {
                    provider_declaration: std::sync::Arc::clone(&owner),
                    provider_plan_digest: plan_digest,
                    selected_requirement_identity: std::sync::Arc::clone(&selected_requirement),
                    requirement_identity,
                    provider_identity: std::sync::Arc::clone(&provider_identity),
                    machine_identity: std::sync::Arc::from(machine),
                });
            }
        }
    }
    if adapters.len() > 1 {
        let compare_adapters = |left: &SelectedProviderAdapter, right: &SelectedProviderAdapter| {
            left.requirement_identity
                .cmp(&right.requirement_identity)
                .then_with(|| {
                    left.provider_plan_digest
                        .as_bytes()
                        .cmp(right.provider_plan_digest.as_bytes())
                })
        };
        if !adapters.is_sorted_by(|left, right| compare_adapters(left, right).is_le()) {
            adapters.sort_unstable_by(compare_adapters);
        }
        if let Some(duplicate) = adapters.windows(2).find(|rows| {
            rows[0].requirement_identity == rows[1].requirement_identity
                && rows[0].provider_plan_digest == rows[1].provider_plan_digest
        }) {
            return Err(format!(
                "one selected whole provider plan projects repeated checked adapters for exact requirement `{}`",
                duplicate[0].requirement_identity
            ));
        }
    }
    Ok(adapters)
}
