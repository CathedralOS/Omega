//! Canonical plan coordinates shared by admission, image publication and audit.
use build_providers::selections::{
    SelectedExternalRequirementApplication, SelectedProviderPlanFacts,
};
use terminal_psi::TerminalIdentityTable;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NativeSelectedProviderPlanDigest([u8; 32]);
impl NativeSelectedProviderPlanDigest {
    pub const fn from_digest(digest: [u8; 32]) -> Self {
        Self(digest)
    }
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeSelectedProviderPlan {
    report_identity: u64,
    plan_digest: NativeSelectedProviderPlanDigest,
    requirement_identities: Vec<std::sync::Arc<str>>,
    external_requirement_applications: Vec<SelectedExternalRequirementApplication>,
    identities: TerminalIdentityTable,
    closed_requirement_rows: Vec<(std::sync::Arc<str>, std::sync::Arc<str>)>,
}

impl NativeSelectedProviderPlan {
    pub fn project_selection(selection: &SelectedProviderPlanFacts) -> Vec<Self> {
        let mut plans = selection
            .plans()
            .iter()
            .map(|plan| {
                let report_identity = plan.report_fingerprint();
                let mut requirement_identities: Vec<std::sync::Arc<str>> = plan
                    .rows
                    .iter()
                    .flat_map(|row| {
                        selection.selected_row_requirement_identities(
                            report_identity,
                            plan.identities.text(row.requirement_identity),
                        )
                    })
                    .map(std::sync::Arc::from)
                    .collect();
                if requirement_identities.len() > 1 {
                    if !requirement_identities.is_sorted() {
                        requirement_identities.sort_unstable();
                    }
                    requirement_identities.dedup();
                }
                let mut closed_requirement_rows: Vec<(std::sync::Arc<str>, std::sync::Arc<str>)> =
                    if selection.specialized_requirement_rows().is_empty() {
                        Vec::new()
                    } else {
                        selection
                            .specialized_requirement_rows()
                            .iter()
                            .filter(|row| row.provider_plan_report_identity == report_identity)
                            .map(|row| {
                                let text = |identity| {
                                    std::sync::Arc::from(
                                        selection.identities().text(identity).unwrap_or_default(),
                                    )
                                };
                                (
                                    text(row.requirement_identity),
                                    text(row.selected_requirement_identity),
                                )
                            })
                            .collect()
                    };
                if closed_requirement_rows.len() > 1
                    && !closed_requirement_rows
                        .windows(2)
                        .all(|pair| pair[0].0 <= pair[1].0)
                {
                    closed_requirement_rows.sort_by(|left, right| left.0.cmp(&right.0));
                }
                let external_requirement_applications =
                    if selection.external_requirement_applications().is_empty() {
                        Vec::new()
                    } else {
                        selection
                            .external_requirement_applications()
                            .iter()
                            .filter(|row| row.provider_plan_report_identity == report_identity)
                            .cloned()
                            .collect()
                    };
                Self {
                    report_identity,
                    plan_digest: NativeSelectedProviderPlanDigest::from_digest(
                        *plan.identity_digest().as_bytes(),
                    ),
                    requirement_identities,
                    external_requirement_applications,
                    identities: selection.identities().clone(),
                    closed_requirement_rows,
                }
            })
            .collect::<Vec<_>>();
        if plans.len() > 1 && !plans.is_sorted_by_key(Self::report_identity) {
            plans.sort_unstable_by_key(Self::report_identity);
        }
        plans
    }

    pub fn new(
        report_identity: u64,
        plan_digest: NativeSelectedProviderPlanDigest,
        requirement_identities: impl IntoIterator<Item = impl Into<std::sync::Arc<str>>>,
    ) -> Self {
        let mut requirement_identities: Vec<std::sync::Arc<str>> =
            requirement_identities.into_iter().map(Into::into).collect();
        if requirement_identities.len() > 1 {
            if !requirement_identities.is_sorted() {
                requirement_identities.sort_unstable();
            }
            requirement_identities.dedup();
        }
        Self {
            report_identity,
            plan_digest,
            requirement_identities,
            external_requirement_applications: Vec::new(),
            identities: TerminalIdentityTable::from(vec![String::new()]),
            closed_requirement_rows: Vec::new(),
        }
    }

    pub fn with_external_requirements(
        mut self,
        identities: TerminalIdentityTable,
        applications: Vec<SelectedExternalRequirementApplication>,
    ) -> Result<Self, &'static str> {
        self.identities = identities;
        self.external_requirement_applications = applications;
        self.validate_external_requirement_applications()?;
        Ok(self)
    }

    pub const fn report_identity(&self) -> u64 {
        self.report_identity
    }

    pub const fn plan_digest(&self) -> NativeSelectedProviderPlanDigest {
        self.plan_digest
    }

    pub fn requirement_identities(&self) -> &[std::sync::Arc<str>] {
        &self.requirement_identities
    }

    pub fn external_requirement_applications(&self) -> &[SelectedExternalRequirementApplication] {
        &self.external_requirement_applications
    }

    pub fn validate_external_requirement_applications(&self) -> Result<(), &'static str> {
        let closed_sorted = self.closed_requirement_rows.len() <= 1
            || self
                .closed_requirement_rows
                .windows(2)
                .all(|pair| pair[0].0 <= pair[1].0);
        let mut previous = None;
        for row in &self.external_requirement_applications {
            let requirement = self
                .identities
                .text(row.requirement_identity)
                .filter(|identity| !identity.is_empty())
                .ok_or("native external coordinate lost its closed requirement")?;
            let selected = self
                .identities
                .text(row.selected_requirement_identity)
                .filter(|identity| !identity.is_empty())
                .ok_or("native external coordinate lost its selected requirement")?;
            let conflicts_with_closed = if closed_sorted {
                let start = self
                    .closed_requirement_rows
                    .partition_point(|(closed, _)| closed.as_ref() < requirement);
                self.closed_requirement_rows[start..]
                    .iter()
                    .take_while(|(closed, _)| closed.as_ref() == requirement)
                    .any(|(_, closed_selected)| closed_selected.as_ref() != selected)
            } else {
                self.closed_requirement_rows
                    .iter()
                    .any(|(closed, closed_selected)| {
                        closed.as_ref() == requirement && closed_selected.as_ref() != selected
                    })
            };
            if previous.is_some_and(|previous| previous >= requirement)
                || requirement == selected
                || row.provider_plan_report_identity != self.report_identity
                || row.provider_plan_digest.as_bytes() != self.plan_digest.as_bytes()
                || self
                    .requirement_identities
                    .binary_search_by(|identity| identity.as_ref().cmp(requirement))
                    .is_err()
                || conflicts_with_closed
            {
                return Err(
                    "native external coordinate changed its exact selected plan or requirement roster",
                );
            }
            previous = Some(requirement);
        }
        Ok(())
    }

    pub fn identities(&self) -> &TerminalIdentityTable {
        &self.identities
    }

    pub fn selected_requirement_identity<'a>(&'a self, requirement: &'a str) -> &'a str {
        if let Some(row) = self
            .external_requirement_applications
            .iter()
            .find(|row| self.identities.text(row.requirement_identity) == Some(requirement))
        {
            return self
                .identities
                .text(row.selected_requirement_identity)
                .unwrap_or(requirement);
        }
        if self.closed_requirement_rows.len() <= 4 {
            return self
                .closed_requirement_rows
                .iter()
                .find(|(closed, _)| closed.as_ref() == requirement)
                .map_or(requirement, |(_, selected)| selected.as_ref());
        }
        let start = self
            .closed_requirement_rows
            .partition_point(|(closed, _)| closed.as_ref() < requirement);
        self.closed_requirement_rows
            .get(start)
            .filter(|(closed, _)| closed.as_ref() == requirement)
            .map_or(requirement, |(_, selected)| selected.as_ref())
    }
}
