// Support module indexing boundaries, admitted mechanisms, selected provider
// rows, and component callable authority for one target's closure review.

use std::borrow::Cow;

use build_providers::plans::{ProviderBinding, ProviderPlan, ProviderPlanRow};
use build_providers::selections::SelectedProviderPlanFacts;
use semantic_vocabulary::BoundaryMachineId;
use terminal_authority_receipts::TerminalMechanismIdentity;

use super::reachability::AuthorityGraph;
use crate::{
    AdmittedTerminalMechanism, TerminalAuthorityPermissionPolicy, TerminalAuthorityPolicy,
};

struct AdmittedMechanismRow<'a> {
    mechanism: TerminalMechanismIdentity, // Admitted physical mechanism for this boundary.
    foreign: Option<&'a target_vocabulary::NormalizedForeignCallBinding>, // Set when settled via non-component normalized foreign call.
    native_binding: Option<(
        target_vocabulary::NativeBindingExecution,
        build_providers::plans::ServiceSchemaDigest,
    )>, // Set when settled via a direct Build-owned native binding.
}

// Avoid allocating an index vector when the plan's boundary slice is already
// strictly sorted by `BoundaryMachineId` (the common case).
enum BoundaryIndex<'a, T = terminal_psi::BoundaryMachineDeclaration> {
    Direct(&'a [T]),
    Sorted(Vec<(BoundaryMachineId, &'a T)>),
}

impl<'a, T> BoundaryIndex<'a, T> {
    fn build(
        boundaries: &'a [T],
        id_of: impl Fn(&T) -> BoundaryMachineId,
        identity_of: impl Fn(&T) -> terminal_psi::TerminalIdentityIndex,
    ) -> Result<Self, String> {
        let mut prev_id: Option<BoundaryMachineId> = None;
        let mut prev_identity: Option<terminal_psi::TerminalIdentityIndex> = None;
        let mut ids_strictly_ascending = true;
        let mut identities_strictly_ascending = true;
        for boundary in boundaries {
            let identity = identity_of(boundary);
            if identity == terminal_psi::TerminalIdentityIndex::ABSENT {
                return Err(
                    "abstract operation plan has duplicate or empty boundary identity".into(),
                );
            }
            if let Some(prev) = prev_identity
                && identity <= prev
            {
                identities_strictly_ascending = false;
            }
            prev_identity = Some(identity);
            let id = id_of(boundary);
            if let Some(prev) = prev_id
                && id <= prev
            {
                ids_strictly_ascending = false;
            }
            prev_id = Some(id);
        }
        if !identities_strictly_ascending {
            let mut boundary_identities: Vec<terminal_psi::TerminalIdentityIndex> =
                boundaries.iter().map(&identity_of).collect();
            boundary_identities.sort_unstable();
            if boundary_identities
                .windows(2)
                .any(|pair| pair[0] == pair[1])
            {
                return Err(
                    "abstract operation plan has duplicate or empty boundary identity".into(),
                );
            }
        }
        if ids_strictly_ascending {
            return Ok(Self::Direct(boundaries));
        }
        let mut indexed: Vec<(BoundaryMachineId, &'a T)> = boundaries
            .iter()
            .map(|boundary| (id_of(boundary), boundary))
            .collect();
        indexed.sort_unstable_by_key(|(id, _)| *id);
        if indexed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("abstract operation plan has duplicate or empty boundary identity".into());
        }
        Ok(Self::Sorted(indexed))
    }

    fn get(
        &self,
        boundary: BoundaryMachineId,
        id_of: impl Fn(&T) -> BoundaryMachineId,
    ) -> Option<&'a T> {
        match self {
            Self::Direct(slice) => slice
                .binary_search_by_key(&boundary, id_of)
                .ok()
                .map(|index| &slice[index]),
            Self::Sorted(rows) => rows
                .binary_search_by_key(&boundary, |(id, _)| *id)
                .ok()
                .map(|index| rows[index].1),
        }
    }
}

pub(super) struct ReviewContext<'a> {
    pub(super) input: &'a crate::AdmissionSource<'a>,
    pub(super) graph: AuthorityGraph<'a>,
    boundaries: BoundaryIndex<'a>,
    pub(super) selected: &'a SelectedProviderPlanFacts,
    pub(super) physical_policy: Cow<'a, TerminalAuthorityPolicy>,
    /// The explicitly supplied receiving permission policy, or `None` when the
    /// review makes no receiver-admission claim. `None` is not deny-all or
    /// allow-all: leaves then record classification and exercised authority
    /// with no adjudicated permission.
    pub(super) permission_policy: Option<&'a TerminalAuthorityPermissionPolicy>,
    mechanisms: Vec<(BoundaryMachineId, AdmittedMechanismRow<'a>)>, // Sorted by `BoundaryMachineId` with unique keys for binary search.
    pub(super) installed_candidates: &'a [terminal_psi::ProviderCandidateConformance],
    candidates_by_requirement: Option<Vec<(&'a str, usize)>>, // Built only when `installed_candidates.len() > 8` to skip sorting tiny rosters.
    pub(super) target_profile: target::TargetProfile,
    pub(super) engine: crate::ExecutionEngine,
    components_by_boundary: Vec<(
        BoundaryMachineId,
        &'a crate::AdmittedNativeCallableAuthority,
    )>, // Sorted by receiving `BoundaryMachineId`; duplicates reject on lookup.
    primitive_lifecycles: Vec<(
        BoundaryMachineId,
        terminal_psi::TerminalAccessLifecycleOperation,
    )>, // Sorted by `BoundaryMachineId` for `partition_point` lookup.
    pub(super) installed_interrupts: &'a crate::AdmittedInstalledInterruptCohort,
}

impl<'a> ReviewContext<'a> {
    pub(super) fn new(
        target_profile: target::TargetProfile,
        engine: crate::ExecutionEngine,
        input: &'a crate::AdmissionSource<'a>,
        graph: AuthorityGraph<'a>,
        selected: &'a SelectedProviderPlanFacts,
        physical_policy: &'a TerminalAuthorityPolicy,
        permission_policy: Option<&'a TerminalAuthorityPermissionPolicy>,
        mechanisms: &[AdmittedTerminalMechanism],
        settlements: &'a [crate::AdmittedBoundarySettlement<'_>],
        installed_candidates: &'a [terminal_psi::ProviderCandidateConformance],
        components: &'a [crate::NativeProviderSettlement<'a>],
        installed_interrupts: &'a crate::AdmittedInstalledInterruptCohort,
    ) -> Result<Self, String> {
        let plan = input.plan();
        let boundaries = BoundaryIndex::build(
            &plan.boundary_machines,
            |boundary| boundary.id,
            |boundary| boundary.identity,
        )?;
        let mut mechanism_map = Vec::with_capacity(mechanisms.len());
        for admitted in mechanisms {
            mechanism_map.push((
                admitted.boundary,
                AdmittedMechanismRow {
                    mechanism: admitted.mechanism,
                    foreign: None,
                    native_binding: None,
                },
            ));
        }
        if mechanism_map.len() > 1 {
            if !mechanism_map.is_sorted_by_key(|(boundary, _)| *boundary) {
                mechanism_map.sort_unstable_by_key(|(boundary, _)| *boundary);
            }
            if let Some(pair) = mechanism_map.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(format!(
                    "native settlement repeats terminal mechanism for boundary {:?}",
                    pair[0].0
                ));
            }
        }
        let mut components_by_boundary = Vec::new();
        for settlement in components {
            if let crate::NativeBoundaryRealization::Component {
                call, authority, ..
            } = settlement.realization
            {
                components_by_boundary.push((call.selection().receiving_boundary(), authority));
            }
        }
        if components_by_boundary.len() > 1
            && !components_by_boundary.is_sorted_by_key(|(boundary, _)| *boundary)
        {
            components_by_boundary.sort_unstable_by_key(|(boundary, _)| *boundary);
        }
        // The settlement belongs to the already indexed admitted mechanism.
        // Carry that association on its row instead of allocating a second
        // boundary-ID inventory or scanning settlements at each use.
        for settlement in settlements {
            if let crate::AdmittedBoundaryExecution::NativeBinding { execution, schema } =
                settlement.execution
            {
                let index = mechanism_map
                    .binary_search_by_key(&settlement.boundary, |(boundary, _)| *boundary)
                    .map_err(|_| "native binding has no independently admitted mechanism")?;
                let row = &mut mechanism_map[index].1;
                if row.native_binding.replace((execution, schema)).is_some() {
                    return Err("native binding has competing admitted executions".into());
                }
            }
            if let target_vocabulary::BoundarySettlementRealization::NormalizedForeignCall(
                binding,
            ) = &settlement.realization
            {
                // A checked independent component call has no terminal
                // mechanism row: its authority is the separately emitted
                // component execution (`component_authority`). It still
                // needs exactly that execution for this receiving boundary.
                if matches!(
                    binding.mechanism,
                    target_vocabulary::NormalizedForeignCallMechanism::Component { .. }
                ) {
                    if components_by_boundary
                        .binary_search_by_key(&settlement.boundary, |(boundary, _)| *boundary)
                        .is_err()
                    {
                        return Err(format!(
                            "component settlement {:?} has no admitted component execution",
                            settlement.boundary
                        ));
                    }
                    continue;
                }
                let index = mechanism_map
                    .binary_search_by_key(&settlement.boundary, |(boundary, _)| *boundary)
                    .map_err(|_| {
                        format!(
                            "foreign settlement {:?} has no admitted mechanism",
                            settlement.boundary
                        )
                    })?;
                let row = &mut mechanism_map[index].1;
                if row.foreign.replace(binding).is_some() {
                    return Err(format!(
                        "native settlement repeats an admitted foreign execution for boundary {:?}",
                        settlement.boundary
                    ));
                }
            }
        }
        let candidates_by_requirement = if installed_candidates.len() > 8 {
            let mut rows = Vec::with_capacity(installed_candidates.len());
            for (index, candidate) in installed_candidates.iter().enumerate() {
                if let Some(req) = plan.identities.text(candidate.requirement_identity) {
                    rows.push((req, index));
                }
            }
            if rows.len() > 1 && !rows.is_sorted_by_key(|(req, _)| *req) {
                rows.sort_unstable_by_key(|(req, _)| *req);
            }
            Some(rows)
        } else {
            None
        };
        let mut primitive_lifecycles: Vec<(
            BoundaryMachineId,
            terminal_psi::TerminalAccessLifecycleOperation,
        )> = input
            .module()
            .access
            .access_lifecycle_plans
            .iter()
            .filter_map(|plan| {
                matches!(
                    plan.execution,
                    terminal_psi::TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
                )
                .then_some((plan.boundary, plan.operation))
            })
            .collect();
        if primitive_lifecycles.len() > 1
            && !primitive_lifecycles.is_sorted_by_key(|(boundary, _)| *boundary)
        {
            primitive_lifecycles.sort_by_key(|(boundary, _)| *boundary);
        }
        Ok(Self {
            input,
            graph,
            boundaries,
            selected,
            physical_policy: Cow::Borrowed(physical_policy),
            permission_policy,
            mechanisms: mechanism_map,
            installed_candidates,
            candidates_by_requirement,
            target_profile,
            engine,
            components_by_boundary,
            primitive_lifecycles,
            installed_interrupts,
        })
    }

    /// Borrow only immutable indexes. Graph caches stay on the traversal thread.
    pub(super) fn boundary_lookup(
        &self,
    ) -> impl Fn(
        BoundaryMachineId,
    ) -> Option<(
        &'a terminal_psi::BoundaryMachineDeclaration,
        Option<terminal_psi::TerminalAccessLifecycleOperation>,
    )> + Sync
    + '_ {
        let declarations = &self.boundaries;
        let lifecycles = &self.primitive_lifecycles;
        move |boundary| {
            let declaration = declarations.get(boundary, |decl| decl.id)?;
            let start = lifecycles.partition_point(|(id, _)| *id < boundary);
            let lifecycle = lifecycles
                .get(start)
                .filter(|(id, _)| *id == boundary)
                .map(|(_, operation)| *operation);
            Some((declaration, lifecycle))
        }
    }

    pub(super) fn mechanism(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<&TerminalMechanismIdentity> {
        self.mechanisms
            .binary_search_by_key(&boundary, |(id, _)| *id)
            .ok()
            .map(|index| &self.mechanisms[index].1.mechanism)
    }

    pub(super) fn native_binding(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<(
        target_vocabulary::NativeBindingExecution,
        build_providers::plans::ServiceSchemaDigest,
    )> {
        self.mechanisms
            .binary_search_by_key(&boundary, |(id, _)| *id)
            .ok()
            .and_then(|index| self.mechanisms[index].1.native_binding)
    }

    pub(super) fn component_authority(
        &self,
        boundary: BoundaryMachineId,
    ) -> Result<Option<&'a crate::AdmittedNativeCallableAuthority>, String> {
        let start = self
            .components_by_boundary
            .partition_point(|(id, _)| *id < boundary);
        let Some(&(matched_boundary, authority)) = self.components_by_boundary.get(start) else {
            return Ok(None);
        };
        if matched_boundary != boundary {
            return Ok(None);
        }
        if self
            .components_by_boundary
            .get(start + 1)
            .is_some_and(|(next_boundary, _)| *next_boundary == boundary)
        {
            return Err("component authority has competing separately emitted executions for one receiving boundary".into());
        }
        Ok(Some(authority))
    }

    /// The checked body already admitted for this exact selected requirement.
    /// Closure expansion and argument/lifetime replay share this custody join;
    /// neither may choose a body from an implementation's display name alone.
    pub(super) fn checked_adapter(
        &self,
        requirement: &str,
    ) -> Result<Option<&'a terminal_psi::ProviderCandidateConformance>, String> {
        let (plan, row, specialization) = self.selected_requirement(requirement)?;
        let ProviderBinding::CheckedAdapter {
            machine_identity,
            machine_package_identity,
        } = &row.binding
        else {
            return Ok(None);
        };
        if plan.provider_type.is_empty()
            || !machine_identity.is_valid()
            || *machine_package_identity != plan.origin_package_identity
        {
            return Err(format!(
                "selected checked adapter for `{requirement}` has incomplete or substituted provider custody"
            ));
        }
        let realization_identity = specialization
            .and_then(|row| self.selected.identities().text(row.machine_identity))
            .unwrap_or(plan.identity_text(*machine_identity));
        let identities = &self.input.plan().identities;
        let matches_candidate = |candidate: &terminal_psi::ProviderCandidateConformance| {
            identities.text(candidate.provider_identity) == Some(plan.provider_type.as_ref())
                && identities.text(candidate.candidate_identity) == Some(realization_identity)
        };
        let mut found: Option<&'a terminal_psi::ProviderCandidateConformance> = None;
        if let Some(index) = &self.candidates_by_requirement {
            let start = index.partition_point(|(req, _)| *req < requirement);
            for &(req, candidate_position) in &index[start..] {
                if req != requirement {
                    break;
                }
                let candidate = &self.installed_candidates[candidate_position];
                if !matches_candidate(candidate) {
                    continue;
                }
                if found.replace(candidate).is_some() {
                    return Err(format!(
                        "reachable requirement `{requirement}` repeats its exact admitted adapter"
                    ));
                }
            }
        } else {
            for candidate in self.installed_candidates {
                if identities.text(candidate.requirement_identity) != Some(requirement)
                    || !matches_candidate(candidate)
                {
                    continue;
                }
                if found.replace(candidate).is_some() {
                    return Err(format!(
                        "reachable requirement `{requirement}` repeats its exact admitted adapter"
                    ));
                }
            }
        }
        let candidate = found.ok_or_else(|| format!(
            "reachable requirement `{requirement}` has no admitted installation for selected provider `{}` adapter `{realization_identity}`",
            plan.provider_type,
        ))?;
        Ok(Some(candidate))
    }

    /// The selected plan row serving one reachable requirement, plus the
    /// specialization roster row when the requirement is a closed instance of
    /// a generic template. Terminal declarations name the closed identity;
    /// the selected row retains the template identity its plan derived before
    /// specialization settled.
    pub(super) fn selected_requirement(
        &self,
        requirement: &str,
    ) -> Result<
        (
            &'a ProviderPlan,
            &'a ProviderPlanRow,
            Option<&'a build_providers::selections::SelectedRequirementSpecialization>,
        ),
        String,
    > {
        let specialization = self.selected.specialized_requirement_row(requirement);
        let (plan, row) = self
            .selected
            .selected_requirement_row(requirement)
            .ok_or_else(|| self.missing_requirement(requirement))?;
        if plan.target.as_ref() != self.target_profile.target_name() {
            return Err(format!(
                "reachable requirement `{requirement}` selected target `{}` instead of exact profile `{}`",
                plan.target,
                self.target_profile.target_name(),
            ));
        }
        Ok((plan, row, specialization))
    }

    // Cap refusal output at 12 rows / 16 KiB so large provider catalogs stay
    // readable; matching arity is diagnostic context only and never substitutes
    // for the missing exact requirement.
    fn missing_requirement(&self, requirement: &str) -> String {
        let target = self.target_profile.target_name();
        let plan = self.input.plan();
        let arity = plan
            .boundary_machines
            .iter()
            .find(|boundary| plan.identities.text(boundary.identity) == Some(requirement))
            .map(|boundary| boundary.parameter_order.len());
        let mut message = format!(
            "reachable requirement `{requirement}` resolves to 0 selected provider rows on target `{target}`"
        );
        let mut shown = 0;
        let mut offered = 0;
        for plan in self
            .selected
            .plans()
            .iter()
            .filter(|plan| plan.target.as_ref() == target)
        {
            for row in &plan.rows {
                let identity = plan.identities.text(row.requirement_identity);
                if !plan.schema.declaration.methods.iter().any(|method| {
                    Some(method.parameter_count) == arity
                        && plan.schema.identity_text(method.requirement_identity)
                            == plan.identities.text(row.declared_requirement_identity)
                }) {
                    continue;
                }
                offered += 1;
                let detail = format!(
                    "\n  selected schema `{}` offers `{identity}`",
                    plan.schema
                        .identity_text(plan.schema.declaration.trait_name)
                );
                if shown < 12 && message.len() + detail.len() <= 16384 {
                    message.push_str(&detail);
                    shown += 1;
                }
            }
        }
        message.push_str(&format!(
            "\n  showing {shown} of {offered} selected rows with parameter count {arity:?}"
        ));
        message
    }

    pub(super) fn exact_mechanism(
        &self,
        boundary: BoundaryMachineId,
        binding: &ProviderBinding,
    ) -> Result<TerminalMechanismIdentity, String> {
        let mechanism = self.mechanism(boundary).copied().ok_or_else(|| {
            format!("reachable terminal boundary {boundary:?} has no admitted physical mechanism")
        })?;
        let role_matches = match (binding, mechanism) {
            (
                ProviderBinding::CompilerIntrinsic { .. },
                TerminalMechanismIdentity::CompilerIntrinsic(_),
            )
            | (ProviderBinding::Import { .. }, TerminalMechanismIdentity::NormalizedForeign(_)) => {
                true
            }
            (ProviderBinding::Syscall { number }, TerminalMechanismIdentity::Syscall(syscall)) => {
                u32::try_from(*number).ok() == Some(syscall.number())
                    && syscall.target() == self.target_profile
            }
            _ => false,
        };
        if !role_matches {
            return Err(format!(
                "reachable terminal boundary {boundary:?} substituted its selected binding role"
            ));
        }
        Ok(mechanism)
    }
}

#[cfg(test)]
mod tests {
    use super::BoundaryIndex;
    use semantic_vocabulary::BoundaryMachineId;
    use terminal_psi::TerminalIdentityIndex;

    #[derive(Debug, PartialEq, Eq)]
    struct TestBoundary {
        id: BoundaryMachineId,
        identity: TerminalIdentityIndex,
    }

    fn bid(value: u64) -> BoundaryMachineId {
        BoundaryMachineId::new(value).expect("non-zero boundary id")
    }

    #[test]
    fn boundary_index_uses_direct_and_sorted_modes_and_refuses_duplicates() {
        let sorted_rows = [
            TestBoundary {
                id: bid(10),
                identity: TerminalIdentityIndex(1),
            },
            TestBoundary {
                id: bid(20),
                identity: TerminalIdentityIndex(2),
            },
            TestBoundary {
                id: bid(30),
                identity: TerminalIdentityIndex(3),
            },
        ];
        let direct = BoundaryIndex::build(
            &sorted_rows,
            |boundary_row| boundary_row.id,
            |boundary_row| boundary_row.identity,
        )
        .expect("strictly sorted boundaries succeed");
        assert!(matches!(direct, BoundaryIndex::Direct(_)));
        assert_eq!(
            direct.get(bid(20), |boundary_row| boundary_row.id),
            Some(&sorted_rows[1])
        );
        assert_eq!(direct.get(bid(25), |boundary_row| boundary_row.id), None);

        let unsorted_rows = [
            TestBoundary {
                id: bid(30),
                identity: TerminalIdentityIndex(30),
            },
            TestBoundary {
                id: bid(10),
                identity: TerminalIdentityIndex(10),
            },
            TestBoundary {
                id: bid(20),
                identity: TerminalIdentityIndex(20),
            },
        ];
        let sorted = BoundaryIndex::build(
            &unsorted_rows,
            |boundary_row| boundary_row.id,
            |boundary_row| boundary_row.identity,
        )
        .expect("unsorted unique boundaries succeed");
        assert!(matches!(sorted, BoundaryIndex::Sorted(_)));
        assert_eq!(
            sorted.get(bid(10), |boundary_row| boundary_row.id),
            Some(&unsorted_rows[1])
        );
        assert_eq!(sorted.get(bid(99), |boundary_row| boundary_row.id), None);

        let absent_identity = [TestBoundary {
            id: bid(10),
            identity: TerminalIdentityIndex::ABSENT,
        }];
        assert!(
            BoundaryIndex::build(
                &absent_identity,
                |boundary_row| boundary_row.id,
                |boundary_row| boundary_row.identity
            )
            .is_err()
        );

        let duplicate_identity = [
            TestBoundary {
                id: bid(10),
                identity: TerminalIdentityIndex(5),
            },
            TestBoundary {
                id: bid(20),
                identity: TerminalIdentityIndex(5),
            },
        ];
        assert!(
            BoundaryIndex::build(
                &duplicate_identity,
                |boundary_row| boundary_row.id,
                |boundary_row| boundary_row.identity
            )
            .is_err()
        );

        let duplicate_id = [
            TestBoundary {
                id: bid(10),
                identity: TerminalIdentityIndex(5),
            },
            TestBoundary {
                id: bid(10),
                identity: TerminalIdentityIndex(6),
            },
        ];
        assert!(
            BoundaryIndex::build(
                &duplicate_id,
                |boundary_row| boundary_row.id,
                |boundary_row| boundary_row.identity
            )
            .is_err()
        );
    }
}
