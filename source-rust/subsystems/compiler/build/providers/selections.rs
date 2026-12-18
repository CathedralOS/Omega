//! Keep the exact selected provider plans and their checked installation
//! and specialization rows. Retained candidates must reproduce
//! these identities when they re-enter Build or native admission.

// We maintain `SelectedProviderPlanFacts` as a normalized, conflict-checked
// closure of selected `ProviderPlan`s plus three attached evidence tables:
//   - `installation_reach_resolutions`: concrete service reach resolved against
//     each requirement's portable upper bound (`resolve_root_service_reach`).
//   - `specialized_requirement_rows`: checked specializations mapping closed
//     requirements to selected provider rows.
//   - `external_requirement_applications`: closed external requirements mapped
//     to unique selected `ProviderBinding::Import` rows.
//
// `from_selected_plans` canonicalizes plans by `selection_order`, rejects
// duplicate slots, identity collisions, incomplete coverage, and competing
// inherited receivers (comparing calling promises so distinct policies
// publishing the same promise still conflict). Parallel arrays
// (`plan_report_fingerprints`, `plan_digests`, `plan_schema_digests`) stay
// index-aligned with `plans` so `plan_index_of` can recover precomputed digests
// via pointer offset without rehashing when given a borrowed slice element.
// `SelectedProviderPlanCandidate::validate` replays the full construction and
// requires exact normalized equality before re-admitting a persisted closure.

use crate::plans::{ProviderBinding, ProviderPlan, ProviderPlanDigest, ServiceSchemaDigest};
use terminal_psi::{TerminalIdentityIndex, TerminalIdentityTable};
use wire::digest_encoder::DomainDigestEncoder;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SelectedProviderClosureDigest([u8; 32]);

impl SelectedProviderClosureDigest {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedExternalRequirementApplication {
    pub provider_plan_report_identity: u64,
    pub provider_plan_digest: ProviderPlanDigest,
    pub selected_requirement_identity: TerminalIdentityIndex,
    pub requirement_identity: TerminalIdentityIndex,
}

#[derive(Clone, PartialEq, Eq)]
pub struct SelectedProviderPlanCandidate {
    pub plans: Vec<ProviderPlan>,
    pub report_fingerprint: u64,
    pub installation_reach_resolutions: Vec<InstallationReachResolution>,
    pub specialized_requirement_rows: Vec<SelectedRequirementSpecialization>,
    pub external_requirement_applications: Vec<SelectedExternalRequirementApplication>,
    pub toolchain_settled_identities: Vec<u64>,
    pub identities: terminal_psi::TerminalIdentityTable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProviderPlanFacts {
    plans: Vec<ProviderPlan>, // Sorted by `ProviderPlan::selection_order`; no duplicate slots or competing inherited receivers.
    plan_report_fingerprints: Vec<u64>, // Index-aligned with `plans`; every entry is nonzero and unique.
    plan_digests: Vec<ProviderPlanDigest>, // Index-aligned with `plans`; cached `plan.identity_digest()`.
    plan_schema_digests: Vec<ServiceSchemaDigest>, // Index-aligned with `plans`; cached `plan.schema_identity_digest()`.
    report_fingerprint: u64, // Streaming FNV-1a over plans + all attached evidence tables.
    closure_digest: SelectedProviderClosureDigest, // Domain-separated BLAKE3 (`v6`) binding plans, custody fields, and all evidence tables.
    installation_reach_resolutions: Vec<InstallationReachResolution>, // Sorted by `(requirement_text, plan_report_identity)`.
    specialized_requirement_rows: Vec<SelectedRequirementSpecialization>, // Sorted by `(requirement_text, plan_report_identity, machine_text)`; unique `requirement_identity`.
    external_requirement_applications: Vec<SelectedExternalRequirementApplication>, // Sorted by `requirement_text`; disjoint from specializations and plan rows.
    toolchain_settled_identities: Vec<u64>, // Strictly sorted subset of `plan_report_fingerprints` added via `with_toolchain_settled_plan`.
    identities: terminal_psi::TerminalIdentityTable, // Owns all `TerminalIdentityIndex` handles in the three evidence tables above.
}

impl Default for SelectedProviderPlanFacts {
    fn default() -> Self {
        static EMPTY_DIGESTS: std::sync::OnceLock<(u64, SelectedProviderClosureDigest)> =
            std::sync::OnceLock::new();
        let identities = terminal_psi::TerminalIdentityTable::default();
        let &(report_fingerprint, closure_digest) = EMPTY_DIGESTS.get_or_init(|| {
            (
                selected_plan_fingerprints_report_fingerprint(&[]),
                selected_closure_identity_digest(&[], &[], &[], &[], &[], &identities),
            )
        });
        Self {
            plans: Vec::new(),
            plan_report_fingerprints: Vec::new(),
            plan_digests: Vec::new(),
            plan_schema_digests: Vec::new(),
            report_fingerprint,
            closure_digest,
            installation_reach_resolutions: Vec::new(),
            specialized_requirement_rows: Vec::new(),
            external_requirement_applications: Vec::new(),
            toolchain_settled_identities: Vec::new(),
            identities,
        }
    }
}

fn sorted_is_subset_of<T: Ord>(needle: &[T], haystack: &[T]) -> bool {
    if needle.len() > haystack.len() {
        return false;
    }
    let mut haystack_index = 0usize;
    for item in needle {
        while haystack_index < haystack.len() && haystack[haystack_index] < *item {
            haystack_index += 1;
        }
        if haystack_index >= haystack.len() || haystack[haystack_index] != *item {
            return false;
        }
        haystack_index += 1;
    }
    true
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    slice[1..last_index]
        .binary_search_by(compare)
        .ok()
        .map(|offset| offset + 1)
}

fn contains_sorted<T: Ord>(slice: &[T], target: &T) -> bool {
    lookup_sorted_by(slice, |entry| entry.cmp(target)).is_some()
}

fn lookup_sorted_insert<T: Ord>(slice: &[T], target: &T) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match last.cmp(target) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match slice[0].cmp(target) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        return Err(1);
    }
    match slice[1..last_index].binary_search(target) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn lookup_sorted_plan_index(
    sorted_plans: &[(u64, usize)],
    report_fingerprint: u64,
) -> Option<usize> {
    lookup_sorted_by(sorted_plans, |&(fingerprint, _)| {
        fingerprint.cmp(&report_fingerprint)
    })
    .map(|slot| sorted_plans[slot].1)
}

fn earliest_duplicate_key_index<K: Ord>(
    keys: impl ExactSizeIterator<Item = K> + Clone,
) -> Option<usize> {
    let len = keys.len();
    if len <= 1 {
        return None;
    }
    let mut scan = keys.clone();
    let mut previous = scan.next()?;
    if len == 2 {
        return match scan.next() {
            Some(second) if second == previous => Some(1),
            _ => None,
        };
    }
    let mut strictly_ascending = true;
    for (index, current) in scan.enumerate() {
        let key_index = index + 1;
        match previous.cmp(&current) {
            std::cmp::Ordering::Less => {
                previous = current;
            }
            // All elements in `0..key_index` are strictly ascending and therefore pairwise distinct,
            // so this adjacent equality is guaranteed to be the earliest duplicate index.
            std::cmp::Ordering::Equal => return Some(key_index),
            std::cmp::Ordering::Greater => {
                strictly_ascending = false;
                break;
            }
        }
    }
    if strictly_ascending {
        return None;
    }
    let mut indexed: Vec<(K, usize)> = keys.enumerate().map(|(index, key)| (key, index)).collect();
    indexed.sort_unstable();
    let mut earliest: Option<usize> = None;
    for pair in indexed.windows(2) {
        if pair[0].0 == pair[1].0 {
            let duplicate_index = pair[1].1;
            earliest = Some(earliest.map_or(duplicate_index, |best| best.min(duplicate_index)));
        }
    }
    earliest
}

impl SelectedProviderPlanFacts {
    pub fn recovery_candidate(&self) -> SelectedProviderPlanCandidate {
        let Self {
            plans,
            plan_report_fingerprints: _,
            plan_digests: _,
            plan_schema_digests: _,
            report_fingerprint,
            closure_digest: _,
            installation_reach_resolutions,
            specialized_requirement_rows,
            external_requirement_applications,
            toolchain_settled_identities,
            identities,
        } = self;
        SelectedProviderPlanCandidate {
            plans: plans.clone(),
            report_fingerprint: *report_fingerprint,
            installation_reach_resolutions: installation_reach_resolutions.clone(),
            specialized_requirement_rows: specialized_requirement_rows.clone(),
            external_requirement_applications: external_requirement_applications.clone(),
            toolchain_settled_identities: toolchain_settled_identities.clone(),
            identities: identities.clone(),
        }
    }

    pub fn from_selected_plans(plans: Vec<ProviderPlan>) -> Result<Self, String> {
        if plans.is_empty() {
            return Ok(Self::default());
        }
        let mut entries: Vec<(ProviderPlan, u64, ProviderPlanDigest, ServiceSchemaDigest)> = plans
            .into_iter()
            .map(|plan| {
                let fingerprint = plan.report_fingerprint();
                let plan_digest = plan.identity_digest();
                let schema_digest = plan.schema_identity_digest();
                (plan, fingerprint, plan_digest, schema_digest)
            })
            .collect();
        if entries.len() > 1
            && !entries.is_sorted_by(|(left, left_fp, _, _), (right, right_fp, _, _)| {
                left.selection_order_with_fingerprints(*left_fp, right, *right_fp)
                    != std::cmp::Ordering::Greater
            })
        {
            entries.sort_by(|(left, left_fp, _, _), (right, right_fp, _, _)| {
                left.selection_order_with_fingerprints(*left_fp, right, *right_fp)
            });
        }
        let mut plans = Vec::with_capacity(entries.len());
        let mut plan_report_fingerprints = Vec::with_capacity(entries.len());
        let mut plan_digests = Vec::with_capacity(entries.len());
        let mut plan_schema_digests = Vec::with_capacity(entries.len());
        for (plan, fingerprint, plan_digest, schema_digest) in entries {
            plans.push(plan);
            plan_report_fingerprints.push(fingerprint);
            plan_digests.push(plan_digest);
            plan_schema_digests.push(schema_digest);
        }

        let first_identity_collision =
            earliest_duplicate_key_index(plan_report_fingerprints.iter().copied());
        let first_slot_collision = earliest_duplicate_key_index(
            plans
                .iter()
                .map(|plan| plan.schema.selection_slot_identity()),
        );
        let mut previous: Option<(&ProviderPlan, u64)> = None;
        for (index, (plan, &identity)) in plans.iter().zip(&plan_report_fingerprints).enumerate() {
            if previous.is_some_and(|(prev_plan, prev_identity)| {
                prev_identity == identity && prev_plan == plan
            }) {
                return Err(format!(
                    "selected provider plan `{}` appears more than once",
                    plan.name
                ));
            }
            previous = Some((plan, identity));
            let errors = plan.validate_against_schema();
            if !errors.is_empty() {
                return Err(format!(
                    "selected provider plan `{}` is not fully covering: {}",
                    plan.name,
                    errors.join("; ")
                ));
            }
            if identity == 0 {
                return Err(format!(
                    "selected provider plan `{}` produced the reserved zero identity",
                    plan.name
                ));
            }
            if first_identity_collision == Some(index) {
                return Err(format!(
                    "selected provider plan `{}` collides with another selected plan at identity {identity:#018x}",
                    plan.name
                ));
            }
            if first_slot_collision == Some(index) {
                return Err(format!(
                    "boundary slot `{}` has more than one selected provider plan",
                    plan.schema
                        .identity_text(plan.schema.declaration.trait_name)
                ));
            }
        }
        for (index, left) in plans.iter().enumerate() {
            for right in &plans[index + 1..] {
                if left.target == right.target
                    && !left.same_selected_provider(right)
                    && left.schema.shares_receiver_application(&right.schema)
                {
                    return Err(format!(
                        "selected provider plans `{}` and `{}` compete for a shared inherited receiver on target `{}`",
                        left.name, right.name, left.target
                    ));
                }
            }
        }

        let report_fingerprint =
            selected_plan_fingerprints_report_fingerprint(&plan_report_fingerprints);
        let mut requirement_identities = terminal_psi::TerminalIdentityTableBuilder::default();
        for plan in &plans {
            for row in &plan.rows {
                requirement_identities.intern(plan.identities.text(row.requirement_identity));
            }
        }
        let identities = requirement_identities.build();
        let closure_digest =
            selected_closure_identity_digest(&plans, &plan_digests, &[], &[], &[], &identities);
        Ok(Self {
            plans,
            plan_report_fingerprints,
            plan_digests,
            plan_schema_digests,
            report_fingerprint,
            closure_digest,
            installation_reach_resolutions: Vec::new(),
            specialized_requirement_rows: Vec::new(),
            external_requirement_applications: Vec::new(),
            toolchain_settled_identities: Vec::new(),
            identities,
        })
    }

    pub fn with_toolchain_settled_plan(mut self, plan: ProviderPlan) -> Result<Self, String> {
        if !self.installation_reach_resolutions.is_empty()
            || !self.specialized_requirement_rows.is_empty()
            || !self.external_requirement_applications.is_empty()
        {
            return Err(
                "selected provider closure must join toolchain-settled plans before attaching installation reach or specialization evidence"
                    .into(),
            );
        }
        let errors = plan.validate_candidate_against_schema();
        if !errors.is_empty() {
            return Err(format!(
                "toolchain-settled provider plan `{}` is malformed: {}",
                plan.name,
                errors.join("; ")
            ));
        }
        let identity = plan.report_fingerprint();
        if identity == 0 {
            return Err(format!(
                "toolchain-settled provider plan `{}` produced the reserved zero identity",
                plan.name
            ));
        }
        if self.plan_report_fingerprints.contains(&identity) {
            return Err(format!(
                "toolchain-settled provider plan `{}` collides with a selected plan at identity {identity:#018x}",
                plan.name
            ));
        }
        if self.plans.iter().any(|existing| {
            existing.schema.selection_slot_identity() == plan.schema.selection_slot_identity()
        }) {
            return Err(format!(
                "boundary slot `{}` has more than one selected provider plan",
                plan.schema
                    .identity_text(plan.schema.declaration.trait_name)
            ));
        }
        let mut requirement_identities = self.identities.clone().into_builder();
        for row in &plan.rows {
            requirement_identities.intern(plan.identities.text(row.requirement_identity));
        }
        self.identities = requirement_identities.build();
        let mut lo = 0usize;
        let mut hi = self.plans.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if plan.selection_order_with_fingerprints(
                identity,
                &self.plans[mid],
                self.plan_report_fingerprints[mid],
            ) == std::cmp::Ordering::Less
            {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        let position = lo;
        let plan_digest = plan.identity_digest();
        let schema_digest = plan.schema_identity_digest();
        self.plans.insert(position, plan);
        self.plan_report_fingerprints.insert(position, identity);
        self.plan_digests.insert(position, plan_digest);
        self.plan_schema_digests.insert(position, schema_digest);
        if let Err(insert_at) = lookup_sorted_insert(&self.toolchain_settled_identities, &identity)
        {
            if insert_at == self.toolchain_settled_identities.len() {
                self.toolchain_settled_identities.push(identity);
            } else {
                self.toolchain_settled_identities
                    .insert(insert_at, identity);
            }
        }
        self.refresh_report_fingerprint();
        Ok(self)
    }

    pub fn is_toolchain_settled(&self, plan: &ProviderPlan) -> bool {
        if self.toolchain_settled_identities.is_empty() {
            return false;
        }
        self.plans
            .iter()
            .zip(&self.plan_report_fingerprints)
            .any(|(member, &fingerprint)| {
                contains_sorted(&self.toolchain_settled_identities, &fingerprint) && member == plan
            })
    }

    pub fn plans(&self) -> &[ProviderPlan] {
        &self.plans
    }

    pub fn plans_with_report_fingerprints(&self) -> impl Iterator<Item = (&ProviderPlan, u64)> {
        self.plans
            .iter()
            .zip(self.plan_report_fingerprints.iter().copied())
    }

    pub fn plan_digests(&self) -> &[ProviderPlanDigest] {
        &self.plan_digests
    }

    pub fn plan_schema_digests(&self) -> &[ServiceSchemaDigest] {
        &self.plan_schema_digests
    }

    pub fn plans_with_digests(&self) -> impl Iterator<Item = (&ProviderPlan, ProviderPlanDigest)> {
        self.plans.iter().zip(self.plan_digests.iter().copied())
    }

    pub fn plan_index_of(&self, plan: &ProviderPlan) -> Option<usize> {
        let base = self.plans.as_ptr() as usize;
        let ptr = (plan as *const ProviderPlan) as usize;
        let stride = std::mem::size_of::<ProviderPlan>();
        if stride == 0 || ptr < base {
            return None;
        }
        let offset = ptr - base;
        if !offset.is_multiple_of(stride) {
            return None;
        }
        let index = offset / stride;
        self.plans
            .get(index)
            .is_some_and(|slot| std::ptr::eq(slot, plan))
            .then_some(index)
    }

    pub fn plan_digest_for(&self, plan: &ProviderPlan) -> ProviderPlanDigest {
        self.plan_index_of(plan)
            .map_or_else(|| plan.identity_digest(), |index| self.plan_digests[index])
    }

    pub fn schema_digest_for(&self, plan: &ProviderPlan) -> ServiceSchemaDigest {
        self.plan_index_of(plan).map_or_else(
            || plan.schema_identity_digest(),
            |index| self.plan_schema_digests[index],
        )
    }

    pub fn with_direct_boundary_plans(mut self, plans: Vec<ProviderPlan>) -> Result<Self, String> {
        if plans.is_empty() {
            return Ok(self);
        }
        let checked = Self::from_selected_plans(plans)?;
        if self.plans.is_empty() {
            return Ok(checked);
        }
        if !self.plans.is_empty() && !checked.plans.is_empty() {
            if self.plans.len().saturating_mul(checked.plans.len()) <= 64 {
                for (plan, &plan_fingerprint) in
                    checked.plans.iter().zip(&checked.plan_report_fingerprints)
                {
                    if self.plans.iter().zip(&self.plan_report_fingerprints).any(
                        |(existing, &existing_fingerprint)| {
                            existing_fingerprint == plan_fingerprint
                                || (existing.schema.declaration.trait_package_identity
                                    == plan.schema.declaration.trait_package_identity
                                    && existing
                                        .schema
                                        .identity_text(existing.schema.declaration.trait_name)
                                        == plan
                                            .schema
                                            .identity_text(plan.schema.declaration.trait_name))
                        },
                    ) {
                        return Err(format!(
                            "direct boundary callable `{}` collides with an existing selected plan",
                            plan.name
                        ));
                    }
                }
            } else {
                let mut existing_fps = self.plan_report_fingerprints.clone();
                if existing_fps.len() > 1 && !existing_fps.is_sorted() {
                    existing_fps.sort_unstable();
                }
                let mut existing_slots: Vec<_> = self
                    .plans
                    .iter()
                    .map(|existing| {
                        (
                            existing.schema.declaration.trait_package_identity,
                            existing
                                .schema
                                .identity_text(existing.schema.declaration.trait_name),
                        )
                    })
                    .collect();
                if existing_slots.len() > 1 && !existing_slots.is_sorted() {
                    existing_slots.sort_unstable();
                }
                for (plan, &plan_fingerprint) in
                    checked.plans.iter().zip(&checked.plan_report_fingerprints)
                {
                    let slot = (
                        plan.schema.declaration.trait_package_identity,
                        plan.schema
                            .identity_text(plan.schema.declaration.trait_name),
                    );
                    if contains_sorted(&existing_fps, &plan_fingerprint)
                        || contains_sorted(&existing_slots, &slot)
                    {
                        return Err(format!(
                            "direct boundary callable `{}` collides with an existing selected plan",
                            plan.name
                        ));
                    }
                }
            }
        }
        let mut identities = std::mem::take(&mut self.identities).into_builder();
        for plan in &checked.plans {
            for row in &plan.rows {
                identities.intern(plan.identities.text(row.requirement_identity));
            }
        }
        self.identities = identities.build();
        let mut entries: Vec<(ProviderPlan, u64, ProviderPlanDigest, ServiceSchemaDigest)> = self
            .plans
            .into_iter()
            .zip(self.plan_report_fingerprints)
            .zip(self.plan_digests)
            .zip(self.plan_schema_digests)
            .map(|(((plan, fp), digest), schema_digest)| (plan, fp, digest, schema_digest))
            .chain(
                checked
                    .plans
                    .into_iter()
                    .zip(checked.plan_report_fingerprints)
                    .zip(checked.plan_digests)
                    .zip(checked.plan_schema_digests)
                    .map(|(((plan, fp), digest), schema_digest)| (plan, fp, digest, schema_digest)),
            )
            .collect();
        if entries.len() > 1
            && !entries.is_sorted_by(|(left, left_fp, _, _), (right, right_fp, _, _)| {
                left.selection_order_with_fingerprints(*left_fp, right, *right_fp)
                    != std::cmp::Ordering::Greater
            })
        {
            entries.sort_by(|(left, left_fp, _, _), (right, right_fp, _, _)| {
                left.selection_order_with_fingerprints(*left_fp, right, *right_fp)
            });
        }
        self.plans = Vec::with_capacity(entries.len());
        self.plan_report_fingerprints = Vec::with_capacity(entries.len());
        self.plan_digests = Vec::with_capacity(entries.len());
        self.plan_schema_digests = Vec::with_capacity(entries.len());
        for (plan, fingerprint, plan_digest, schema_digest) in entries {
            self.plans.push(plan);
            self.plan_report_fingerprints.push(fingerprint);
            self.plan_digests.push(plan_digest);
            self.plan_schema_digests.push(schema_digest);
        }
        self.refresh_report_fingerprint();
        Ok(self)
    }

    fn plan_index_by_report_fingerprint(&self, report_fingerprint: u64) -> Option<usize> {
        self.plan_report_fingerprints
            .iter()
            .position(|&fingerprint| fingerprint == report_fingerprint)
    }

    fn sorted_plan_indices_by_fingerprint(&self) -> Vec<(u64, usize)> {
        let mut plan_indices: Vec<(u64, usize)> = self
            .plan_report_fingerprints
            .iter()
            .copied()
            .enumerate()
            .map(|(plan_index, fingerprint)| (fingerprint, plan_index))
            .collect();
        if plan_indices.len() > 1 && !plan_indices.is_sorted_by_key(|&(fingerprint, _)| fingerprint)
        {
            plan_indices.sort_unstable_by_key(|&(fingerprint, _)| fingerprint);
        }
        plan_indices
    }

    pub fn plan_by_exact_evidence(
        &self,
        report_identity: u64,
        exact_plan: &ProviderPlan,
    ) -> Option<&ProviderPlan> {
        self.plans
            .iter()
            .zip(&self.plan_report_fingerprints)
            .find_map(|(plan, &fingerprint)| {
                (fingerprint == report_identity && plan == exact_plan).then_some(plan)
            })
    }

    pub const fn report_fingerprint(&self) -> u64 {
        self.report_fingerprint
    }

    fn refresh_report_fingerprint(&mut self) {
        self.report_fingerprint = selected_closure_report_fingerprint(
            &self.plan_report_fingerprints,
            &self.installation_reach_resolutions,
            &self.specialized_requirement_rows,
            &self.external_requirement_applications,
            &self.identities,
        );
        self.closure_digest = selected_closure_identity_digest(
            &self.plans,
            &self.plan_digests,
            &self.installation_reach_resolutions,
            &self.specialized_requirement_rows,
            &self.external_requirement_applications,
            &self.identities,
        );
    }

    pub const fn compatibility_report_identity(&self) -> u64 {
        self.report_fingerprint
    }

    pub const fn identity_digest(&self) -> SelectedProviderClosureDigest {
        self.closure_digest
    }

    pub const fn identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.identities
    }

    pub fn identity_text(&self, identity: terminal_psi::TerminalIdentityIndex) -> &str {
        identity_text(&self.identities, identity)
    }

    pub fn is_empty(&self) -> bool {
        self.plans.is_empty()
    }

    pub fn with_installation_reach_resolutions(
        mut self,
        mut resolutions: Vec<InstallationReachResolution>,
        resolution_identities: &terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, String> {
        if resolutions.is_empty() && self.installation_reach_resolutions.is_empty() {
            return Ok(self);
        }
        if !resolutions.is_empty() {
            let mut identities = std::mem::take(&mut self.identities).into_builder();
            for resolution in &mut resolutions {
                resolution.requirement_identity = identities.intern(identity_text(
                    resolution_identities,
                    resolution.requirement_identity,
                ));
            }
            self.identities = identities.build();
        }
        if resolutions.len() > 1 {
            let order = |left: &InstallationReachResolution,
                         right: &InstallationReachResolution| {
                self.identity_text(left.requirement_identity)
                    .cmp(self.identity_text(right.requirement_identity))
                    .then_with(|| {
                        left.provider_plan_report_identity
                            .cmp(&right.provider_plan_report_identity)
                    })
            };
            if !resolutions
                .is_sorted_by(|left, right| order(left, right) != std::cmp::Ordering::Greater)
            {
                resolutions.sort_by(order);
            }
            for pair in resolutions.windows(2) {
                if pair[0].requirement_identity == pair[1].requirement_identity
                    && pair[0].provider_plan_report_identity
                        == pair[1].provider_plan_report_identity
                {
                    return Err(format!(
                        "installation reach requirement `{}` has more than one selected resolution under provider plan {:#018x}",
                        self.identity_text(pair[0].requirement_identity),
                        pair[0].provider_plan_report_identity
                    ));
                }
            }
        }
        let (sorted_plans, sorted_plan_requirements) = if resolutions.len() > 1 {
            let sorted_plans = self.sorted_plan_indices_by_fingerprint();
            let total_rows: usize = self.plans.iter().map(|plan| plan.rows.len()).sum();
            let mut plan_requirements: Vec<(usize, &str)> = Vec::with_capacity(total_rows);
            for (plan_index, plan) in self.plans.iter().enumerate() {
                for row in &plan.rows {
                    plan_requirements
                        .push((plan_index, plan.identities.text(row.requirement_identity)));
                }
            }
            if plan_requirements.len() > 1 && !plan_requirements.is_sorted() {
                plan_requirements.sort_unstable();
            }
            (Some(sorted_plans), Some(plan_requirements))
        } else {
            (None, None)
        };
        for resolution in &mut resolutions {
            if resolution.requirement_identity.is_absent() {
                return Err(
                    "installation reach resolution has an empty requirement identity".into(),
                );
            }
            if resolution.upper_bound.len() > 1 {
                if !resolution.upper_bound.is_sorted() {
                    resolution.upper_bound.sort();
                }
                resolution.upper_bound.dedup();
            }
            if resolution.resolved_row.len() > 1 {
                if !resolution.resolved_row.is_sorted() {
                    resolution.resolved_row.sort();
                }
                resolution.resolved_row.dedup();
            }
            if !sorted_is_subset_of(&resolution.resolved_row, &resolution.upper_bound) {
                return Err(format!(
                    "installation reach for `{}` exceeds its declared upper bound",
                    self.identity_text(resolution.requirement_identity)
                ));
            }
            let plan_index = match &sorted_plans {
                Some(table) => {
                    lookup_sorted_plan_index(table, resolution.provider_plan_report_identity)
                }
                None => {
                    self.plan_index_by_report_fingerprint(resolution.provider_plan_report_identity)
                }
            };
            let Some(plan_index) = plan_index else {
                return Err(format!(
                    "installation reach resolution for `{}` names unselected provider plan {:#018x}",
                    self.identity_text(resolution.requirement_identity),
                    resolution.provider_plan_report_identity
                ));
            };
            let plan = &self.plans[plan_index];
            let requirement_present = match (
                &sorted_plan_requirements,
                self.identities.text(resolution.requirement_identity),
            ) {
                (Some(table), Some(requirement_text)) => {
                    contains_sorted(table, &(plan_index, requirement_text))
                }
                (Some(_), None) => false,
                (None, requirement_text) => plan.rows.iter().any(|row| {
                    Some(plan.identities.text(row.requirement_identity)) == requirement_text
                }),
            };
            if !requirement_present {
                return Err(format!(
                    "installation reach resolution for `{}` is absent from selected provider plan `{}`",
                    self.identity_text(resolution.requirement_identity),
                    plan.name
                ));
            }
        }
        self.installation_reach_resolutions = resolutions;
        self.refresh_report_fingerprint();
        Ok(self)
    }

    pub fn installation_reach_resolutions(&self) -> &[InstallationReachResolution] {
        &self.installation_reach_resolutions
    }

    pub fn with_specialized_requirement_rows(
        mut self,
        mut rows: Vec<SelectedRequirementSpecialization>,
        row_identities: &terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, String> {
        if rows.is_empty() && self.specialized_requirement_rows.is_empty() {
            return Ok(self);
        }
        if !rows.is_empty() {
            let mut identities = std::mem::take(&mut self.identities).into_builder();
            for row in &mut rows {
                row.selected_requirement_identity = identities.intern(identity_text(
                    row_identities,
                    row.selected_requirement_identity,
                ));
                row.selected_machine_identity =
                    identities.intern(identity_text(row_identities, row.selected_machine_identity));
                row.requirement_identity =
                    identities.intern(identity_text(row_identities, row.requirement_identity));
                row.machine_identity =
                    identities.intern(identity_text(row_identities, row.machine_identity));
            }
            self.identities = identities.build();
        }
        if rows.len() > 1 {
            let order = |left: &SelectedRequirementSpecialization,
                         right: &SelectedRequirementSpecialization| {
                self.identity_text(left.requirement_identity)
                    .cmp(self.identity_text(right.requirement_identity))
                    .then_with(|| {
                        left.provider_plan_report_identity
                            .cmp(&right.provider_plan_report_identity)
                    })
                    .then_with(|| {
                        self.identity_text(left.machine_identity)
                            .cmp(self.identity_text(right.machine_identity))
                    })
            };
            if !rows.is_sorted_by(|left, right| order(left, right) != std::cmp::Ordering::Greater) {
                rows.sort_by(order);
            }
            for pair in rows.windows(2) {
                if pair[0].requirement_identity == pair[1].requirement_identity {
                    return Err(format!(
                        "closed requirement `{}` has more than one selected specialization row",
                        self.identity_text(pair[0].requirement_identity)
                    ));
                }
            }
        }
        let (sorted_plans, sorted_plan_rows) = if rows.len() > 1 {
            let sorted_plans = self.sorted_plan_indices_by_fingerprint();
            let total_rows: usize = self.plans.iter().map(|plan| plan.rows.len()).sum();
            let mut plan_rows: Vec<(usize, &str, usize)> = Vec::with_capacity(total_rows);
            for (plan_index, plan) in self.plans.iter().enumerate() {
                for (row_index, plan_row) in plan.rows.iter().enumerate() {
                    plan_rows.push((
                        plan_index,
                        plan.identities.text(plan_row.requirement_identity),
                        row_index,
                    ));
                }
            }
            if plan_rows.len() > 1
                && !plan_rows.is_sorted_by_key(|&(plan_index, requirement_text, _)| {
                    (plan_index, requirement_text)
                })
            {
                plan_rows.sort_unstable_by_key(|&(plan_index, requirement_text, _)| {
                    (plan_index, requirement_text)
                });
            }
            (Some(sorted_plans), Some(plan_rows))
        } else {
            (None, None)
        };
        let row_binding_matches = |plan: &ProviderPlan,
                                   plan_row: &crate::plans::ProviderPlanRow,
                                   row: &SelectedRequirementSpecialization|
         -> bool {
            match &plan_row.binding {
                crate::plans::ProviderBinding::CheckedAdapter {
                    machine_identity, ..
                } => {
                    Some(plan.identity_text(*machine_identity))
                        == self.identities.text(row.selected_machine_identity)
                }
                crate::plans::ProviderBinding::Import { .. }
                | crate::plans::ProviderBinding::CompilerIntrinsic { .. }
                | crate::plans::ProviderBinding::Syscall { .. } => {
                    row.selected_machine_identity == row.selected_requirement_identity
                        && row.machine_identity == row.selected_requirement_identity
                }
                _ => false,
            }
        };
        for row in &rows {
            if self
                .external_requirement_application(self.identity_text(row.requirement_identity))
                .is_some()
            {
                return Err("checked specialization shadows a closed external requirement".into());
            }
            if row.selected_requirement_identity.is_absent()
                || row.selected_machine_identity.is_absent()
                || row.requirement_identity.is_absent()
                || row.machine_identity.is_absent()
            {
                return Err("selected requirement specialization has an empty identity".into());
            }
            let plan_index = match &sorted_plans {
                Some(table) => lookup_sorted_plan_index(table, row.provider_plan_report_identity),
                None => self.plan_index_by_report_fingerprint(row.provider_plan_report_identity),
            };
            let Some(plan_index) = plan_index else {
                return Err(format!(
                    "selected requirement specialization for `{}` names unselected provider plan {:#018x}",
                    self.identity_text(row.requirement_identity),
                    row.provider_plan_report_identity
                ));
            };
            let plan = &self.plans[plan_index];
            let bound = match (
                &sorted_plan_rows,
                self.identities.text(row.selected_requirement_identity),
            ) {
                (Some(table), Some(selected_requirement_text)) => {
                    let start = first_sorted_index_by(table, |&(entry_plan, entry_req, _)| {
                        (entry_plan, entry_req) < (plan_index, selected_requirement_text)
                    });
                    table[start..]
                        .iter()
                        .take_while(|&&(entry_plan, entry_req, _)| {
                            entry_plan == plan_index && entry_req == selected_requirement_text
                        })
                        .any(|&(_, _, row_index)| {
                            row_binding_matches(plan, &plan.rows[row_index], row)
                        })
                }
                (Some(_), None) => false,
                (None, selected_requirement_text) => plan.rows.iter().any(|plan_row| {
                    Some(plan.identities.text(plan_row.requirement_identity))
                        == selected_requirement_text
                        && row_binding_matches(plan, plan_row, row)
                }),
            };
            if !bound {
                return Err(format!(
                    "selected requirement specialization for `{}` is absent from selected provider plan `{}`",
                    self.identity_text(row.requirement_identity),
                    plan.name
                ));
            }
        }
        self.specialized_requirement_rows = rows;
        self.refresh_report_fingerprint();
        Ok(self)
    }

    pub fn specialized_requirement_rows(&self) -> &[SelectedRequirementSpecialization] {
        &self.specialized_requirement_rows
    }

    pub fn without_checked_specializations(mut self) -> Self {
        let previous_len = self.specialized_requirement_rows.len();
        if previous_len == 0 {
            return self;
        }
        if previous_len > 1 {
            let mut checked_adapter_rows: Vec<(u64, &str)> = Vec::new();
            for (plan, &fingerprint) in self.plans.iter().zip(&self.plan_report_fingerprints) {
                for row in &plan.rows {
                    if matches!(
                        row.binding,
                        crate::plans::ProviderBinding::CheckedAdapter { .. }
                    ) {
                        checked_adapter_rows
                            .push((fingerprint, plan.identities.text(row.requirement_identity)));
                    }
                }
            }
            if checked_adapter_rows.len() > 1 && !checked_adapter_rows.is_sorted() {
                checked_adapter_rows.sort_unstable();
            }
            let identities = &self.identities;
            self.specialized_requirement_rows.retain(|specialization| {
                let Some(requirement_text) =
                    identities.text(specialization.selected_requirement_identity)
                else {
                    return true;
                };
                !contains_sorted(
                    &checked_adapter_rows,
                    &(
                        specialization.provider_plan_report_identity,
                        requirement_text,
                    ),
                )
            });
        } else {
            self.specialized_requirement_rows.retain(|specialization| {
                !self.plans.iter().zip(&self.plan_report_fingerprints).any(
                    |(plan, &fingerprint)| {
                        fingerprint == specialization.provider_plan_report_identity
                            && plan.rows.iter().any(|row| {
                                matches!(
                                    row.binding,
                                    crate::plans::ProviderBinding::CheckedAdapter { .. }
                                ) && Some(plan.identities.text(row.requirement_identity))
                                    == self
                                        .identities
                                        .text(specialization.selected_requirement_identity)
                            })
                    },
                )
            });
        }
        if self.specialized_requirement_rows.len() != previous_len {
            self.refresh_report_fingerprint();
        }
        self
    }

    pub fn specialized_requirement_row(
        &self,
        requirement_identity: &str,
    ) -> Option<&SelectedRequirementSpecialization> {
        let index = lookup_sorted_by(&self.specialized_requirement_rows, |row| {
            self.identity_text(row.requirement_identity)
                .cmp(requirement_identity)
        })?;
        Some(&self.specialized_requirement_rows[index])
    }

    pub fn specialized_requirement_rows_for_row<'a>(
        &'a self,
        provider_plan_report_identity: u64,
        selected_requirement_identity: &'a str,
    ) -> impl Iterator<Item = &'a SelectedRequirementSpecialization> + 'a {
        let selected_index = self.identities.index_of(selected_requirement_identity);
        self.specialized_requirement_rows.iter().filter(move |row| {
            row.provider_plan_report_identity == provider_plan_report_identity
                && Some(row.selected_requirement_identity) == selected_index
        })
    }

    pub fn selected_row_requirement_identities<'a>(
        &'a self,
        provider_plan_report_identity: u64,
        row_requirement_identity: &'a str,
    ) -> Vec<&'a str> {
        if self.specialized_requirement_rows.is_empty()
            && self.external_requirement_applications.is_empty()
        {
            return vec![row_requirement_identity];
        }
        let row_index = self.identities.index_of(row_requirement_identity);
        let mut identities = self
            .specialized_requirement_rows_for_row(
                provider_plan_report_identity,
                row_requirement_identity,
            )
            .map(|row| self.identity_text(row.requirement_identity))
            .collect::<Vec<_>>();
        identities.extend(
            self.external_requirement_applications
                .iter()
                .filter(|row| {
                    row.provider_plan_report_identity == provider_plan_report_identity
                        && Some(row.selected_requirement_identity) == row_index
                })
                .filter_map(|row| self.identities.text(row.requirement_identity)),
        );
        if identities.is_empty() {
            identities.push(row_requirement_identity);
        } else if identities.len() > 1 {
            if !identities.is_sorted() {
                identities.sort_unstable();
            }
            identities.dedup();
        }
        identities
    }

    pub fn selected_requirement_identity<'a>(&'a self, requirement: &'a str) -> &'a str {
        if let Some(row) = self.external_requirement_application(requirement) {
            return self.identity_text(row.selected_requirement_identity);
        }
        self.specialized_requirement_row(requirement)
            .map_or(requirement, |row| {
                self.identity_text(row.selected_requirement_identity)
            })
    }

    pub fn selected_requirement_target<'a>(
        &'a self,
        requirement: &'a str,
    ) -> Option<(&'a str, Option<u64>)> {
        if let Some(row) = self.specialized_requirement_row(requirement) {
            return Some((
                self.identities.text(row.selected_requirement_identity)?,
                Some(row.provider_plan_report_identity),
            ));
        }
        if let Some(row) = self.external_requirement_application(requirement) {
            return Some((
                self.identities.text(row.selected_requirement_identity)?,
                Some(row.provider_plan_report_identity),
            ));
        }
        Some((requirement, None))
    }

    pub fn selected_row_matches_requirement(
        &self,
        requirement: &str,
        selected_requirement: &str,
        provider_plan_report_identity: u64,
    ) -> bool {
        let Some((expected_requirement, expected_plan_identity)) =
            self.selected_requirement_target(requirement)
        else {
            return false;
        };
        expected_requirement == selected_requirement
            && expected_plan_identity
                .is_none_or(|identity| identity == provider_plan_report_identity)
    }

    pub fn selected_requirement_row(
        &self,
        requirement: &str,
    ) -> Option<(&ProviderPlan, &crate::plans::ProviderPlanRow)> {
        let (target_requirement, target_plan_fingerprint) =
            self.selected_requirement_target(requirement)?;
        self.plans_with_report_fingerprints()
            .find_map(|(plan, fingerprint)| {
                if let Some(expected_fp) = target_plan_fingerprint
                    && fingerprint != expected_fp
                {
                    return None;
                }
                let target_id = plan.identities.id_at(target_requirement)?;
                plan.rows
                    .iter()
                    .find(|row| row.requirement_identity == target_id)
                    .map(|row| (plan, row))
            })
    }

    pub fn external_requirement_applications(&self) -> &[SelectedExternalRequirementApplication] {
        &self.external_requirement_applications
    }

    pub fn external_requirement_application(
        &self,
        requirement: &str,
    ) -> Option<&SelectedExternalRequirementApplication> {
        let index = lookup_sorted_by(&self.external_requirement_applications, |row| {
            self.identity_text(row.requirement_identity)
                .cmp(requirement)
        })?;
        Some(&self.external_requirement_applications[index])
    }

    pub fn with_external_requirement_applications(
        mut self,
        mut rows: Vec<SelectedExternalRequirementApplication>,
        row_identities: &TerminalIdentityTable,
    ) -> Result<Self, String> {
        if rows.is_empty() && self.external_requirement_applications.is_empty() {
            return Ok(self);
        }
        if !rows.is_empty() {
            let mut identities = std::mem::take(&mut self.identities).into_builder();
            for row in &mut rows {
                row.selected_requirement_identity = identities.intern(identity_text(
                    row_identities,
                    row.selected_requirement_identity,
                ));
                row.requirement_identity =
                    identities.intern(identity_text(row_identities, row.requirement_identity));
            }
            self.identities = identities.build();
        }
        if rows.len() > 1 {
            if !rows.is_sorted_by(|left, right| {
                self.identity_text(left.requirement_identity)
                    <= self.identity_text(right.requirement_identity)
            }) {
                rows.sort_by(|left, right| {
                    self.identity_text(left.requirement_identity)
                        .cmp(self.identity_text(right.requirement_identity))
                });
            }
            for pair in rows.windows(2) {
                if pair[0].requirement_identity == pair[1].requirement_identity {
                    return Err(
                        "closed external requirement has multiple selected applications".into(),
                    );
                }
            }
        }
        let (sorted_plans, sorted_plan_rows, all_plan_requirements) = if rows.len() > 1 {
            let sorted_plans = self.sorted_plan_indices_by_fingerprint();
            let total_rows: usize = self.plans.iter().map(|plan| plan.rows.len()).sum();
            let mut plan_rows: Vec<(usize, &str, usize)> = Vec::with_capacity(total_rows);
            let mut requirement_names: Vec<&str> = Vec::with_capacity(total_rows);
            for (plan_index, plan) in self.plans.iter().enumerate() {
                for (row_index, plan_row) in plan.rows.iter().enumerate() {
                    let requirement_text = plan.identities.text(plan_row.requirement_identity);
                    plan_rows.push((plan_index, requirement_text, row_index));
                    requirement_names.push(requirement_text);
                }
            }
            if plan_rows.len() > 1
                && !plan_rows.is_sorted_by_key(|&(plan_index, requirement_text, _)| {
                    (plan_index, requirement_text)
                })
            {
                plan_rows.sort_unstable_by_key(|&(plan_index, requirement_text, _)| {
                    (plan_index, requirement_text)
                });
            }
            if requirement_names.len() > 1 && !requirement_names.is_sorted() {
                requirement_names.sort_unstable();
            }
            (Some(sorted_plans), Some(plan_rows), Some(requirement_names))
        } else {
            (None, None, None)
        };
        for row in &rows {
            if row.selected_requirement_identity.is_absent()
                || row.requirement_identity.is_absent()
                || row.selected_requirement_identity == row.requirement_identity
            {
                return Err(
                    "closed external requirement lost its distinct source identities".into(),
                );
            }
            let plan_index = match &sorted_plans {
                Some(table) => lookup_sorted_plan_index(table, row.provider_plan_report_identity),
                None => self.plan_index_by_report_fingerprint(row.provider_plan_report_identity),
            }
            .ok_or("closed external requirement names an unselected plan")?;
            let plan = &self.plans[plan_index];
            if self.plan_digests[plan_index] != row.provider_plan_digest {
                return Err("closed external requirement substituted its selected plan".into());
            }
            let selected = match (
                &sorted_plan_rows,
                self.identities.text(row.selected_requirement_identity),
            ) {
                (Some(table), Some(selected_requirement_text)) => {
                    let start = first_sorted_index_by(table, |&(entry_plan, entry_req, _)| {
                        (entry_plan, entry_req) < (plan_index, selected_requirement_text)
                    });
                    let matches = &table[start..];
                    let match_count = matches
                        .iter()
                        .take_while(|&&(entry_plan, entry_req, _)| {
                            entry_plan == plan_index && entry_req == selected_requirement_text
                        })
                        .count();
                    if match_count == 0 {
                        return Err("closed external requirement lost its selected row".into());
                    }
                    let selected_row = &plan.rows[matches[0].2];
                    if match_count > 1
                        || !matches!(selected_row.binding, ProviderBinding::Import { .. })
                    {
                        return Err(
                            "closed external requirement requires exactly one selected Import row"
                                .into(),
                        );
                    }
                    selected_row
                }
                (Some(_), None) => {
                    return Err("closed external requirement lost its selected row".into());
                }
                (None, selected_requirement_text) => {
                    let mut matching = plan.rows.iter().filter(|selected| {
                        Some(plan.identities.text(selected.requirement_identity))
                            == selected_requirement_text
                    });
                    let selected_row = matching
                        .next()
                        .ok_or("closed external requirement lost its selected row")?;
                    if matching.next().is_some()
                        || !matches!(selected_row.binding, ProviderBinding::Import { .. })
                    {
                        return Err(
                            "closed external requirement requires exactly one selected Import row"
                                .into(),
                        );
                    }
                    selected_row
                }
            };
            let _ = selected;
            let requirement = self.identity_text(row.requirement_identity);
            let conflicts_with_plan_row = match &all_plan_requirements {
                Some(table) => contains_sorted(table, &requirement),
                None => self.plans.iter().any(|candidate| {
                    candidate.rows.iter().any(|selected| {
                        candidate.identities.text(selected.requirement_identity) == requirement
                    })
                }),
            };
            if self.specialized_requirement_row(requirement).is_some() || conflicts_with_plan_row {
                return Err(
                    "closed external requirement conflicts with another selected requirement"
                        .into(),
                );
            }
        }
        self.external_requirement_applications = rows;
        self.refresh_report_fingerprint();
        Ok(self)
    }

    fn installation_reach_resolution(
        &self,
        requirement_identity: &str,
    ) -> Option<&InstallationReachResolution> {
        let requirement_identity = self.selected_requirement_identity(requirement_identity);
        let start = first_sorted_index_by(&self.installation_reach_resolutions, |resolution| {
            self.identity_text(resolution.requirement_identity) < requirement_identity
        });
        let first = self.installation_reach_resolutions.get(start)?;
        if self.identity_text(first.requirement_identity) != requirement_identity {
            return None;
        }
        if self
            .installation_reach_resolutions
            .get(start + 1)
            .is_some_and(|next| {
                self.identity_text(next.requirement_identity) == requirement_identity
            })
        {
            return None;
        }
        Some(first)
    }

    /// Resolve every root dependency against this exact selected installation.
    /// The portable upper bound and the selected row must describe the same
    /// requirement. Known services are recovered from this artifact's catalogue.
    pub fn resolve_root_service_reach(
        &self,
        module: &terminal_psi::TerminalModule,
    ) -> Result<Vec<semantic_vocabulary::ServiceId>, String> {
        let reach = &module.interfaces.root_service_reach;
        if reach.installation_dependencies.is_empty() {
            return Ok(reach.concrete.clone());
        }
        let service_identity = |service: &terminal_psi::ServiceDeclaration| {
            module
                .identities
                .text(service.identity)
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| {
                    format!(
                        "internal compiler error: root installation reach is missing service {:?}",
                        service.id
                    )
                })
        };
        let mut services = module
            .interfaces
            .services
            .iter()
            .map(|row| Ok((service_identity(row)?, row.id)))
            .collect::<Result<Vec<_>, String>>()?;
        if services.len() > 1 && !services.is_sorted_by_key(|&(identity, _)| identity) {
            services.sort_unstable_by_key(|(identity, _)| *identity);
        }
        if services.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("root installation reach has competing service identities".into());
        }
        let mut resolved = reach.concrete.clone();
        for dependency in &reach.installation_dependencies {
            let requirement = module
                .identities
                .text(dependency.requirement_identity)
                .filter(|identity| !identity.is_empty())
                .ok_or("root installation reach lost its exact requirement")?;
            let row = self
                .installation_reach_resolution(requirement)
                .ok_or_else(|| {
                    format!("root installation reach has no unique selected row for {requirement}")
                })?;
            let mut upper = dependency
                .upper_bound
                .iter()
                .map(|id| {
                    let dense_pos = usize::try_from(id.get())
                        .ok()
                        .and_then(|raw| raw.checked_sub(1))
                        .filter(|&idx| {
                            module
                                .interfaces
                                .services
                                .get(idx)
                                .is_some_and(|service| service.id == *id)
                        });
                    let position = match dense_pos {
                        Some(idx) => idx,
                        None => lookup_sorted_by(&module.interfaces.services, |service| {
                            service.id.cmp(id)
                        })
                        .ok_or_else(|| {
                            format!("root installation reach names an absent service {id:?}")
                        })?,
                    };
                    service_identity(&module.interfaces.services[position])
                })
                .collect::<Result<Vec<_>, _>>()?;
            if upper.len() > 1 && !upper.is_sorted() {
                upper.sort_unstable();
            }
            if !upper
                .iter()
                .copied()
                .eq(row.upper_bound.iter().map(String::as_str))
            {
                return Err(format!(
                    "root installation reach bound differs from selected row for {requirement}"
                ));
            }
            for name in &row.resolved_row {
                let position =
                    lookup_sorted_by(&services, |(identity, _)| (*identity).cmp(name.as_str()))
                        .ok_or_else(|| {
                            format!("root installation reach has no declared service `{name}`")
                        })?;
                resolved.push(services[position].1);
            }
        }
        if resolved.len() > 1 {
            if !resolved.is_sorted() {
                resolved.sort_unstable();
            }
            resolved.dedup();
        }
        Ok(resolved)
    }
}

impl SelectedProviderPlanCandidate {
    pub fn validate(self) -> Result<SelectedProviderPlanFacts, String> {
        let (ordinary, toolchain) = if self.toolchain_settled_identities.is_empty() {
            (self.plans.clone(), Vec::new())
        } else {
            let mut ordinary = Vec::with_capacity(self.plans.len());
            let mut toolchain = Vec::new();
            for plan in &self.plans {
                if contains_sorted(
                    &self.toolchain_settled_identities,
                    &plan.report_fingerprint(),
                ) {
                    toolchain.push(plan.clone());
                } else {
                    ordinary.push(plan.clone());
                }
            }
            (ordinary, toolchain)
        };
        let mut recovered = SelectedProviderPlanFacts::from_selected_plans(ordinary)?;
        for plan in toolchain {
            recovered = recovered.with_toolchain_settled_plan(plan)?;
        }
        if recovered.plans != self.plans
            || recovered.toolchain_settled_identities != self.toolchain_settled_identities
            || recovered
                .identities
                .entries()
                .iter()
                .any(|identity| self.identities.index_of(identity).is_none())
        {
            return Err(
                "recovered selected provider roster changed order, membership or identity custody"
                    .to_owned(),
            );
        }
        recovered.identities = self.identities.clone();
        recovered = recovered.with_installation_reach_resolutions(
            self.installation_reach_resolutions.clone(),
            &self.identities,
        )?;
        recovered = recovered.with_specialized_requirement_rows(
            self.specialized_requirement_rows.clone(),
            &self.identities,
        )?;
        recovered = recovered.with_external_requirement_applications(
            self.external_requirement_applications.clone(),
            &self.identities,
        )?;
        if recovered.report_fingerprint != self.report_fingerprint
            || recovered.installation_reach_resolutions != self.installation_reach_resolutions
            || recovered.specialized_requirement_rows != self.specialized_requirement_rows
            || recovered.external_requirement_applications != self.external_requirement_applications
            || recovered.identities != self.identities
        {
            return Err(
                "internal compiler error: recovered provider set is not normalized or is missing a saved field".to_owned(),
            );
        }
        Ok(recovered)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallationReachResolution {
    pub requirement_identity: terminal_psi::TerminalIdentityIndex,
    pub provider_plan_report_identity: u64,
    pub upper_bound: Vec<String>,
    pub resolved_row: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedRequirementSpecialization {
    pub provider_plan_report_identity: u64,
    pub selected_requirement_identity: terminal_psi::TerminalIdentityIndex,
    pub selected_machine_identity: terminal_psi::TerminalIdentityIndex,
    pub requirement_identity: terminal_psi::TerminalIdentityIndex,
    pub machine_identity: terminal_psi::TerminalIdentityIndex,
}

fn identity_text(
    identities: &terminal_psi::TerminalIdentityTable,
    index: terminal_psi::TerminalIdentityIndex,
) -> &str {
    identities.text(index).unwrap_or_default()
}

fn selected_closure_identity_digest(
    plans: &[ProviderPlan],
    plan_digests: &[ProviderPlanDigest],
    installation_reach_resolutions: &[InstallationReachResolution],
    specialized_requirement_rows: &[SelectedRequirementSpecialization],
    external_requirement_applications: &[SelectedExternalRequirementApplication],
    identities: &terminal_psi::TerminalIdentityTable,
) -> SelectedProviderClosureDigest {
    // @Volatile: domain tag and field framing are pinned by `retained_tests::selection_identity_matches_the_published_v6_digest`.
    let mut encoder = DomainDigestEncoder::new(b"omega.selected-provider-closure.blake3.v6\0");
    encoder.len(plans.len());
    for (plan, plan_digest) in plans.iter().zip(plan_digests) {
        encoder.bytes(plan_digest.as_bytes());
        // Equal provider values may have different selecting owners.
        // Bind the retained custody here without changing the ABI plan's
        // semantic identity or its row/report coordinates.
        encoder.bool(plan.provider_declaration.is_some());
        if let Some(owner) = &plan.provider_declaration {
            encoder.string(owner);
        }
        encoder.len(plan.row_numeric_realizations.len());
        let paired_len = plan.rows.len().min(plan.row_numeric_realizations.len());
        let row_order = |left: &crate::plans::ProviderPlanRow,
                         right: &crate::plans::ProviderPlanRow| {
            left.method
                .cmp(&right.method)
                .then_with(|| {
                    plan.identity_text(left.requirement_identity)
                        .cmp(plan.identity_text(right.requirement_identity))
                })
                .then_with(|| {
                    left.requirement_lifetime_partition
                        .cmp(&right.requirement_lifetime_partition)
                })
        };
        if paired_len <= 1
            || plan.rows[..paired_len]
                .is_sorted_by(|left, right| row_order(left, right) != std::cmp::Ordering::Greater)
        {
            for realization in &plan.row_numeric_realizations[..paired_len] {
                encoder.bool(realization.is_some());
                if let Some(realization) = realization {
                    encoder.string(realization);
                }
            }
        } else {
            let mut rows = plan
                .rows
                .iter()
                .zip(&plan.row_numeric_realizations)
                .collect::<Vec<_>>();
            rows.sort_by(|(left, _), (right, _)| row_order(left, right));
            for (_, realization) in rows {
                encoder.bool(realization.is_some());
                if let Some(realization) = realization {
                    encoder.string(realization);
                }
            }
        }
    }
    encoder.len(installation_reach_resolutions.len());
    for resolution in installation_reach_resolutions {
        encoder.string(identity_text(identities, resolution.requirement_identity));
        encoder.u64(resolution.provider_plan_report_identity);
        encoder.strings(&resolution.upper_bound);
        encoder.strings(&resolution.resolved_row);
    }
    encoder.len(specialized_requirement_rows.len());
    for row in specialized_requirement_rows {
        encoder.u64(row.provider_plan_report_identity);
        encoder.string(identity_text(identities, row.selected_requirement_identity));
        encoder.string(identity_text(identities, row.selected_machine_identity));
        encoder.string(identity_text(identities, row.requirement_identity));
        encoder.string(identity_text(identities, row.machine_identity));
    }
    encoder.len(external_requirement_applications.len());
    for row in external_requirement_applications {
        encoder.u64(row.provider_plan_report_identity);
        encoder.bytes(row.provider_plan_digest.as_bytes());
        encoder.string(identity_text(identities, row.selected_requirement_identity));
        encoder.string(identity_text(identities, row.requirement_identity));
    }
    SelectedProviderClosureDigest(encoder.finish())
}

fn selected_plan_fingerprints_report_fingerprint(plan_fingerprints: &[u64]) -> u64 {
    let mut hash = wire::fnv1a::Fnv1a::new();
    hash.u64(plan_fingerprints.len() as u64);
    for &fingerprint in plan_fingerprints {
        hash.u64(fingerprint);
    }
    hash.finish()
}

fn selected_closure_report_fingerprint(
    plan_fingerprints: &[u64],
    resolutions: &[InstallationReachResolution],
    specialization_rows: &[SelectedRequirementSpecialization],
    external_applications: &[SelectedExternalRequirementApplication],
    identities: &terminal_psi::TerminalIdentityTable,
) -> u64 {
    let mut hash = wire::fnv1a::Fnv1a::resume(selected_plan_fingerprints_report_fingerprint(
        plan_fingerprints,
    ));
    for resolution in resolutions {
        hash.bytes(identity_text(identities, resolution.requirement_identity).as_bytes());
        hash.u64(resolution.provider_plan_report_identity);
        hash.u64(resolution.upper_bound.len() as u64);
        for service in &resolution.upper_bound {
            hash.bytes_terminated(service.as_bytes(), 0);
        }
        hash.u64(resolution.resolved_row.len() as u64);
        for service in &resolution.resolved_row {
            hash.bytes_terminated(service.as_bytes(), 0);
        }
    }
    for row in specialization_rows {
        hash.u64(row.provider_plan_report_identity);
        hash.bytes_terminated(
            identity_text(identities, row.selected_requirement_identity).as_bytes(),
            0,
        );
        hash.bytes_terminated(
            identity_text(identities, row.selected_machine_identity).as_bytes(),
            0,
        );
        hash.bytes_terminated(
            identity_text(identities, row.requirement_identity).as_bytes(),
            0,
        );
        hash.bytes_terminated(
            identity_text(identities, row.machine_identity).as_bytes(),
            0,
        );
    }
    for row in external_applications {
        hash.u64(row.provider_plan_report_identity);
        hash.bytes(row.provider_plan_digest.as_bytes());
        hash.bytes_terminated(
            identity_text(identities, row.selected_requirement_identity).as_bytes(),
            0,
        );
        hash.bytes_terminated(
            identity_text(identities, row.requirement_identity).as_bytes(),
            0,
        );
    }
    hash.finish()
}

#[cfg(test)]
mod installation_tests {
    use super::*;

    #[test]
    fn sorted_subset_check_handles_empty_equal_disjoint_and_interleaved_slices() {
        assert!(sorted_is_subset_of::<u64>(&[], &[]));
        assert!(sorted_is_subset_of(&[], &[1u64, 2, 3]));
        assert!(!sorted_is_subset_of(&[1u64], &[]));
        assert!(sorted_is_subset_of(&[1u64, 3, 5], &[1, 2, 3, 4, 5]));
        assert!(sorted_is_subset_of(&[1u64, 2, 3], &[1, 2, 3]));
        assert!(!sorted_is_subset_of(&[1u64, 4, 6], &[1, 2, 3, 4, 5]));
        assert!(!sorted_is_subset_of(&[0u64, 2], &[1, 2, 3]));
        assert!(!sorted_is_subset_of(&[1u64, 2, 3, 4], &[1, 2, 3]));
    }

    #[test]
    fn shared_inherited_receiver_competes_when_calling_promises_agree_and_passes_when_they_differ()
    {
        use crate::plans::{
            BoundaryCallingPlanCommitment, BoundaryCallingPlanPromise, ProviderIdentityTable,
            ProviderPlanRow, ServiceCallingApplication, ServiceCallingPlan, ServiceMethod,
            ServiceReceiverApplication, ServiceSchema, ServiceSurface,
        };
        use semantic_vocabulary::PackageKeyIdentity;
        use std::sync::Arc;

        let make_plan = |root_name: &str, promise_byte: u8, commitment_byte: u8| {
            let mut surface_ids = ProviderIdentityTable::default();
            let root = surface_ids.intern(root_name);
            let parent = surface_ids.intern("Parent");
            let requirement = surface_ids.intern("Parent::ping");
            let package = Some(PackageKeyIdentity::from_digest([7; 32]).unwrap());
            let surface = Arc::new(ServiceSurface {
                trait_name: root,
                trait_package_identity: package,
                receiver_applications: vec![
                    ServiceReceiverApplication {
                        application: root,
                        trait_name: root,
                        trait_package_identity: package,
                        argument_identities: Vec::new(),
                        lifetime_argument_identities: Vec::new(),
                        requirement_identities: vec![requirement],
                    },
                    ServiceReceiverApplication {
                        application: parent,
                        trait_name: parent,
                        trait_package_identity: package,
                        argument_identities: Vec::new(),
                        lifetime_argument_identities: Vec::new(),
                        requirement_identities: vec![requirement],
                    },
                ],
                methods: vec![ServiceMethod {
                    name: "ping".into(),
                    requirement_owner: "Parent".into(),
                    requirement_owner_package_identity: package,
                    requirement_identity: requirement,
                    parameter_count: 0,
                    declared_type_signature: [1; 32],
                    parameter_type_identities: Vec::new(),
                    entry_claims: Vec::new(),
                    has_result: true,
                    result_type_identity: surface_ids.intern("u32"),
                    result_claims: Vec::new(),
                    domain_memberships: Default::default(),
                    service_reach: Vec::new(),
                    synchronous_invocations: Vec::new(),
                    may_suspend: false,
                    may_block: false,
                    admitted_same_stack_bytes: 0,
                    terminates_guarantee: true,
                    termination_premises: Vec::new(),
                    completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                }],
                identities: surface_ids,
            });
            let mut schema = ServiceSchema::from_declaration(surface);
            schema.calling_applications.push(ServiceCallingApplication {
                requirement,
                abi: semantic_vocabulary::CallingAbiIdentity {
                    declaring_application: "Parent".into(),
                    requirement_identity: "Parent::ping".into(),
                    operands: Vec::new(),
                },
                plan: ServiceCallingPlan {
                    report_fingerprint: u64::from(commitment_byte),
                    commitment: BoundaryCallingPlanCommitment::from_digest([commitment_byte; 32]),
                    promise: BoundaryCallingPlanPromise::from_digest([promise_byte; 32]),
                },
            });
            let mut plan_ids = ProviderIdentityTable::default();
            let req_id = plan_ids.intern("Parent::ping");
            let machine_id = plan_ids.intern(&format!("{root_name}Impl::ping"));
            ProviderPlan {
                name: format!("linux_x86_64:{root_name}:{root_name}Impl"),
                provider_type: format!("{root_name}Impl"),
                target: "linux_x86_64".into(),
                schema,
                identities: plan_ids,
                rows: vec![ProviderPlanRow {
                    method: "ping".into(),
                    requirement_identity: req_id,
                    declared_requirement_identity: req_id,
                    calling_signature: None,
                    requirement_lifetime_partition: Vec::new(),
                    admitted_same_stack_bytes: 0,
                    binding: ProviderBinding::CheckedAdapter {
                        machine_identity: machine_id,
                        machine_package_identity: package,
                    },
                }],
                origin_package_identity: package,
                origin_package: "pkg".into(),
                ..ProviderPlan::default()
            }
        };

        // Different calling plan promises on the shared inherited receiver do not compete.
        let first = make_plan("FirstChild", 1, 1);
        let distinct_second = make_plan("SecondChild", 2, 2);
        let selected = SelectedProviderPlanFacts::from_selected_plans(vec![
            first.clone(),
            distinct_second.clone(),
        ])
        .expect("distinct promises compose");
        for (index, plan) in selected.plans().iter().enumerate() {
            assert_eq!(selected.plan_index_of(plan), Some(index));
            assert_eq!(selected.plan_digests()[index], plan.identity_digest());
            assert_eq!(selected.plan_digest_for(plan), plan.identity_digest());
            assert_eq!(
                selected.plan_schema_digests()[index],
                plan.schema_identity_digest()
            );
            assert_eq!(
                selected.schema_digest_for(plan),
                plan.schema_identity_digest()
            );
        }
        // External references fall back cleanly to recomputing the plan digest.
        assert_eq!(selected.plan_index_of(&first), None);
        assert_eq!(selected.plan_digest_for(&first), first.identity_digest());
        assert_eq!(
            selected.schema_digest_for(&distinct_second),
            distinct_second.schema_identity_digest()
        );
        assert_eq!(
            selected.identity_digest(),
            selected_closure_identity_digest(
                selected.plans(),
                &selected
                    .plans()
                    .iter()
                    .map(ProviderPlan::identity_digest)
                    .collect::<Vec<_>>(),
                selected.installation_reach_resolutions(),
                selected.specialized_requirement_rows(),
                selected.external_requirement_applications(),
                selected.identities(),
            )
        );

        // Same calling plan promise from different owner-bound commitments still competes.
        let competing_second = make_plan("SecondChild", 1, 2);
        let error = SelectedProviderPlanFacts::from_selected_plans(vec![first, competing_second])
            .unwrap_err();
        assert!(
            error.contains("compete for a shared inherited receiver"),
            "{error}"
        );
    }

    #[test]
    fn earliest_duplicate_key_index_handles_sorted_adjacent_and_unsorted_inputs() {
        assert_eq!(
            earliest_duplicate_key_index(std::iter::empty::<u64>()),
            None
        );
        assert_eq!(earliest_duplicate_key_index([10u64].into_iter()), None);
        assert_eq!(earliest_duplicate_key_index([10u64, 20].into_iter()), None);
        assert_eq!(
            earliest_duplicate_key_index([10u64, 10].into_iter()),
            Some(1)
        );
        assert_eq!(
            earliest_duplicate_key_index([1u64, 3, 5, 9].into_iter()),
            None
        );
        assert_eq!(
            earliest_duplicate_key_index([1u64, 3, 3, 2, 2].into_iter()),
            Some(2)
        );
        assert_eq!(
            earliest_duplicate_key_index([5u64, 2, 5, 2].into_iter()),
            Some(2)
        );
        assert_eq!(
            earliest_duplicate_key_index([9u64, 4, 1, 4].into_iter()),
            Some(3)
        );
    }
}

#[cfg(test)]
mod retained_tests;
