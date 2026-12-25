// Pure CSR-indexed helper cohort lookups (`Rows`, `Associations`,
// `PreparedHelperCohort`) shared by provider admission and installation admission.

use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::{MachineId, OperationId};

use crate::{
    AdmittedInstalledInterruptCohort, AdmittedInstalledInterruptEntry,
    AdmittedInstalledInterruptHelper, AdmittedInstalledInterruptScope,
};

pub type OperationSite = (MachineId, OperationId);
pub type HelperAnswer = (StaticInterruptOperation, Result<(), &'static str>);

/// Rows grouped by the operation they belong to, in operation order.
/// Stored as a flat two-vector CSR (`groups` indexes contiguous spans in
/// `values`), eliminating per-operation heap `Vec` allocations.
pub struct Rows<T> {
    groups: Vec<(OperationSite, usize, usize)>, // Sorted by `OperationSite`; each tuple is `(site, start, end)` into `values`.
    values: Vec<T>,
}

impl<T> Rows<T> {
    pub fn new(rows: impl Iterator<Item = (OperationSite, T)>) -> Self {
        let mut rows: Vec<_> = rows.collect();
        match rows.len() {
            0 => {
                return Self {
                    groups: Vec::new(),
                    values: Vec::new(),
                };
            }
            1 => {
                let (operation, row) = rows.pop().expect("single row");
                return Self {
                    groups: vec![(operation, 0, 1)],
                    values: vec![row],
                };
            }
            _ => {}
        }
        if !rows.is_sorted_by_key(|(operation, _)| *operation) {
            rows.sort_unstable_by_key(|(operation, _)| *operation);
        }
        let mut groups: Vec<(OperationSite, usize, usize)> = Vec::new();
        let mut values: Vec<T> = Vec::with_capacity(rows.len());
        for (operation, row) in rows {
            let index = values.len();
            values.push(row);
            if let Some((_, _, end)) = groups.last_mut().filter(|(last, _, _)| *last == operation) {
                *end = index + 1;
            } else {
                groups.push((operation, index, index + 1));
            }
        }
        Self { groups, values }
    }

    pub fn get(&self, operation: OperationSite) -> &[T] {
        self.groups
            .binary_search_by_key(&operation, |&(id, _, _)| id)
            .map_or(&[], |index| {
                let (_, start, end) = self.groups[index];
                &self.values[start..end]
            })
    }

    pub fn groups(&self) -> impl ExactSizeIterator<Item = (OperationSite, &[T])> {
        self.groups
            .iter()
            .map(|&(operation, start, end)| (operation, &self.values[start..end]))
    }
}

pub struct Associations<T>(Vec<((OperationSite, u32), T)>);

impl<T> Associations<T> {
    pub fn new(rows: impl Iterator<Item = ((OperationSite, u32), T)>) -> Self {
        let mut rows: Vec<_> = rows.collect();
        if rows.len() > 1 && !rows.is_sorted_by_key(|(key, _)| *key) {
            rows.sort_unstable_by_key(|(key, _)| *key);
        }
        Self(rows)
    }

    pub fn unique(&self, installation: OperationSite, application: u32) -> Option<&T> {
        let key = (installation, application);
        let index = self.0.partition_point(|(candidate, _)| *candidate < key);
        let (actual, value) = self.0.get(index)?;
        if *actual != key || self.0.get(index + 1).is_some_and(|(next, _)| *next == key) {
            return None;
        }
        Some(value)
    }
}

pub struct PreparedHelperCohort<'a> {
    helpers: Rows<&'a AdmittedInstalledInterruptHelper>,
    scopes: Rows<&'a AdmittedInstalledInterruptScope>,
    entries: Associations<&'a AdmittedInstalledInterruptEntry>,
    requirements: Vec<(OperationSite, HelperAnswer)>, // Sorted by `OperationSite` (same order as `helpers.groups`); binary-searched by `require_answer`.
}

const ROOT_LINEAR_DEDUP_LIMIT: usize = 16;

#[inline]
fn helper_root_key(helper: &AdmittedInstalledInterruptHelper) -> (OperationSite, u32) {
    (
        (helper.installation_machine(), helper.installation()),
        helper.callback_application(),
    )
}

// Single pass verifies every helper shares `kind` and detects already-sorted
// unique roots without allocating; falls back to pairwise scan up to 16
// helpers and sort-and-scan above that.
fn check_group_kinds_and_unique_roots(
    helpers: &[&AdmittedInstalledInterruptHelper],
    kind: StaticInterruptOperation,
) -> bool {
    let mut unsorted = false;
    let mut previous_key: Option<(OperationSite, u32)> = None;
    for helper in helpers {
        if helper.kind() != kind {
            return false;
        }
        let key = helper_root_key(helper);
        if let Some(prev) = previous_key {
            match prev.cmp(&key) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => return false,
                std::cmp::Ordering::Greater => unsorted = true,
            }
        }
        previous_key = Some(key);
    }
    if !unsorted {
        return true;
    }
    if helpers.len() <= ROOT_LINEAR_DEDUP_LIMIT {
        for (helper_index, left) in helpers.iter().enumerate() {
            let left_key = helper_root_key(left);
            for right in &helpers[helper_index + 1..] {
                if helper_root_key(right) == left_key {
                    return false;
                }
            }
        }
        return true;
    }
    let mut roots: Vec<_> = helpers
        .iter()
        .map(|helper| helper_root_key(helper))
        .collect();
    roots.sort_unstable();
    !roots.windows(2).any(|pair| pair[0] == pair[1])
}

impl<'a> PreparedHelperCohort<'a> {
    pub fn new(cohort: &'a AdmittedInstalledInterruptCohort) -> Self {
        if cohort.helpers().is_empty() {
            return Self {
                helpers: Rows {
                    groups: Vec::new(),
                    values: Vec::new(),
                },
                scopes: Rows {
                    groups: Vec::new(),
                    values: Vec::new(),
                },
                entries: Associations(Vec::new()),
                requirements: Vec::new(),
            };
        }
        let mut result = Self {
            helpers: Rows::new(
                cohort
                    .helpers()
                    .iter()
                    .map(|row| ((row.machine(), row.operation()), row)),
            ),
            scopes: Rows::new(
                cohort
                    .scopes()
                    .iter()
                    .map(|row| ((row.machine(), row.operation()), row)),
            ),
            entries: Associations::new(cohort.entries().iter().map(|row| {
                (
                    (
                        (row.machine, row.operation),
                        row.placement.application_index,
                    ),
                    row,
                )
            })),
            requirements: Vec::new(),
        };
        let mut requirements = Vec::with_capacity(result.helpers.groups().len());
        for (operation, helpers) in result.helpers.groups() {
            if let Some(first) = helpers.first() {
                requirements.push((
                    operation,
                    (first.kind(), result.validate_group(helpers, first.kind())),
                ));
            }
        }
        result.requirements = requirements;
        result
    }

    pub fn helper_groups(
        &self,
    ) -> impl ExactSizeIterator<Item = (OperationSite, &[&'a AdmittedInstalledInterruptHelper])>
    {
        self.helpers.groups()
    }

    pub fn scope(
        &self,
        helper: &AdmittedInstalledInterruptHelper,
    ) -> Result<&'a AdmittedInstalledInterruptScope, &'static str> {
        let [scope] = self
            .scopes
            .get((helper.installation_machine(), helper.installation()))
        else {
            return Err("interrupt helper does not have exactly one admitted Scope");
        };
        if !scope.is_acknowledgement_application(helper.callback_application()) {
            return Err("interrupt helper token belongs to another acknowledgement entry");
        }
        Ok(scope)
    }

    pub fn entry(
        &self,
        helper: &AdmittedInstalledInterruptHelper,
    ) -> Result<&'a AdmittedInstalledInterruptEntry, &'static str> {
        self.entries
            .unique(
                (helper.installation_machine(), helper.installation()),
                helper.callback_application(),
            )
            .copied()
            .ok_or("interrupt helper does not have exactly one admitted native entry")
    }

    pub fn require(
        &self,
        operation: OperationSite,
        kind: StaticInterruptOperation,
    ) -> Result<(), &'static str> {
        require_answer(&self.requirements, operation, kind)
    }

    fn validate_group(
        &self,
        helpers: &[&AdmittedInstalledInterruptHelper],
        kind: StaticInterruptOperation,
    ) -> Result<(), &'static str> {
        if kind == StaticInterruptOperation::Install {
            return Err("an installation operation is not an arrival token helper");
        }
        if helpers.is_empty() {
            return Err("interrupt helper has no admitted installation association");
        }
        if !check_group_kinds_and_unique_roots(helpers, kind) {
            return Err("interrupt helper association has a changed kind or duplicate root");
        }
        for helper in helpers {
            self.scope(helper)?;
            self.entry(helper)?;
        }
        Ok(())
    }
}

pub fn require_answer(
    answers: &[(OperationSite, HelperAnswer)],
    operation: OperationSite,
    kind: StaticInterruptOperation,
) -> Result<(), &'static str> {
    if kind == StaticInterruptOperation::Install {
        return Err("an installation operation is not an arrival token helper");
    }
    let index = answers
        .binary_search_by_key(&operation, |(id, _)| *id)
        .map_err(|_| "interrupt helper has no admitted installation association")?;
    let (expected, answer) = &answers[index].1;
    if kind != *expected {
        return Err("interrupt helper association has a changed kind or duplicate root");
    }
    *answer
}

/// The entry and scope checks for each admitted helper, in operation order.
pub fn checked_helpers(
    cohort: &AdmittedInstalledInterruptCohort,
) -> Vec<bound_installations::BoundInterruptHelper> {
    if cohort.helpers().is_empty() {
        return Vec::new();
    }
    PreparedHelperCohort::new(cohort)
        .requirements
        .into_iter()
        .map(
            |(operation, (kind, answer))| bound_installations::BoundInterruptHelper {
                machine: operation.0,
                operation: operation.1,
                kind,
                refusal: answer.err(),
            },
        )
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn site(machine: u64, op: u64) -> OperationSite {
        (
            MachineId::new(machine).unwrap(),
            OperationId::new(op).unwrap(),
        )
    }

    #[test]
    fn flat_csr_rows_groups_unsorted_sites_and_preserves_exact_order() {
        let empty: Rows<u32> = Rows::new(std::iter::empty());
        assert_eq!(empty.groups().len(), 0);
        assert!(empty.get(site(1, 1)).is_empty());

        let rows = Rows::new(
            [
                (site(2, 10), 200u32),
                (site(1, 5), 100),
                (site(2, 10), 201),
                (site(1, 2), 50),
                (site(1, 5), 101),
            ]
            .into_iter(),
        );
        assert_eq!(rows.groups().len(), 3);
        assert_eq!(rows.get(site(1, 2)), &[50]);
        assert_eq!(rows.get(site(1, 5)).len(), 2);
        assert_eq!(rows.get(site(2, 10)).len(), 2);
        assert!(rows.get(site(9, 9)).is_empty());

        let keys: Vec<OperationSite> = rows.groups().map(|(op, _)| op).collect();
        assert_eq!(keys, vec![site(1, 2), site(1, 5), site(2, 10)]);
    }

    #[test]
    fn associations_unique_refuses_duplicates_and_absent_keys() {
        let assoc = Associations::new(
            [
                ((site(2, 20), 1), 99u32),
                ((site(1, 10), 0), 42),
                ((site(2, 20), 1), 100),
            ]
            .into_iter(),
        );
        assert_eq!(assoc.unique(site(1, 10), 0), Some(&42));
        assert_eq!(assoc.unique(site(2, 20), 1), None);
        assert_eq!(assoc.unique(site(3, 30), 0), None);
    }

    #[test]
    fn group_kind_and_root_check_handles_sorted_small_and_large_unsorted() {
        let single = Rows::new([(site(7, 9), 123u32)].into_iter());
        assert_eq!(single.groups().len(), 1);
        assert_eq!(single.get(site(7, 9)), &[123]);

        let make_helper = |app: u32, kind: StaticInterruptOperation| {
            AdmittedInstalledInterruptHelper::issue(
                crate::issuer::PROVIDER_COHORT_ISSUER,
                MachineId::new(1).unwrap(),
                OperationId::new(10).unwrap(),
                MachineId::new(2).unwrap(),
                app,
                OperationId::new(20).unwrap(),
                kind,
            )
        };
        let kind = StaticInterruptOperation::Context;
        let sorted: Vec<_> = (1u32..=48).map(|app| make_helper(app, kind)).collect();
        let sorted_refs: Vec<_> = sorted.iter().collect();
        assert!(check_group_kinds_and_unique_roots(&sorted_refs, kind));

        let mut reversed = sorted.clone();
        reversed.reverse();
        let reversed_refs: Vec<_> = reversed.iter().collect();
        assert!(check_group_kinds_and_unique_roots(&reversed_refs, kind));

        let small_unsorted_refs: Vec<_> = reversed.iter().take(12).collect();
        assert!(check_group_kinds_and_unique_roots(
            &small_unsorted_refs,
            kind
        ));

        let mut dup_large = reversed.clone();
        dup_large[30] = make_helper(dup_large[5].callback_application(), kind);
        let dup_large_refs: Vec<_> = dup_large.iter().collect();
        assert!(!check_group_kinds_and_unique_roots(&dup_large_refs, kind));

        let mut bad_kind = sorted.clone();
        bad_kind[20] = make_helper(21, StaticInterruptOperation::ArrivalFrame);
        let bad_kind_refs: Vec<_> = bad_kind.iter().collect();
        assert!(!check_group_kinds_and_unique_roots(&bad_kind_refs, kind));
    }
}
