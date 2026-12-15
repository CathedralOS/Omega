//! Pure cohort-level helper checks shared by provider admission and
//! installation admission without depending on `TerminalModule` or earlier forms.

use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::{MachineId, OperationId};

use crate::{
    AdmittedInstalledInterruptCohort, AdmittedInstalledInterruptEntry,
    AdmittedInstalledInterruptHelper, AdmittedInstalledInterruptScope,
};

pub type OperationSite = (MachineId, OperationId);
pub type HelperAnswer = (StaticInterruptOperation, Result<(), &'static str>);

/// Rows grouped by the operation they belong to, in operation order.
pub struct Rows<T>(Vec<(OperationSite, Vec<T>)>);

impl<T> Rows<T> {
    pub fn new(rows: impl Iterator<Item = (OperationSite, T)>) -> Self {
        let mut rows: Vec<_> = rows.collect();
        if rows.is_empty() {
            return Self(Vec::new());
        }
        if rows.len() > 1 && !rows.is_sorted_by_key(|(operation, _)| *operation) {
            rows.sort_unstable_by_key(|(operation, _)| *operation);
        }
        let mut groups: Vec<(OperationSite, Vec<T>)> = Vec::new();
        for (operation, row) in rows {
            if let Some((_, values)) = groups.last_mut().filter(|(last, _)| *last == operation) {
                values.push(row);
            } else {
                groups.push((operation, vec![row]));
            }
        }
        Self(groups)
    }

    pub fn get(&self, operation: OperationSite) -> &[T] {
        self.0
            .binary_search_by_key(&operation, |(id, _)| *id)
            .map_or(&[], |index| self.0[index].1.as_slice())
    }

    pub fn groups(&self) -> &[(OperationSite, Vec<T>)] {
        &self.0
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
    requirements: Vec<(OperationSite, HelperAnswer)>,
}

impl<'a> PreparedHelperCohort<'a> {
    pub fn new(cohort: &'a AdmittedInstalledInterruptCohort) -> Self {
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
                    *operation,
                    (first.kind(), result.validate_group(helpers, first.kind())),
                ));
            }
        }
        result.requirements = requirements;
        result
    }

    pub fn helper_groups(&self) -> &[(OperationSite, Vec<&'a AdmittedInstalledInterruptHelper>)] {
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
        if helpers.iter().any(|helper| helper.kind() != kind) {
            return Err("interrupt helper association has a changed kind or duplicate root");
        }
        if helpers.len() > 1 {
            let root_key = |helper: &AdmittedInstalledInterruptHelper| {
                (
                    (helper.installation_machine(), helper.installation()),
                    helper.callback_application(),
                )
            };
            let mut unsorted = false;
            for pair in helpers.windows(2) {
                match root_key(pair[0]).cmp(&root_key(pair[1])) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => {
                        return Err(
                            "interrupt helper association has a changed kind or duplicate root",
                        );
                    }
                    std::cmp::Ordering::Greater => {
                        unsorted = true;
                        break;
                    }
                }
            }
            if unsorted {
                let mut roots: Vec<_> = helpers.iter().map(|helper| root_key(helper)).collect();
                roots.sort_unstable();
                if roots.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err(
                        "interrupt helper association has a changed kind or duplicate root",
                    );
                }
            }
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
