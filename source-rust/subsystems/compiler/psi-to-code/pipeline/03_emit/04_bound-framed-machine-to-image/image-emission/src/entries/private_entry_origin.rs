// Collects, merges, and verifies the admitted callback and installed-interrupt origins of all
// private functions attached to an `ObjectArtifact`, ensuring consistent recipes across bodies
// and rejecting privileged installed execution domains as image roots.

use crate::{
    FunctionFragmentObjectArtifactError as Error, ObjectArtifact, ObjectCompilerPrivateFunction,
};
use function_identity::MachineFunctionIdentity;
use provider_cohorts::AdmittedCallbackEntry;
use runtime_abi::static_interrupts::{InstalledInterruptEntryPlan, InstalledInterruptFrame};

type EntryOrigin<'a> = (
    MachineFunctionIdentity,
    &'a AdmittedCallbackEntry,
    bool,
    Option<InstalledInterruptEntryPlan>,
    Option<&'a installation_conditions::BootstrapEnvironmentAssumption>,
    Option<&'a provider_cohorts::AdmittedInstalledInterruptScope>,
    OriginOwners<'a>,
);

#[derive(Clone, Copy)]
struct OriginOwners<'a> {
    entry: &'a ObjectArtifact,
    plan: Option<&'a ObjectArtifact>,
    assumption: Option<&'a ObjectArtifact>,
    scope: Option<&'a ObjectArtifact>,
}

pub(crate) struct EntryOrigins<'a> {
    entries: Vec<EntryOrigin<'a>>,
}
impl<'a> EntryOrigins<'a> {
    pub(crate) fn new(artifact: &'a ObjectArtifact) -> Result<Self, Error> {
        if artifact.installed_entry_execution().is_some() {
            return Err(Error::Mismatch(
                "an installed private execution domain cannot be an image root",
            ));
        }
        let source = artifact.composition_source.as_deref().unwrap_or(artifact);
        let capacity = cohort_entry_count(source)
            + artifact
                .private_functions
                .iter()
                .map(|private| cohort_entry_count(&private.body))
                .sum::<usize>();
        let mut entries = Vec::with_capacity(capacity);
        collect(source, &mut entries)?;
        for private in artifact.private_functions.iter() {
            collect(&private.body, &mut entries)?;
        }
        if entries.len() <= 1 {
            return Ok(Self { entries });
        }
        if !entries.is_sorted_by_key(|row| row.0.to_bytes()) {
            entries.sort_unstable_by_key(|row| row.0.to_bytes());
        }
        // Merge duplicate `MachineFunctionIdentity` rows in place: compatible optional fields
        // (`plan`, `assumption`, `scope`) unify across bodies, while any disagreement fails closed.
        let mut write = 0usize;
        for read in 0..entries.len() {
            if write > 0 && entries[write - 1].0 == entries[read].0 {
                let (head, tail) = entries.split_at_mut(read);
                let prior = &mut head[write - 1];
                let row = &tail[0];
                if prior.1 != row.1
                    || prior.2 != row.2
                    || matches!((prior.3, row.3), (Some(left), Some(right)) if left != right)
                    || matches!((prior.4, row.4), (Some(left), Some(right)) if left != right)
                    || matches!((prior.5, row.5), (Some(left), Some(right)) if left != right)
                {
                    return Err(Error::PrivateEntryRecipeConflict {
                        identity: row.0,
                        detail: conflicting_recipes(prior, row).into(),
                    });
                }
                if prior.5.is_none() {
                    prior.5 = row.5;
                    prior.6.scope = row.6.scope;
                }
                if prior.4.is_none() {
                    prior.4 = row.4;
                    prior.6.assumption = row.6.assumption;
                }
                if prior.3.is_none() {
                    prior.3 = row.3;
                    prior.6.plan = row.6.plan;
                }
            } else {
                if write != read {
                    entries.swap(write, read);
                }
                write += 1;
            }
        }
        entries.truncate(write);
        Ok(Self { entries })
    }
    pub(crate) fn verify(&self, private: &ObjectCompilerPrivateFunction) -> Result<(), Error> {
        let index = self
            .entries
            .binary_search_by_key(&private.identity.to_bytes(), |row| row.0.to_bytes())
            .map_err(|_| {
                Error::Mismatch("private entry has no original admitted callback recipe")
            })?;
        let (_, entry, installed, plan, assumption, parent_scope, _) = self.entries[index];
        let execution = private.body.installed_entry_execution();
        if installed != execution.is_some()
            || execution.is_some_and(|execution| {
                execution.entry().callback_function != private.identity
                    || execution.entry().entry() != entry
                    || Some(execution.scope()) != parent_scope
                    || execution.scope().bootstrap_assumption() != assumption
                    || execution.scope().operation() != execution.entry().operation
            })
        {
            return Err(Error::Mismatch(
                "private entry changed its retained privileged execution domain",
            ));
        }
        if installed != assumption.is_some() {
            return Err(Error::Mismatch(
                "installed entry lost its parent bootstrap assumption",
            ));
        }
        if private.identity.caller() != entry.psi()
            || private.source_psi != entry.psi()
            || private.body.psi() != entry.psi()
            || private.body.target() != entry.target()
            || private.body.entry() != entry.machine()
            || private.function.machine != entry.machine()
            || private.inbound != *entry.inbound()
            || private.inbound_ordinals != entry.inbound_ordinals()
            || private
                .entry_bridge
                .as_ref()
                .and_then(|bridge| bridge.installed_interrupt())
                != plan
            || installed != plan.is_some()
        {
            return Err(Error::Mismatch(
                "private entry metadata differs from its original admitted callback recipe",
            ));
        }
        Ok(())
    }
}
fn cohort_entry_count(body: &ObjectArtifact) -> usize {
    let facts = body.emission_input.installation_authority();
    facts.native_callbacks().callbacks().len() + facts.installed_interrupts().entries().len()
}

const SMALL_SCOPE_LINEAR_LIMIT: usize = 8;

type ScopeKey = (
    semantic_vocabulary::MachineId,
    semantic_vocabulary::OperationId,
);

// Adaptive unique-key lookup for `(MachineId, OperationId)` scopes: avoids sorting/allocating
// for small tables or single-query callers, and checks `start + 1` to reject duplicate scopes.
enum ScopeLookup<'a, T> {
    SmallLinear(&'a [T]),
    DirectSorted(&'a [T]),
    SortedIndex {
        rows: &'a [T],
        order: Vec<(ScopeKey, usize)>,
    },
}

impl<'a, T> ScopeLookup<'a, T> {
    fn new(rows: &'a [T], query_count: usize, key: fn(&T) -> ScopeKey) -> Self {
        if rows.len() <= SMALL_SCOPE_LINEAR_LIMIT || query_count <= 1 {
            Self::SmallLinear(rows)
        } else if rows.is_sorted_by_key(key) {
            Self::DirectSorted(rows)
        } else {
            let mut order: Vec<(ScopeKey, usize)> = rows
                .iter()
                .enumerate()
                .map(|(index, row)| (key(row), index))
                .collect();
            order.sort_unstable_by_key(|&(row_key, _)| row_key);
            Self::SortedIndex { rows, order }
        }
    }

    fn unique(&self, target: ScopeKey, key: fn(&T) -> ScopeKey) -> Result<Option<&'a T>, Error> {
        let duplicate = || Error::Mismatch("private entry has duplicate installation scopes");
        match self {
            Self::SmallLinear(rows) => {
                let mut matching = rows.iter().filter(|row| key(row) == target);
                let first = matching.next();
                if matching.next().is_some() {
                    return Err(duplicate());
                }
                Ok(first)
            }
            Self::DirectSorted(rows) => {
                let start = rows.partition_point(|row| key(row) < target);
                let Some(first) = rows.get(start) else {
                    return Ok(None);
                };
                if key(first) != target {
                    return Ok(None);
                }
                if rows.get(start + 1).is_some_and(|next| key(next) == target) {
                    return Err(duplicate());
                }
                Ok(Some(first))
            }
            Self::SortedIndex { rows, order } => {
                let start = order.partition_point(|&(row_key, _)| row_key < target);
                let Some(&(found_key, row_index)) = order.get(start) else {
                    return Ok(None);
                };
                if found_key != target {
                    return Ok(None);
                }
                if order
                    .get(start + 1)
                    .is_some_and(|&(next_key, _)| next_key == target)
                {
                    return Err(duplicate());
                }
                Ok(Some(&rows[row_index]))
            }
        }
    }
}

fn scope_key(scope: &provider_cohorts::AdmittedInstalledInterruptScope) -> ScopeKey {
    (scope.machine(), scope.operation())
}

fn collect<'a>(body: &'a ObjectArtifact, entries: &mut Vec<EntryOrigin<'a>>) -> Result<(), Error> {
    let facts = body.emission_input.installation_authority();
    let ordinary = facts.native_callbacks();
    let installed = facts.installed_interrupts();
    if ordinary.psi() != body.psi() || installed.psi() != body.psi() {
        return Err(Error::Mismatch(
            "private entry cohort belongs to another program",
        ));
    }
    for row in ordinary.callbacks() {
        entries.push((
            row.callback_function,
            row.entry(),
            false,
            None,
            None,
            None,
            OriginOwners {
                entry: body,
                plan: None,
                assumption: None,
                scope: None,
            },
        ));
    }
    let scope_lookup = ScopeLookup::new(installed.scopes(), installed.entries().len(), scope_key);
    for row in installed.entries() {
        let scope = scope_lookup.unique((row.machine, row.operation), scope_key)?;
        let scope = if let Some(execution) = body.installed_entry_execution()
            && execution.entry().callback_function == row.callback_function
        {
            if execution.entry() != row
                || execution.scope().operation() != row.operation
                || row.entry().psi() != body.psi()
                || row.entry().target() != body.target()
                || row.entry().machine() != body.entry()
                || scope.is_none()
            {
                return Err(Error::Mismatch(
                    "private handler changed its original installation or admitted entry",
                ));
            }
            execution
                .require_current(installed)
                .map_err(Error::Mismatch)?;
            Some(execution.scope())
        } else {
            scope
        };
        let assumption = scope.and_then(|scope| scope.bootstrap_assumption());
        let plan = if let Some(scope) = scope.filter(|scope| scope.context_anchor().is_some()) {
            let assumption = assumption.ok_or(Error::Mismatch(
                "installation lost its explicit bootstrap environment assumption",
            ))?;
            if assumption.psi != body.psi()
                || assumption.installation != scope.operation()
                || assumption.profile.native_target() != body.target()
            {
                return Err(Error::Mismatch(
                    "installation bootstrap assumption changed program, target or scope",
                ));
            }
            assumption.validate_description().map_err(Error::Mismatch)?;
            for condition in scope.installation_assumptions() {
                condition.validate_description().map_err(Error::Mismatch)?;
                if condition.psi() != body.psi()
                    || condition.installation() != scope.operation()
                    || condition.profile().native_target() != body.target()
                    || condition.entry() != assumption.entry
                {
                    return Err(Error::Mismatch(
                        "installation delivery condition changed its exact parent interval",
                    ));
                }
            }
            if !scope.fatal_entries().is_empty() && scope.interrupt_delivery_assumption().is_none()
            {
                return Err(Error::Mismatch(
                    "fatal private entry lost its installed delivery condition",
                ));
            }
            let anchor = scope.context_anchor().ok_or(Error::Mismatch(
                "installation lost its retained context anchor",
            ))?;
            if anchor.application() != scope.acknowledgement_application()
                || anchor.function().caller() != body.psi()
            {
                return Err(Error::Mismatch(
                    "private entry context anchor changed its program or designated callback",
                ));
            }
            if let Some(ack) = scope.acknowledgement_entries().iter().find(|ack| {
                ack.application() == row.placement.application_index
                    && ack.machine() == row.entry().machine()
            }) {
                if row.placement.application_index == anchor.application()
                    && row.callback_function != anchor.function()
                {
                    return Err(Error::Mismatch(
                        "timer entry changed its anchor provider identity",
                    ));
                }
                Some(InstalledInterruptEntryPlan::new(if ack.has_error_code() {
                    InstalledInterruptFrame::ErrorCode
                } else {
                    InstalledInterruptFrame::NoErrorCode
                }))
            } else {
                let mut matching = scope.fatal_entries().iter().filter(|fatal| {
                    fatal.application() == row.placement.application_index
                        && fatal.machine() == row.entry().machine()
                });
                let (Some(fatal), None) = (matching.next(), matching.next()) else {
                    return Err(Error::Mismatch(
                        "private entry is absent from the admitted fatal roster",
                    ));
                };
                Some(
                    InstalledInterruptEntryPlan::fatal_context(
                        anchor.gate_byte_offset(),
                        fatal.gate_byte_offset(),
                        anchor.table_bytes(),
                    )
                    .ok_or(Error::Mismatch(
                        "fatal entry changed its admitted gate geometry",
                    ))?,
                )
            }
        } else {
            None
        };
        entries.push((
            row.callback_function,
            row.entry(),
            true,
            plan,
            assumption,
            scope.filter(|scope| scope.context_anchor().is_some()),
            OriginOwners {
                entry: body,
                plan: plan.map(|_| body),
                assumption: assumption.map(|_| body),
                scope: scope
                    .filter(|scope| scope.context_anchor().is_some())
                    .map(|_| body),
            },
        ));
    }
    Ok(())
}

fn conflicting_recipes(left: &EntryOrigin<'_>, right: &EntryOrigin<'_>) -> String {
    let mut differences = Vec::new();
    if left.1 != right.1 {
        differences.push(format!(
            "callback entry: left={:?}; right={:?}",
            left.1, right.1
        ));
    }
    if left.2 != right.2 {
        differences.push(format!(
            "installed role: left={}; right={}",
            left.2, right.2
        ));
    }
    if matches!((left.3, right.3), (Some(a), Some(b)) if a != b) {
        differences.push(format!(
            "installed plan: left={:?}; right={:?}",
            left.3, right.3
        ));
    }
    if matches!((left.4, right.4), (Some(a), Some(b)) if a != b) {
        differences.push(format!(
            "bootstrap assumption: left={:?}; right={:?}",
            left.4, right.4
        ));
    }
    if matches!((left.5, right.5), (Some(a), Some(b)) if a != b) {
        differences.push(format!(
            "parent scope: left={:?}; right={:?}",
            left.5, right.5
        ));
    }
    let owner = |body: &ObjectArtifact| {
        format!(
            "root={:?}, psi={:?}, target={:?}, profile={:?}, installed_execution={:?}",
            body.entry(),
            body.psi(),
            body.target(),
            body.profile(),
            body.installed_entry_execution().map(|execution| (
                execution.entry().callback_function,
                execution.scope().operation(),
            )),
        )
    };
    differences.push(format!(
        "merged optional owners: left plan={:?}, assumption={:?}, scope={:?}; right plan={:?}, assumption={:?}, scope={:?}",
        left.6.plan.map(owner), left.6.assumption.map(owner), left.6.scope.map(owner),
        right.6.plan.map(owner), right.6.assumption.map(owner), right.6.scope.map(owner),
    ));
    format!(
        "left source [{}]; right source [{}]; {}",
        owner(left.6.entry),
        owner(right.6.entry),
        differences.join("; "),
    )
}

#[cfg(test)]
mod scope_lookup_tests {
    use super::*;
    use semantic_vocabulary::{MachineId, OperationId};

    fn key(machine: u64, op: u64) -> ScopeKey {
        (
            MachineId::new(machine).expect("nonzero machine"),
            OperationId::new(op).expect("nonzero op"),
        )
    }

    fn row_key(row: &(ScopeKey, u32)) -> ScopeKey {
        row.0
    }

    #[test]
    fn scope_lookup_modes_resolve_unique_missing_and_reject_duplicates() {
        let small = vec![(key(2, 10), 1), (key(1, 5), 2), (key(2, 10), 3)];
        let small_lookup = ScopeLookup::new(&small, 4, row_key);
        assert!(matches!(small_lookup, ScopeLookup::SmallLinear(_)));
        assert_eq!(
            small_lookup.unique(key(1, 5), row_key).unwrap(),
            Some(&small[1])
        );
        assert_eq!(small_lookup.unique(key(9, 9), row_key).unwrap(), None);
        assert!(small_lookup.unique(key(2, 10), row_key).is_err());

        let mut sorted: Vec<(ScopeKey, u32)> = (1u64..=10)
            .map(|id| (key(id, id * 10), id as u32))
            .collect();
        sorted.insert(4, (key(4, 40), 99));
        let direct = ScopeLookup::new(&sorted, 5, row_key);
        assert!(matches!(direct, ScopeLookup::DirectSorted(_)));
        assert_eq!(
            direct.unique(key(1, 10), row_key).unwrap(),
            Some(&sorted[0])
        );
        assert_eq!(
            direct.unique(key(10, 100), row_key).unwrap(),
            Some(&sorted[10])
        );
        assert_eq!(direct.unique(key(5, 99), row_key).unwrap(), None);
        assert!(direct.unique(key(4, 40), row_key).is_err());

        let mut unsorted = sorted.clone();
        unsorted.reverse();
        let indexed = ScopeLookup::new(&unsorted, 5, row_key);
        assert!(matches!(indexed, ScopeLookup::SortedIndex { .. }));
        assert_eq!(
            indexed.unique(key(1, 10), row_key).unwrap(),
            Some(&sorted[0])
        );
        assert_eq!(
            indexed.unique(key(10, 100), row_key).unwrap(),
            Some(&sorted[10])
        );
        assert_eq!(indexed.unique(key(5, 99), row_key).unwrap(), None);
        assert!(indexed.unique(key(4, 40), row_key).is_err());
    }
}
