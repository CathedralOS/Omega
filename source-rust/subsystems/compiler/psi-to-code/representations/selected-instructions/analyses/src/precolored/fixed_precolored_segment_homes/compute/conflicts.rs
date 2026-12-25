// Builds sorted domain-interference tables and physical register-footprint
// conflict indices for a function's home domains.

use register_model::{RegisterView, RegisterViewId, ValidatedPhysicalRegisterModel};

use crate::FixedPrecoloredSegmentHomeError;
use register_homes::FixedPrecoloredHomeDomainId;
use selected_instructions::{FunctionLiveRanges, VirtualInterference, VirtualInterferences};

use super::super::domains::Domain;
use crate::work_accounting::Work;

type DomainPair = (FixedPrecoloredHomeDomainId, FixedPrecoloredHomeDomainId);
type ViewConflict = (
    FixedPrecoloredHomeDomainId,
    RegisterViewId,
    FixedPrecoloredHomeDomainId,
    RegisterViewId,
);

pub(super) struct Conflicts {
    constrained: Vec<DomainPair>, // Sorted canonical `(low, high)` interfering domain pairs.
    views: Vec<ViewConflict>, // Sorted canonical tuples where two interfering domains' candidate views overlap in physical footprint.
    conflicting_keys: Vec<(DomainView, u32, u32)>, // Sorted CSR index `(key, start, end)` into `conflicting_vals`.
    conflicting_vals: Vec<DomainView>, // Flat adjacency list of `(neighbor_domain, conflicting_view)` entries.
}

type DomainView = (FixedPrecoloredHomeDomainId, RegisterViewId);

impl Conflicts {
    pub(super) fn domains(
        &self,
        left: FixedPrecoloredHomeDomainId,
        right: FixedPrecoloredHomeDomainId,
    ) -> bool {
        self.constrained
            .binary_search(&ordered_domains(left, right))
            .is_ok()
    }

    pub(super) fn views(
        &self,
        left_domain: FixedPrecoloredHomeDomainId,
        left_view: RegisterViewId,
        right_domain: FixedPrecoloredHomeDomainId,
        right_view: RegisterViewId,
    ) -> bool {
        self.views
            .binary_search(&ordered_views(
                left_domain,
                left_view,
                right_domain,
                right_view,
            ))
            .is_ok()
    }

    pub(super) fn conflicting(
        &self,
        domain: FixedPrecoloredHomeDomainId,
        view: RegisterViewId,
    ) -> &[DomainView] {
        match self
            .conflicting_keys
            .binary_search_by_key(&(domain, view), |&(key, _, _)| key)
        {
            Ok(entry_position) => {
                let (_, start, end) = self.conflicting_keys[entry_position];
                &self.conflicting_vals[start as usize..end as usize]
            }
            Err(_) => &[],
        }
    }
}

pub(super) fn build(
    function: usize,
    domains: &[Domain],
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    work: &mut Work,
) -> Result<Conflicts, FixedPrecoloredSegmentHomeError> {
    let mut constrained = Vec::new();
    let mut views = Vec::new();
    let mut conflicting_pairs = Vec::<(DomainView, DomainView)>::new();
    for left_index in 0..domains.len() {
        for right_index in left_index + 1..domains.len() {
            work.validation_steps(1)?;
            work.iterations(1)?;
            let left = &domains[left_index];
            let right = &domains[right_index];
            if left.virtual_register == right.virtual_register
                || !live_overlap(left, right)
                || !registers_interfere(left, right, &ranges.interference)
            {
                continue;
            }
            constrained.push(ordered_domains(left.id, right.id));
            for &left_candidate in &left.candidates {
                let left_view = checked_view(function, left, left_candidate, physical)?;
                for &right_candidate in &right.candidates {
                    work.candidates(1)?;
                    work.validation_steps(1)?;
                    let right_view = checked_view(function, right, right_candidate, physical)?;
                    if left_view.footprints_overlap(right_view) {
                        views.push(ordered_views(
                            left.id,
                            left_candidate,
                            right.id,
                            right_candidate,
                        ));
                        conflicting_pairs
                            .push(((left.id, left_candidate), (right.id, right_candidate)));
                        conflicting_pairs
                            .push(((right.id, right_candidate), (left.id, left_candidate)));
                    }
                }
            }
        }
    }
    if constrained.len() > 1 {
        constrained.sort_unstable();
        constrained.dedup();
    }
    if views.len() > 1 {
        views.sort_unstable();
        views.dedup();
    }
    let mut conflicting_keys = Vec::new();
    let mut conflicting_vals = Vec::with_capacity(conflicting_pairs.len());
    if !conflicting_pairs.is_empty() {
        conflicting_pairs.sort_by_key(|&(key, _)| key);
        let mut start = 0usize;
        while start < conflicting_pairs.len() {
            let key = conflicting_pairs[start].0;
            let val_start = conflicting_vals.len() as u32;
            while start < conflicting_pairs.len() && conflicting_pairs[start].0 == key {
                conflicting_vals.push(conflicting_pairs[start].1);
                start += 1;
            }
            conflicting_keys.push((key, val_start, conflicting_vals.len() as u32));
        }
    }
    Ok(Conflicts {
        constrained,
        views,
        conflicting_keys,
        conflicting_vals,
    })
}

fn live_overlap(left: &Domain, right: &Domain) -> bool {
    left.segments.iter().any(|left| {
        right.segments.iter().any(|right| {
            left.block == right.block && left.start < right.end && right.start < left.end
        })
    })
}

fn registers_interfere(left: &Domain, right: &Domain, interference: &VirtualInterferences) -> bool {
    if left.virtual_register == right.virtual_register {
        return false;
    }
    let (lower, higher) = if left.virtual_register < right.virtual_register {
        (left.virtual_register, right.virtual_register)
    } else {
        (right.virtual_register, left.virtual_register)
    };
    interference
        .binary_search(&VirtualInterference { lower, higher })
        .is_ok()
}

#[inline]
fn checked_view<'a>(
    function: usize,
    domain: &Domain,
    candidate: RegisterViewId,
    physical: &'a ValidatedPhysicalRegisterModel,
) -> Result<&'a RegisterView, FixedPrecoloredSegmentHomeError> {
    physical
        .model()
        .view(candidate)
        .filter(|view| view.class == domain.class)
        .ok_or(FixedPrecoloredSegmentHomeError::UnknownOrIncompatibleView {
            function,
            register: domain.virtual_register.0,
            view: candidate.0,
        })
}

fn ordered_domains(
    left: FixedPrecoloredHomeDomainId,
    right: FixedPrecoloredHomeDomainId,
) -> DomainPair {
    if left < right {
        (left, right)
    } else {
        (right, left)
    }
}

fn ordered_views(
    left_domain: FixedPrecoloredHomeDomainId,
    left_view: RegisterViewId,
    right_domain: FixedPrecoloredHomeDomainId,
    right_view: RegisterViewId,
) -> ViewConflict {
    if left_domain < right_domain {
        (left_domain, left_view, right_domain, right_view)
    } else {
        (right_domain, right_view, left_domain, left_view)
    }
}
