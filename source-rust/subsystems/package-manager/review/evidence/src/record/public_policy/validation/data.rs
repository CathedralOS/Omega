// Structural validation for public data shapes, invariants, member coordinates, and retired identities.

use super::{Result, Scope};
use crate::record::PackagePolicyDataShape;
use crate::record::PackageReviewDataField;
use crate::record::PackageReviewDataKind;
use crate::record::PackageReviewDataMember;
use crate::record::package::callable_policy::validation::signature::text;
use crate::record::package::callable_policy::validation::signature::value_type;
use crate::record::validation::contracts;
use crate::record::validation::ordered;
use crate::record::validation::signatures;

pub(super) fn validate(value: &PackagePolicyDataShape) -> Result {
    let scope = Scope {
        domain_subject: true,
        ..super::scope(&value.type_parameters, value.lifetime_parameter_count)
    };
    signatures::parameters(&scope, 0)?;
    if let PackageReviewDataKind::Quotient { carrier, relation } = &value.kind {
        value_type(carrier)?;
        relation.validate_resolved()?;
    }
    if let Some(cleanup) = &value.cleanup {
        cleanup.validate_resolved()?;
    }
    ordered(&value.invariants)?;
    for fact in &value.invariants {
        contracts::fact(fact, &scope, 0)?;
    }
    ordered(&value.retired_identities)?;
    // Up to 8 members we scan linearly to avoid heap allocation; above that we precompute the
    // earliest duplicate index so we still report duplicates in declaration order.
    let first_dup_member = if value.members.len() > 8 {
        earliest_duplicate_coordinate(value.members.iter().map(coordinate))
    } else {
        None
    };
    for (index, member) in value.members.iter().enumerate() {
        let (name, identity) = coordinate(member);
        text(name)?;
        let duplicated = if value.members.len() <= 8 {
            value.members[..index].iter().any(|prior| {
                let (prior_name, prior_identity) = coordinate(prior);
                prior_name == name || (identity.is_some() && prior_identity == identity)
            })
        } else {
            first_dup_member == Some(index)
        };
        if duplicated {
            return Err("public data repeats a live member name or identity");
        }
        if identity
            .is_some_and(|identity| lookup_sorted(&value.retired_identities, &identity).is_some())
        {
            return Err("public data reuses a retired member identity");
        }
        match member {
            PackageReviewDataMember::Field(field) => value_type(&field.type_identity)?,
            PackageReviewDataMember::Variant {
                payload,
                retired_payload_identities,
                ..
            } => {
                ordered(retired_payload_identities)?;
                let first_dup_payload = if payload.len() > 8 {
                    earliest_duplicate_coordinate(
                        payload
                            .iter()
                            .map(|field| (field.name.as_str(), field.identity)),
                    )
                } else {
                    None
                };
                for (index, field) in payload.iter().enumerate() {
                    field_check(field)?;
                    let duplicated = if payload.len() <= 8 {
                        payload[..index].iter().any(|prior| {
                            prior.name == field.name
                                || (field.identity.is_some() && prior.identity == field.identity)
                        })
                    } else {
                        first_dup_payload == Some(index)
                    };
                    if duplicated {
                        return Err("public variant repeats a payload field name or identity");
                    }
                    if field.identity.is_some_and(|identity| {
                        lookup_sorted(retired_payload_identities, &identity).is_some()
                    }) {
                        return Err("public variant reuses a retired payload identity");
                    }
                }
            }
        }
    }
    Ok(())
}

// Endpoint probes short-circuit out-of-range and boundary hits before falling back to binary search.
fn lookup_sorted<T: Ord>(slice: &[T], target: &T) -> Option<usize> {
    let first = slice.first()?;
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search(target)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

// Returns the smallest declaration index that repeats an earlier name or numeric identity.
// We first check strict monotonicity in a single allocation-free pass so canonical inputs return immediately.
fn earliest_duplicate_coordinate<'a>(
    entries: impl ExactSizeIterator<Item = (&'a str, Option<u64>)> + Clone,
) -> Option<usize> {
    let mut names_strictly_ascending = true;
    let mut identities_strictly_ascending = true;
    let mut present_identities = 0usize;
    let mut previous_name: Option<&'a str> = None;
    let mut previous_identity: Option<u64> = None;
    for (name, identity) in entries.clone() {
        if let Some(prior) = previous_name
            && prior >= name
        {
            names_strictly_ascending = false;
        }
        previous_name = Some(name);
        if let Some(current_identity) = identity {
            present_identities += 1;
            if let Some(prior_identity) = previous_identity
                && prior_identity >= current_identity
            {
                identities_strictly_ascending = false;
            }
            previous_identity = Some(current_identity);
        }
    }
    if names_strictly_ascending && identities_strictly_ascending {
        return None;
    }
    let entry_count = entries.len();
    let mut earliest: Option<usize> = None;
    let mut names: Vec<(&'a str, usize)> = if names_strictly_ascending {
        Vec::new()
    } else {
        Vec::with_capacity(entry_count)
    };
    let mut identities: Vec<(u64, usize)> =
        if identities_strictly_ascending || present_identities <= 1 {
            Vec::new()
        } else {
            Vec::with_capacity(present_identities)
        };
    for (entry_index, (name, identity)) in entries.enumerate() {
        if !names_strictly_ascending {
            names.push((name, entry_index));
        }
        if !identities_strictly_ascending
            && present_identities > 1
            && let Some(id) = identity
        {
            identities.push((id, entry_index));
        }
    }
    if names.len() > 1 {
        names.sort_unstable();
        for pair in names.windows(2) {
            if pair[0].0 == pair[1].0 {
                let duplicate_index = pair[1].1;
                earliest = Some(earliest.map_or(duplicate_index, |best| best.min(duplicate_index)));
            }
        }
    }
    if identities.len() > 1 {
        identities.sort_unstable();
        for pair in identities.windows(2) {
            if pair[0].0 == pair[1].0 {
                let duplicate_index = pair[1].1;
                earliest = Some(earliest.map_or(duplicate_index, |best| best.min(duplicate_index)));
            }
        }
    }
    earliest
}

fn coordinate(member: &PackageReviewDataMember) -> (&str, Option<u64>) {
    match member {
        PackageReviewDataMember::Field(value) => (&value.name, value.identity),
        PackageReviewDataMember::Variant { name, identity, .. } => (name, *identity),
    }
}

fn field_check(value: &PackageReviewDataField) -> Result {
    text(&value.name)?;
    value_type(&value.type_identity)
}
