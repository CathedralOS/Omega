// Public data shape, invariant, member coordinate, and retired identity validation.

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
            .is_some_and(|identity| value.retired_identities.binary_search(&identity).is_ok())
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
                        retired_payload_identities.binary_search(&identity).is_ok()
                    }) {
                        return Err("public variant reuses a retired payload identity");
                    }
                }
            }
        }
    }
    Ok(())
}

fn earliest_duplicate_coordinate<'a>(
    entries: impl ExactSizeIterator<Item = (&'a str, Option<u64>)>,
) -> Option<usize> {
    let len = entries.len();
    let mut names: Vec<(&'a str, usize)> = Vec::with_capacity(len);
    let mut identities: Vec<(u64, usize)> = Vec::new();
    for (index, (name, identity)) in entries.enumerate() {
        names.push((name, index));
        if let Some(id) = identity {
            identities.push((id, index));
        }
    }
    names.sort_unstable();
    let mut earliest: Option<usize> = None;
    for pair in names.windows(2) {
        if pair[0].0 == pair[1].0 {
            let dup = pair[1].1;
            earliest = Some(earliest.map_or(dup, |best| best.min(dup)));
        }
    }
    if identities.len() > 1 {
        identities.sort_unstable();
        for pair in identities.windows(2) {
            if pair[0].0 == pair[1].0 {
                let dup = pair[1].1;
                earliest = Some(earliest.map_or(dup, |best| best.min(dup)));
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
