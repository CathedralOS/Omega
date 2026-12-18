// We recover `PackageLock` from bounded `omega_lock 4` text for both review and
// compilation.

use super::super::{
    PackageLock, PackageLockError as Error, PackageLockRecoveryLimits, PackageLockTarget,
};
use super::{
    HEADER, MAXIMUM_DECISION_BYTES, MAXIMUM_POLICY_TEXT_BYTES, MAXIMUM_SOURCE_BYTES,
    budget::Budget,
    framing::{LOCK, Reader},
};
use crate::declarations::dependencies::DependencyPurpose;
use crate::lock::{PackageCheckedContext, PackagePolicyOccurrence};
use semantic_vocabulary::PackageKeyIdentity;
use target::TargetProfile;

impl PackageLock {
    pub fn recover_text(text: &str, limits: PackageLockRecoveryLimits) -> Result<Self, Error> {
        let limits = limits.bounded();
        if text.len() > limits.maximum_bytes {
            return Err(Error::ByteLimitExceeded);
        }
        let body = text.strip_prefix(HEADER).ok_or(Error::UnsupportedVersion)?;
        let mut reader = Reader::new(&LOCK, body);
        let count = reader.count("targets", limits.maximum_targets)?;
        if count == 0 {
            return Err(Error::EmptyTargets);
        }
        if count > body.len() / "target \nsource 0\noccurrences 0\ndecisions 0\nend_target\n".len()
        {
            return Err(Error::InvalidFraming);
        }
        let mut budget = Budget::new(limits);
        budget.entries::<PackageLockTarget>(count)?;
        let mut targets = Vec::<PackageLockTarget>::new();
        crate::reserve!(targets, count, Error);
        for _ in 0..count {
            let profile = profile_from_text(reader.field("target")?)?;
            if targets.last().is_some_and(|last| {
                last.target().identity().as_str() >= profile.identity().as_str()
            }) {
                return Err(Error::TargetOrder);
            }
            let source = budget.source(reader.section("source", MAXIMUM_SOURCE_BYTES)?)?;
            if source.target_profile() != profile {
                return Err(Error::TargetMismatch);
            }
            if targets
                .first()
                .is_some_and(|first| !first.source.same_source_graph(&source))
            {
                return Err(Error::SourceGraphMismatch);
            }
            let maximum = source
                .packages()
                .len()
                .checked_mul(DependencyPurpose::ALL.len())
                .ok_or(Error::CountLimitExceeded)?;
            let count = reader.count("occurrences", maximum)?;
            budget.entries::<PackagePolicyOccurrence>(count)?;
            let mut occurrences = Vec::new();
            crate::reserve!(occurrences, count, Error);
            // Occurrences for the same package are adjacent (`Product` then
            // `Build`), so caching the last `(index, identity)` avoids
            // recomputing `package.key().identity()` on the second occurrence.
            let mut previous_package_identity: Option<(usize, PackageKeyIdentity)> = None;
            for _ in 0..count {
                let row = reader.field("occurrence")?;
                let mut fields = row.split(' ');
                let index = parse_canonical_usize(fields.next().ok_or(Error::InvalidFraming)?)
                    .ok_or(Error::InvalidFraming)?;
                let package = source
                    .packages()
                    .get(index)
                    .ok_or(Error::OccurrenceCoverage)?;
                let purpose_name = fields.next().ok_or(Error::InvalidFraming)?;
                let purpose = DependencyPurpose::ALL
                    .into_iter()
                    .find(|purpose| purpose.name() == purpose_name)
                    .ok_or(Error::InvalidFraming)?;
                let execution = fields.next().ok_or(Error::InvalidFraming)?;
                let execution = if execution == "none" {
                    None
                } else {
                    Some(profile_from_text(execution)?)
                };
                let checked_target =
                    profile_from_text(fields.next().ok_or(Error::InvalidFraming)?)?;
                if fields.next().is_some() {
                    return Err(Error::InvalidFraming);
                }
                let package_identity = match previous_package_identity {
                    Some((previous_index, identity)) if previous_index == index => identity,
                    _ => {
                        let identity = package.key().identity();
                        previous_package_identity = Some((index, identity));
                        identity
                    }
                };
                let acceptance = budget.baseline(
                    reader.section("acceptance", MAXIMUM_POLICY_TEXT_BYTES)?,
                    package_identity,
                    checked_target,
                )?;
                let context = PackageCheckedContext::new(purpose, checked_target, execution);
                let compilation = super::compilation::read(
                    reader.section("compilation", MAXIMUM_POLICY_TEXT_BYTES)?,
                    package_identity,
                    context,
                    &mut budget,
                )?;
                occurrences.push(PackagePolicyOccurrence {
                    acceptance,
                    context,
                    compilation,
                });
            }
            let decisions = budget.decisions(
                reader.section("decisions", MAXIMUM_DECISION_BYTES)?,
                &source,
            )?;
            reader.expect("end_target")?;
            let target = PackageLockTarget::from_occurrences(source, occurrences, decisions)?;
            targets.push(target);
        }
        reader.expect("end")?;
        reader.finish()?;
        let value = Self { targets };
        value.validate_aggregate_limits(limits)?;
        Ok(value)
    }
}

fn parse_canonical_usize(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    if bytes.is_empty() || bytes.len() > 20 || (bytes.len() > 1 && bytes[0] == b'0') {
        return None;
    }
    let mut value = 0usize;
    for &byte in bytes {
        if !byte.is_ascii_digit() {
            return None;
        }
        value = value.checked_mul(10)?.checked_add((byte - b'0') as usize)?;
    }
    Some(value)
}

fn profile_from_text(value: &str) -> Result<TargetProfile, Error> {
    TargetProfile::ALL
        .into_iter()
        .find(|profile| profile.identity().as_str() == value)
        .ok_or(Error::TargetMismatch)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_lock_without_accepted_compilation_inputs_cannot_be_a_review_baseline() {
        assert!(matches!(
            PackageLock::recover_text("omega_lock 3\n", PackageLockRecoveryLimits::default()),
            Err(Error::UnsupportedVersion)
        ));
    }
}
