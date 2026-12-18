// We track the shared aggregate resource budget across lock recovery and
// canonical serialization's recoverability check.

use super::super::{
    HistoricalPackagePolicyDecisions, HistoricalPackagePolicyLimits, PackageLockError as Error,
    PackageLockRecoveryLimits,
};
use super::MAXIMUM_DECISION_BYTES;
use crate::lock::PackagePolicyAcceptance;
use crate::resolution::graph::CanonicalSourceClosureSubject;
use semantic_vocabulary::PackageKeyIdentity;
use target::TargetProfile;

pub(super) struct Budget {
    remaining: PackageLockRecoveryLimits,
}

impl Budget {
    pub(super) fn new(limits: PackageLockRecoveryLimits) -> Self {
        Self { remaining: limits }
    }

    pub(super) fn entries<T>(&mut self, count: usize) -> Result<(), Error> {
        self.owned(
            count
                .checked_mul(std::mem::size_of::<T>())
                .ok_or(Error::AllocationLimitExceeded)?,
        )
    }

    pub(super) fn owned(&mut self, count: usize) -> Result<(), Error> {
        self.remaining.maximum_owned_bytes = self
            .remaining
            .maximum_owned_bytes
            .checked_sub(count)
            .ok_or(Error::AllocationLimitExceeded)?;
        Ok(())
    }

    pub(super) fn elements(&mut self, used: usize) -> Result<(), Error> {
        count(&mut self.remaining.maximum_policy_elements, used)
    }

    pub(super) fn maximum_elements(&self) -> usize {
        self.remaining.maximum_policy_elements
    }

    pub(super) fn native_bindings(
        &mut self,
        bytes: &[u8],
    ) -> Result<Vec<build_model::receipts::NativeBindingMaterialization>, Error> {
        let mut limits = record_storage::RecordLimits {
            bytes: bytes.len(),
            allocation: self.remaining.maximum_owned_bytes,
            elements: self.remaining.maximum_policy_elements,
            ..Default::default()
        };
        let values = record_storage::decode_with_budget(bytes, &mut limits)
            .map_err(|error| Error::NativeBindings(error.to_string()))?;
        self.remaining.maximum_owned_bytes = limits.allocation;
        self.remaining.maximum_policy_elements = limits.elements;
        Ok(values)
    }

    pub(super) fn source(&mut self, text: &str) -> Result<CanonicalSourceClosureSubject, Error> {
        let (source, usage) = CanonicalSourceClosureSubject::recover_text_with_usage(
            text,
            self.remaining.source_limits(),
            self.remaining.maximum_owned_bytes,
        )
        .map_err(Error::Source)?;
        self.owned(usage.owned_bytes())?;
        count(&mut self.remaining.maximum_packages, usage.packages())?;
        count(
            &mut self.remaining.maximum_dependency_requests,
            usage.authored_dependency_requests(),
        )?;
        count(
            &mut self.remaining.maximum_dependency_requests,
            usage.dependency_requests(),
        )?;
        Ok(source)
    }

    pub(super) fn baseline(
        &mut self,
        text: &str,
        package: PackageKeyIdentity,
        target: TargetProfile,
    ) -> Result<PackagePolicyAcceptance, Error> {
        let (baseline, owned) = super::acceptance::read(
            text,
            package,
            target,
            self.remaining.maximum_policy_elements,
            self.remaining.maximum_owned_bytes,
        )?;
        self.owned(owned)?;
        count(
            &mut self.remaining.maximum_policy_elements,
            baseline.rows().len(),
        )?;
        Ok(baseline)
    }

    pub(super) fn decisions(
        &mut self,
        text: &str,
        source: &CanonicalSourceClosureSubject,
    ) -> Result<HistoricalPackagePolicyDecisions, Error> {
        let (decisions, usage) = HistoricalPackagePolicyDecisions::recover_text_with_usage(
            text,
            source,
            HistoricalPackagePolicyLimits::new(
                MAXIMUM_DECISION_BYTES,
                self.remaining.maximum_decisions,
            ),
            self.remaining.maximum_owned_bytes,
        )
        .map_err(Error::Decisions)?;
        self.owned(usage.owned_bytes())?;
        count(&mut self.remaining.maximum_decisions, usage.decisions())?;
        Ok(decisions)
    }
}

fn count(remaining: &mut usize, used: usize) -> Result<(), Error> {
    *remaining = remaining
        .checked_sub(used)
        .ok_or(Error::CountLimitExceeded)?;
    Ok(())
}
