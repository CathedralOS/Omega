// We serialize `PackageLock` into canonical `omega_lock 4` text while proving
// recoverability against the active `Budget` in a single pass.

use super::super::PackageLockTarget;
use super::super::{
    HistoricalPackagePolicyLimits, PackageLock, PackageLockError as Error,
    PackageLockRecoveryLimits,
};
use super::compilation::read;
use super::{
    HEADER,
    budget::Budget,
    framing::{LOCK, Writer},
};
use crate::lock::PackagePolicyOccurrence;

impl PackageLock {
    pub fn canonical_text(&self) -> Result<String, Error> {
        self.canonical_text_with_limits(PackageLockRecoveryLimits::default())
    }

    pub(crate) fn canonical_text_with_limits(
        &self,
        limits: PackageLockRecoveryLimits,
    ) -> Result<String, Error> {
        let limits = limits.bounded();
        self.validate(limits)?;
        // Decode and immediately drop each serialized child section against
        // `Budget` so we never emit a lockfile that would exceed recovery
        // ceilings when read back.
        let mut budget = Budget::new(limits);
        budget.entries::<PackageLockTarget>(self.targets.len())?;
        let mut writer = Writer::new(&LOCK, limits.maximum_bytes);
        writer.append(HEADER)?;
        writer.row_usize("targets", self.targets.len())?;
        for target in &self.targets {
            writer.row_str("target", target.target().identity().as_str())?;
            let source = target
                .source
                .canonical_text(limits.source_limits())
                .map_err(Error::Source)?;
            drop(budget.source(&source)?);
            writer.section("source", &source)?;
            drop(source);
            writer.row_usize("occurrences", target.occurrences.len())?;
            budget.entries::<PackagePolicyOccurrence>(target.occurrences.len())?;
            let packages = target.source.packages();
            let mut index = 0;
            let mut cached_identity = packages.first().map(|package| package.key().identity());
            for occurrence in &target.occurrences {
                let policy = occurrence.acceptance();
                let context = occurrence.context();
                let expected = policy.package();
                while cached_identity.is_some_and(|identity| identity != expected) {
                    index += 1;
                    cached_identity = packages.get(index).map(|package| package.key().identity());
                }
                if cached_identity.is_none() {
                    return Err(Error::OccurrenceCoverage);
                }
                let execution = context
                    .build_execution_profile()
                    .map(|profile| profile.identity().as_str())
                    .unwrap_or("none");
                writer.row(
                    "occurrence",
                    format_args!(
                        "{index} {} {execution} {}",
                        context.purpose().name(),
                        context.target().identity().as_str()
                    ),
                )?;
                let text = policy.canonical_text()?;
                drop(budget.baseline(&text, policy.package(), policy.target())?);
                writer.section("acceptance", &text)?;
                let compilation = occurrence.compilation();
                let text = super::compilation::write(compilation, policy.package(), context)?;
                drop(read(&text, policy.package(), context, &mut budget)?);
                writer.section("compilation", &text)?;
            }
            let decisions = target
                .decisions
                .canonical_text(&target.source, HistoricalPackagePolicyLimits::default())
                .map_err(Error::Decisions)?;
            drop(budget.decisions(&decisions, &target.source)?);
            writer.section("decisions", &decisions)?;
            writer.append("end_target\n")?;
        }
        writer.append("end\n")?;
        writer.finish()
    }
}
