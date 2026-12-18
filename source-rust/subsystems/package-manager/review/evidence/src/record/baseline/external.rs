// Validates one-to-one correspondence between external executable supplies and their saved callable surfaces.

use crate::record::PackagePolicyBaseline;
use crate::record::PackagePolicyCallableRole;
use crate::record::PackagePolicyExternalRequirement;
use crate::record::PackageReviewCallableSupply;

impl PackagePolicyBaseline {
    pub(super) fn validate_external_associations(&self) -> Result<(), &'static str> {
        // Full-row ordering alone would permit two different bindings for the same callable coordinate; reject adjacent duplicates.
        if self
            .external_supplies
            .windows(2)
            .any(|pair| pair[0].callable() == pair[1].callable())
        {
            return Err("internal compiler error: external policy repeats a callable ID");
        }
        for supply in &self.external_supplies {
            supply.validate_canonical_structure()?;
            let callable = self
                .find_callable(supply.callable())
                .ok_or("external policy has no exact retained callable")?;
            if callable.supply != PackageReviewCallableSupply::ExternalRealization
                || !matches!(
                    callable.role,
                    PackagePolicyCallableRole::Public | PackagePolicyCallableRole::PrivateExternal
                )
            {
                return Err("external policy has no public or private external callable surface");
            }
            if callable.target_context() != supply.target_context() {
                return Err(
                    "internal compiler error: external policy target context does not match its saved callable",
                );
            }
            let signature = supply.signature();
            if signature.lifetime_parameter_count() != callable.lifetime_parameter_count
                || signature.static_parameters() != callable.type_parameters
                || signature.conformance_bounds() != callable.conformance_bounds
                || signature.return_type() != callable.return_type.as_ref()
                || signature.parameters().len() != callable.parameters.len()
                || signature.parameters().iter().zip(&callable.parameters).any(
                    |(external, formal)| {
                        external.type_identity() != &formal.type_identity
                            || external.is_const() != formal.is_const
                            || external.is_mutable() != formal.is_mutable
                    },
                )
            {
                return Err(
                    "internal compiler error: external policy signature does not match its saved callable",
                );
            }
            match supply.requirement() {
                PackagePolicyExternalRequirement::Trait(required)
                    if callable.conformances.as_slice() == std::slice::from_ref(required)
                        && callable.operator_realizations.is_empty() => {}
                PackagePolicyExternalRequirement::Operator { coordinate, alias }
                    if callable.conformances.is_empty()
                        && callable.operator_realizations.len() == 1
                        && callable.operator_realizations[0].coordinate() == coordinate
                        && callable.operator_realizations[0].alias() == alias.as_deref() => {}
                PackagePolicyExternalRequirement::TopLevelRequirement { .. }
                    if callable.conformances.is_empty()
                        && callable.operator_realizations.is_empty() => {}
                PackagePolicyExternalRequirement::Trait(_)
                | PackagePolicyExternalRequirement::Operator { .. }
                | PackagePolicyExternalRequirement::TopLevelRequirement { .. } => {
                    return Err(
                        "internal compiler error: external policy requirement does not match its saved callable",
                    );
                }
            }
        }
        // Both `callables` and `external_supplies` are sorted by callable identity, so one forward cursor checks complete coverage.
        let mut supply_cursor = 0usize;
        for callable in &self.callables.callables {
            if callable.supply != PackageReviewCallableSupply::ExternalRealization {
                continue;
            }
            while supply_cursor < self.external_supplies.len()
                && self.external_supplies[supply_cursor].callable() < &callable.identity
            {
                supply_cursor += 1;
            }
            if self
                .external_supplies
                .get(supply_cursor)
                .is_none_or(|supply| supply.callable() != &callable.identity)
            {
                return Err("external callable omits its exact executable supply policy");
            }
            supply_cursor += 1;
        }
        Ok(())
    }
}
