//! Project opaque representation producer availability, Build selections, and calling demands.

use super::super::declarations::unavailable;
use super::super::input::PolicySource;
use diagnostics::Diagnostic;
use language_core::{DataSupplyMode, core_vocabulary::CoreVocabulary};
use review_evidence::record::{
    PackagePolicyCallingPlan, PackagePolicyClosedConformanceApplication,
    PackagePolicyRepresentationAvailability, PackagePolicyRepresentationDemand,
    PackagePolicyRepresentationSelection, PackageReviewNominalOwner,
    PackageReviewOpaqueRepresentationApplicationOrigin,
    PackageReviewOpaqueRepresentationCopyDisposition,
    PackageReviewOpaqueRepresentationLifecycleDisposition, PackageReviewTypeIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;
use source_compiler::representations::source_state::opaque_representations::{
    OpaqueRepresentationApplicationOrigin, OpaqueRepresentationCopyDisposition,
    OpaqueRepresentationLifecycleDisposition,
};
use source_compiler::representations::source_state::types::TypeReferenceNode;

pub(in crate::planning::package_review) struct SelectedOpaqueRecord {
    pub selection: PackagePolicyRepresentationSelection,
    pub report_fingerprint: u64,
    pub selected_application_commitment: [u8; 32],
    pub conformance_application_commitment: [u8; 32],
    pub schema_version: u16,
}

impl PolicySource<'_> {
    pub(in crate::planning::package_review) fn opaque_producer_availability(
        &self,
        package: PackageKeyIdentity,
    ) -> Result<Vec<PackagePolicyRepresentationAvailability>, Vec<Diagnostic>> {
        let typed = self.typed();
        let mut rows = Vec::new();
        for conformance in typed.conformances() {
            if !conformance.is_public
                || typed.core_vocabulary(conformance.trait_symbol)
                    != Some(CoreVocabulary::OpaqueRepresentation)
                || typed.symbols.symbol_package_identity(conformance.symbol) != Some(package)
            {
                continue;
            }
            if source_compiler::representations::source_state::source_subjects::contains(
                typed,
                conformance.symbol,
                &[Some(package)],
                source_provenance::DependencyScope::Build,
            )
            .map_err(unavailable)?
            {
                return Err(unavailable(
                    "Build-scope public opaque representation declarations",
                ));
            }
            if !conformance.type_parameters.is_empty()
                || !conformance.lifetime_parameters.is_empty()
                || !conformance.trait_lifetime_arguments.is_empty()
                || !conformance.rows.is_empty()
            {
                return Err(unavailable(
                    "a closed memberless opaque representation producer conformance",
                ));
            }
            let [opaque_type, carrier_type] = typed
                .type_reference_table
                .type_reference_handles(conformance.arguments)
            else {
                return Err(unavailable(
                    "an opaque representation producer's opaque and underlying type arguments",
                ));
            };
            let TypeReferenceNode::Named {
                symbol: opaque_symbol,
                ..
            } = typed.type_reference_table.type_reference(*opaque_type)
            else {
                return Err(unavailable(
                    "an opaque representation producer's named opaque type",
                ));
            };
            if typed
                .data_definition_by_symbol(*opaque_symbol)
                .is_none_or(|data| data.supply_mode != DataSupplyMode::BoundaryOpaque)
            {
                return Err(unavailable(
                    "an opaque representation producer's boundary-opaque subject declaration",
                ));
            }
            let carrier = typed.closed_data_definition(*carrier_type).ok_or_else(|| {
                unavailable("an opaque representation producer's concrete underlying type")
            })?;
            let shape = self.public_conformance_shape(conformance)?;
            rows.push(PackagePolicyRepresentationAvailability {
                opaque: self.nominal(*opaque_symbol)?,
                conformance: shape,
                carrier: self.nominal(carrier.symbol)?,
            });
        }
        if rows.len() > 1
            && !rows
                .is_sorted_by(|left, right| left.conformance.identity <= right.conformance.identity)
        {
            rows.sort_by(|left, right| left.conformance.identity.cmp(&right.conformance.identity));
        }
        Ok(rows)
    }

    pub(in crate::planning::package_review) fn opaque_selected_availability(
        &self,
        package: PackageKeyIdentity,
    ) -> Result<Vec<SelectedOpaqueRecord>, Vec<Diagnostic>> {
        let typed = self.typed();
        let config_selections = &self.build().config.opaque_representation_selections;
        let typed_selections = &typed.opaque_representation_selections;
        if !all_keys_present(
            config_selections
                .iter()
                .map(|configured| configured.selected_application_commitment()),
            config_selections.len(),
            typed_selections
                .iter()
                .map(|admitted| admitted.selected_application_commitment()),
            typed_selections.len(),
        ) {
            return Err(unavailable(
                "a Build opaque representation selection absent from the checked Product",
            ));
        }
        let mut records = Vec::with_capacity(typed_selections.len());
        for selected in typed_selections {
            if selected.rederived_selected_application_commitment()
                != selected.selected_application_commitment()
            {
                return Err(unavailable(
                    "an opaque representation selection's verified application commitment",
                ));
            }
            let app = selected.application();
            if !app.lifetime_arguments.is_empty()
                || !app.const_arguments.is_empty()
                || !app.machine_arguments.is_empty()
                || !app.trait_lifetime_arguments.is_empty()
                || !app.rows.is_empty()
                || app.trait_arguments.len() != 2
            {
                return Err(unavailable(
                    "an opaque representation selection's closed memberless conformance application",
                ));
            }
            let selection_owner = self.nominal(selected.selecting_machine())?.owner;
            if selection_owner != PackageReviewNominalOwner::Package(package) {
                return Err(unavailable(
                    "an opaque representation selection owned by the reviewed package's Build",
                ));
            }
            let origin = match selected.origin() {
                OpaqueRepresentationApplicationOrigin::NamedConformance => {
                    PackageReviewOpaqueRepresentationApplicationOrigin::NamedConformance
                }
            };
            let lifecycle = match selected.lifecycle() {
                OpaqueRepresentationLifecycleDisposition::Inert => {
                    PackageReviewOpaqueRepresentationLifecycleDisposition::Inert
                }
            };
            let copy_disposition = match selected.copy_disposition() {
                OpaqueRepresentationCopyDisposition::PlacementOnly => {
                    PackageReviewOpaqueRepresentationCopyDisposition::PlacementOnly
                }
                OpaqueRepresentationCopyDisposition::CheckedSemanticCopy => {
                    PackageReviewOpaqueRepresentationCopyDisposition::CheckedSemanticCopy
                }
            };
            let selection = PackagePolicyRepresentationSelection {
                opaque: self.nominal(selected.opaque())?,
                carrier: self.nominal(selected.carrier())?,
                selection_owner,
                application: PackagePolicyClosedConformanceApplication {
                    declaration: self.nominal(app.declaration)?,
                    lifetime_arguments: Vec::new(),
                    type_arguments: app
                        .type_arguments
                        .iter()
                        .map(|canonical| PackageReviewTypeIdentity {
                            canonical: canonical.clone(),
                        })
                        .collect(),
                    const_arguments: Vec::new(),
                    machine_arguments: Vec::new(),
                    trait_identity: self.nominal(app.trait_definition)?,
                    trait_lifetime_arguments: Vec::new(),
                    trait_arguments: app
                        .trait_arguments
                        .iter()
                        .map(|canonical| PackageReviewTypeIdentity {
                            canonical: canonical.clone(),
                        })
                        .collect(),
                    rows: Vec::new(),
                },
                origin,
                lifecycle,
                copy_disposition,
            };
            records.push(SelectedOpaqueRecord {
                selection,
                report_fingerprint: app.report_fingerprint,
                selected_application_commitment: selected.selected_application_commitment(),
                conformance_application_commitment: app.commitment.as_bytes(),
                schema_version: selected.schema_version(),
            });
        }
        let relations = &self.accepted().module().types.opaque_representations;
        if !all_keys_present(
            relations.iter().map(|relation| {
                (
                    relation.application.selected_application_commitment,
                    relation.application.conformance_application_commitment,
                )
            }),
            relations.len(),
            records.iter().map(|record| {
                (
                    record.selected_application_commitment,
                    record.conformance_application_commitment,
                )
            }),
            records.len(),
        ) {
            return Err(unavailable(
                "a Terminal opaque representation absent from Build selections",
            ));
        }
        if records.len() > 1
            && !records.is_sorted_by(|left, right| left.selection.opaque <= right.selection.opaque)
        {
            records.sort_by(|left, right| left.selection.opaque.cmp(&right.selection.opaque));
        }
        Ok(records)
    }
}

pub(in crate::planning::package_review) fn collect_demands<'a>(
    callings: impl IntoIterator<Item = &'a PackagePolicyCallingPlan>,
) -> Vec<PackagePolicyRepresentationDemand> {
    let mut demands = Vec::new();
    for calling in callings {
        for opaque_use in &calling.opaque_uses {
            demands.push(PackagePolicyRepresentationDemand {
                opaque: opaque_use.opaque.clone(),
                calling: calling.clone(),
            });
        }
    }
    if demands.len() > 1
        && !demands.windows(2).all(|pair| {
            PackagePolicyRepresentationDemand::compare_application(&pair[0], &pair[1]).is_lt()
        })
    {
        if !demands.is_sorted_by(|left, right| {
            PackagePolicyRepresentationDemand::compare_application(left, right).is_le()
        }) {
            demands.sort_by(PackagePolicyRepresentationDemand::compare_application);
        }
        demands.dedup();
    }
    demands
}

fn all_keys_present<K: Ord>(
    mut needles: impl Iterator<Item = K>,
    needle_count: usize,
    haystack: impl Iterator<Item = K>,
    haystack_count: usize,
) -> bool {
    if needle_count == 0 {
        return true;
    }
    if haystack_count == 0 {
        return false;
    }
    if needle_count == 1 {
        let Some(target) = needles.next() else {
            return true;
        };
        return haystack.into_iter().any(|candidate| candidate == target);
    }
    let mut sorted: Vec<K> = Vec::with_capacity(haystack_count);
    sorted.extend(haystack);
    if sorted.len() > 1 && !sorted.is_sorted() {
        sorted.sort_unstable();
    }
    needles.all(|target| sorted.binary_search(&target).is_ok())
}

#[cfg(test)]
mod tests {
    use super::all_keys_present;

    #[test]
    fn all_keys_present_covers_empty_single_and_multi_commitments() {
        let a = [1u8; 32];
        let b = [2u8; 32];
        let c = [3u8; 32];
        let missing = [9u8; 32];

        assert!(all_keys_present(
            std::iter::empty::<[u8; 32]>(),
            0,
            std::iter::empty(),
            0
        ));
        assert!(!all_keys_present([a].into_iter(), 1, std::iter::empty(), 0));
        assert!(all_keys_present(
            [b].into_iter(),
            1,
            [c, a, b].into_iter(),
            3
        ));
        assert!(all_keys_present(
            [c, a, b, a].into_iter(),
            4,
            [b, c, a].into_iter(),
            3
        ));
        assert!(!all_keys_present(
            [a, missing].into_iter(),
            2,
            [c, b, a].into_iter(),
            3
        ));

        assert!(all_keys_present(
            [(b, a), (a, c)].into_iter(),
            2,
            [(c, b), (a, c), (b, a)].into_iter(),
            3
        ));
        assert!(!all_keys_present(
            [(a, b), (a, c)].into_iter(),
            2,
            [(a, c), (b, a)].into_iter(),
            2
        ));
    }
}
