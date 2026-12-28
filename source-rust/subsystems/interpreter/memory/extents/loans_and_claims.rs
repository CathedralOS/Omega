// LIFO-scoped activation storage claim ledger (`ActivationClaimLedger`) with bound/alignment validation, binary claim splitting, and sibling merging.

pub(crate) mod activation_claims {
    #[cfg(test)]
    mod tests {
        use super::{
            ActivationClaim, ActivationClaimBranch, ActivationClaimLedger,
            ActivationClaimProvenance, ActivationClaimRequest, ActivationClaimSiteId,
            ClaimBoundRow, ClaimEstablishmentError, compose_claim_bounds,
        };

        fn site(identity: u64) -> ActivationClaimSiteId {
            ActivationClaimSiteId::from_normalized_identity(identity).unwrap()
        }

        fn request(
            site_identity: u64,
            branch: ActivationClaimBranch,
            bound: u64,
            alignment: u64,
            committed: u64,
        ) -> ActivationClaimRequest {
            ActivationClaimRequest {
                site: site(site_identity),
                branch,
                bound,
                alignment,
                committed,
            }
        }

        #[test]
        fn establishment_admits_committed_within_bound() {
            let mut ledger = ActivationClaimLedger::new();
            let id = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 40))
                .unwrap();
            let claim = ledger.claim(id).unwrap();
            assert_eq!(claim.bound(), 64);
            assert_eq!(claim.committed(), 40);
            assert_eq!(
                claim.provenance(),
                ActivationClaimProvenance::ActivationStorage
            );
        }

        #[test]
        fn establishment_rejects_committed_beyond_bound_and_returns_the_request() {
            let mut ledger = ActivationClaimLedger::new();
            let error = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 65))
                .unwrap_err();
            let ClaimEstablishmentError {
                request,
                diagnostic,
            } = error;
            assert_eq!(request.committed, 65);
            assert!(diagnostic.0.contains("exceeds the claim's authored bound"));
            assert!(ledger.live_claims().next().is_none());
        }

        #[test]
        fn establishment_rejects_a_non_power_of_two_alignment() {
            let mut ledger = ActivationClaimLedger::new();
            let error = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 3, 40))
                .unwrap_err();
            let ClaimEstablishmentError { diagnostic, .. } = error;
            assert!(diagnostic.0.contains("power of two"));
        }

        #[test]
        fn release_follows_reverse_establishment_order() {
            let mut ledger = ActivationClaimLedger::new();
            let first = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 40))
                .unwrap();
            let second = ledger
                .establish(request(2, ActivationClaimBranch::trunk(), 32, 8, 20))
                .unwrap();
            let diagnostic = ledger.release(first).unwrap_err();
            assert!(diagnostic.0.contains("later-established claim"));
            let released = ledger.release(second).unwrap();
            assert_eq!(released.id(), second);
            ledger.release(first).unwrap();
            ledger.drain().unwrap();
        }

        #[test]
        fn drain_rejects_while_any_claim_stays_live() {
            let mut ledger = ActivationClaimLedger::new();
            let claim = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 40))
                .unwrap();
            let error = ledger.drain().unwrap_err();
            assert_eq!(error.live.len(), 1);
            assert!(error.diagnostic.0.contains("cannot outlive"));
            assert_eq!(error.live[0].id(), claim);
        }

        #[test]
        fn split_children_cover_the_parent_exactly_and_merge_rejoins() {
            let mut ledger = ActivationClaimLedger::new();
            let parent = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 40))
                .unwrap();
            let (lower, upper) = ledger.split_claim(parent, 16, 24).unwrap();
            let lower_claim = ledger.claim(lower).unwrap();
            let upper_claim = ledger.claim(upper).unwrap();
            assert_eq!(lower_claim.committed() + upper_claim.committed(), 40);
            assert_eq!(lower_claim.bound() + upper_claim.bound(), 64);
            let merged = ledger.merge_claims(lower, upper).unwrap();
            let merged = ledger.claim(merged).unwrap();
            assert_eq!(merged.bound(), 64);
            assert_eq!(merged.committed(), 40);
        }

        #[test]
        fn split_rejects_children_that_lose_cover_or_violate_the_bound() {
            let mut ledger = ActivationClaimLedger::new();
            let parent = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 40))
                .unwrap();
            let diagnostic = ledger.split_claim(parent, 30, 10).unwrap_err();
            assert!(diagnostic.0.contains("committed <= bound"));
            assert_eq!(ledger.claim(parent).unwrap().bound(), 64);
            let _ = ledger.split_claim(parent, 0, 10).unwrap_err();
            let _ = ledger.split_claim(parent, 10, 0).unwrap_err();
            let _ = ledger.split_claim(parent, 10, 64).unwrap_err();
            assert_eq!(ledger.live_claims().count(), 1);
        }

        #[test]
        fn split_requires_the_newest_live_claim_to_preserve_lifo_release_order() {
            let mut ledger = ActivationClaimLedger::new();
            let first = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 40))
                .unwrap();
            let second = ledger
                .establish(request(2, ActivationClaimBranch::trunk(), 32, 8, 20))
                .unwrap();
            let diagnostic = ledger.split_claim(first, 16, 24).unwrap_err();
            assert!(
                diagnostic
                    .0
                    .contains("cannot split while later-established claim")
            );
            assert_eq!(
                ledger
                    .live_claims()
                    .map(ActivationClaim::id)
                    .collect::<Vec<_>>(),
                vec![first, second]
            );
            // Splitting the newest live claim remains allowed.
            let (lower, upper) = ledger.split_claim(second, 8, 16).unwrap();
            let merged = ledger.merge_claims(lower, upper).unwrap();
            ledger.release(merged).unwrap();
            ledger.release(first).unwrap();
            ledger.drain().unwrap();
        }

        #[test]
        fn merge_requires_the_two_newest_live_claims() {
            let mut ledger = ActivationClaimLedger::new();
            let first = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 40))
                .unwrap();
            let (lower, _upper) = ledger.split_claim(first, 16, 24).unwrap();
            let second = ledger
                .establish(request(2, ActivationClaimBranch::trunk(), 32, 8, 20))
                .unwrap();
            let diagnostic = ledger.merge_claims(lower, second).unwrap_err();
            assert!(diagnostic.0.contains("two newest live claims"));
        }

        #[test]
        fn merge_rejects_independent_claim_roots() {
            let mut ledger = ActivationClaimLedger::new();
            let first = ledger
                .establish(request(1, ActivationClaimBranch::trunk(), 64, 8, 40))
                .unwrap();
            let second = ledger
                .establish(request(2, ActivationClaimBranch::trunk(), 32, 8, 20))
                .unwrap();
            let diagnostic = ledger.merge_claims(first, second).unwrap_err();
            assert!(diagnostic.0.contains("no merge sibling"));
        }

        #[test]
        fn composition_takes_the_maximum_across_mutually_exclusive_branches() {
            let trunk = ActivationClaimBranch::trunk();
            let left = trunk.extend(0);
            let right = trunk.extend(1);
            let rows = [
                ClaimBoundRow {
                    bound: Some(100),
                    alignment: 16,
                    branch: &trunk,
                },
                ClaimBoundRow {
                    bound: Some(300),
                    alignment: 16,
                    branch: &left,
                },
                ClaimBoundRow {
                    bound: Some(500),
                    alignment: 16,
                    branch: &right,
                },
            ];
            assert_eq!(compose_claim_bounds(rows).unwrap(), 624);
            assert!(left.mutually_exclusive(&right));
            assert!(!trunk.mutually_exclusive(&left));
        }

        #[test]
        fn composition_rejects_an_unbounded_claim_as_open_demand() {
            let trunk = ActivationClaimBranch::trunk();
            let rows = [ClaimBoundRow {
                bound: None,
                alignment: 8,
                branch: &trunk,
            }];
            let error = compose_claim_bounds(rows).unwrap_err();
            assert!(error.0.contains("demand open"));
        }

        #[test]
        fn ledger_composed_demand_matches_the_bound_rules() {
            let mut ledger = ActivationClaimLedger::new();
            let trunk = ActivationClaimBranch::trunk();
            ledger
                .establish(request(1, trunk.clone(), 10, 8, 10))
                .unwrap();
            ledger
                .establish(request(2, trunk.extend(0), 70, 16, 32))
                .unwrap();
            ledger
                .establish(request(3, trunk.extend(1), 30, 8, 30))
                .unwrap();
            assert_eq!(ledger.composed_demand().unwrap(), 96);
        }
    }

    use crate::extents::extent::diagnostic::ExtentDiagnostic;
    use crate::extents::extent::{Lineage, SplitBranch};
    use access_vocabulary::extent_contracts::ExtentLineageId;
    use terminal_semantics::resource_bounds::{
        ActivationClaimBranch, aligned_claim_bound, validate_committed_within_bound,
    };
    #[cfg(test)]
    use terminal_semantics::resource_bounds::{ClaimBoundRow, compose_claim_bounds};

    use access_vocabulary::extent_contracts::ActivationClaimSiteId;
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct ActivationClaimId(u64);

    impl ActivationClaimId {
        pub const fn normalized_identity(self) -> u64 {
            self.0
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum ActivationClaimProvenance {
        ActivationStorage,
    }

    #[derive(Debug)]
    pub struct ActivationClaimRequest {
        pub site: ActivationClaimSiteId,
        pub branch: ActivationClaimBranch,
        pub bound: u64,
        pub alignment: u64,
        pub committed: u64,
    }

    #[derive(Debug)]
    pub struct ActivationClaim {
        id: ActivationClaimId,
        site: ActivationClaimSiteId,
        branch: ActivationClaimBranch,
        bound: u64,
        alignment: u64,
        committed: u64,
        provenance: ActivationClaimProvenance,
        lineage: Lineage,
    }

    impl ActivationClaim {
        get_fields!(copy &self;
            id: ActivationClaimId,
            site: ActivationClaimSiteId,
            bound: u64,
            alignment: u64,
            committed: u64,
            provenance: ActivationClaimProvenance,
        );
        get_fields!(ref &self; branch: ActivationClaimBranch);

        #[cfg(test)]
        fn bound_row(&self) -> ClaimBoundRow<'_> {
            ClaimBoundRow {
                bound: Some(self.bound),
                alignment: self.alignment,
                branch: &self.branch,
            }
        }
    }

    #[derive(Debug)]
    pub struct ClaimEstablishmentError {
        pub request: ActivationClaimRequest,
        pub diagnostic: ExtentDiagnostic,
    }

    #[derive(Debug)]
    pub struct ClaimDrainError {
        pub live: Vec<ActivationClaim>,
        pub diagnostic: ExtentDiagnostic,
    }

    #[derive(Debug, Default)]
    pub struct ActivationClaimLedger {
        next_identity: u64, // Monotonic 1-based counter; guarantees `live` stays strictly sorted by `id`.
        live: Vec<ActivationClaim>, // Ordered oldest-to-newest; `release` pops the tail and `merge_claims` joins the top two entries.
    }

    impl ActivationClaimLedger {
        pub fn new() -> Self {
            Self::default()
        }

        pub fn live_claims(&self) -> impl Iterator<Item = &ActivationClaim> {
            self.live.iter()
        }

        fn live_index(&self, id: ActivationClaimId) -> Option<usize> {
            // Check the newest/oldest endpoints and the contiguous-ID direct offset before binary search.
            let last_index = self.live.len().checked_sub(1)?;
            let last = &self.live[last_index];
            if id > last.id {
                return None;
            }
            if id == last.id {
                return Some(last_index);
            }
            let first = &self.live[0];
            if id < first.id {
                return None;
            }
            if id == first.id {
                return Some(0);
            }
            if last_index <= 1 {
                return None;
            }
            if let Ok(offset) = usize::try_from(id.0 - first.id.0)
                && let Some(candidate) = self.live.get(offset)
                && candidate.id == id
            {
                return Some(offset);
            }
            self.live[1..last_index]
                .binary_search_by_key(&id, |claim| claim.id)
                .ok()
                .map(|offset| offset + 1)
        }

        pub fn claim(&self, id: ActivationClaimId) -> Option<&ActivationClaim> {
            self.live_index(id).map(|index| &self.live[index])
        }

        fn live_position(&self, id: ActivationClaimId) -> Result<usize, ExtentDiagnostic> {
            self.live_index(id).ok_or_else(|| {
                ExtentDiagnostic(format!("claim {} is not live in this activation", id.0).into())
            })
        }

        pub fn establish(
            &mut self,
            request: ActivationClaimRequest,
        ) -> Result<ActivationClaimId, ClaimEstablishmentError> {
            if let Err(diagnostic) = aligned_claim_bound(request.bound, request.alignment)
                .and_then(|_| validate_committed_within_bound(request.bound, request.committed))
            {
                return Err(ClaimEstablishmentError {
                    request,
                    diagnostic,
                });
            }
            Ok(self.push_established(ActivationClaim {
                id: ActivationClaimId(0),
                site: request.site,
                branch: request.branch,
                bound: request.bound,
                alignment: request.alignment,
                committed: request.committed,
                provenance: ActivationClaimProvenance::ActivationStorage,
                lineage: Lineage::root(
                    ExtentLineageId::from_normalized_identity(self.next_identity + 1)
                        .expect("claim identities are nonzero"),
                ),
            }))
        }

        pub fn release(
            &mut self,
            id: ActivationClaimId,
        ) -> Result<ActivationClaim, ExtentDiagnostic> {
            match self.live.last() {
                Some(newest) if newest.id == id => {
                    Ok(self.live.pop().expect("newest claim is live"))
                }
                Some(newest) => Err(ExtentDiagnostic(
                    format!(
                        "claim {} cannot release while later-established claim {} stays live",
                        id.0, newest.id.0
                    )
                    .into(),
                )),
                None => Err(ExtentDiagnostic(
                    format!("claim {} is not live in this activation", id.0).into(),
                )),
            }
        }

        pub fn split_claim(
            &mut self,
            id: ActivationClaimId,
            committed_at: u64,
            bound_at: u64,
        ) -> Result<(ActivationClaimId, ActivationClaimId), ExtentDiagnostic> {
            let position = self.live_position(id)?;
            if position + 1 != self.live.len() {
                let newest = self.live.last().expect("newest claim is live");
                return Err(ExtentDiagnostic(
                    format!(
                        "claim {} cannot split while later-established claim {} stays live",
                        id.0, newest.id.0
                    )
                    .into(),
                ));
            }
            let claim = &self.live[position];
            if committed_at == 0
                || committed_at >= claim.committed
                || bound_at == 0
                || bound_at >= claim.bound
            {
                return Err(ExtentDiagnostic(
                    "claim split must produce two nonempty children".into(),
                ));
            }
            if committed_at > bound_at || claim.committed - committed_at > claim.bound - bound_at {
                return Err(ExtentDiagnostic(
                    "claim split children must each satisfy committed <= bound".into(),
                ));
            }
            let claim = self.live.pop().expect("newest claim is live");
            let (lower_lineage, upper_lineage) = claim.lineage.split_children();
            let lower_id = self.push_established(ActivationClaim {
                bound: bound_at,
                committed: committed_at,
                id: ActivationClaimId(0),
                branch: claim.branch.clone(),
                lineage: lower_lineage,
                ..claim
            });
            let upper_id = self.push_established(ActivationClaim {
                bound: claim.bound - bound_at,
                committed: claim.committed - committed_at,
                id: ActivationClaimId(0),
                lineage: upper_lineage,
                ..claim
            });
            Ok((lower_id, upper_id))
        }

        pub fn merge_claims(
            &mut self,
            lower_id: ActivationClaimId,
            upper_id: ActivationClaimId,
        ) -> Result<ActivationClaimId, ExtentDiagnostic> {
            let live_count = self.live.len();
            let (lower_position, upper_position) = if live_count >= 2
                && self.live[live_count - 2].id == lower_id
                && self.live[live_count - 1].id == upper_id
            {
                (live_count - 2, live_count - 1)
            } else {
                let lower_position = self.live_position(lower_id)?;
                let upper_position = self.live_position(upper_id)?;
                if lower_position + 2 != live_count || upper_position + 1 != live_count {
                    return Err(ExtentDiagnostic(
                        "claim children merge only as the two newest live claims".into(),
                    ));
                }
                (lower_position, upper_position)
            };
            let lower = &self.live[lower_position];
            let upper = &self.live[upper_position];
            let Some(lower_branch) = lower.lineage.path.last() else {
                return Err(ExtentDiagnostic("a root claim has no merge sibling".into()));
            };
            let Some(upper_branch) = upper.lineage.path.last() else {
                return Err(ExtentDiagnostic("a root claim has no merge sibling".into()));
            };
            if lower.lineage.root != upper.lineage.root
                || lower_branch != SplitBranch::Lower
                || upper_branch != SplitBranch::Upper
                || !lower.lineage.path.are_merge_siblings(&upper.lineage.path)
            {
                return Err(ExtentDiagnostic(
                    "claim merge requires exact split siblings of one lineage".into(),
                ));
            }
            if lower.site != upper.site || lower.branch != upper.branch {
                return Err(ExtentDiagnostic(
                    "claim merge requires identical site and branch".into(),
                ));
            }
            let merged = ActivationClaim {
                bound: lower.bound + upper.bound,
                committed: lower.committed + upper.committed,
                id: ActivationClaimId(0),
                site: lower.site,
                branch: lower.branch.clone(),
                alignment: lower.alignment,
                provenance: lower.provenance,
                lineage: lower.lineage.parent_clone(),
            };
            self.live.pop();
            self.live.pop();
            Ok(self.push_established(merged))
        }

        pub fn drain(self) -> Result<(), ClaimDrainError> {
            if self.live.is_empty() {
                Ok(())
            } else {
                Err(ClaimDrainError {
                    diagnostic: ExtentDiagnostic(
                        format!(
                            "{} live activation claim(s) cannot outlive the activation",
                            self.live.len()
                        )
                        .into(),
                    ),
                    live: self.live,
                })
            }
        }

        #[cfg(test)]
        pub fn composed_demand(&self) -> Result<u64, ExtentDiagnostic> {
            compose_claim_bounds(self.live.iter().map(|claim| claim.bound_row()))
        }

        fn push_established(&mut self, mut claim: ActivationClaim) -> ActivationClaimId {
            self.next_identity += 1;
            claim.id = ActivationClaimId(self.next_identity);
            let id = claim.id;
            self.live.push(claim);
            id
        }
    }
}
