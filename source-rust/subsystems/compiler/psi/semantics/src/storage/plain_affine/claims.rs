// Affine claim tracking across plain-affine operations, blocks, calls, and
// stable field placement.
//
// Directory map (`claims/`):
// - `claims.rs`: claim state/plan/catalogue/flow data structures, site tables, and unit tests.
// - `state.rs`: live `ClaimsState` frontier operations, meet, take, and relocation.
// - `plan_and_catalogues.rs`: `ClaimsPlan::install`, shared claim catalogues, and contract publication.
// - `flow_init.rs`: `Flow` construction, entry/result claim registration, and frontier snapshots.
// - `flow_placement.rs`: stable field custody placement and runtime-indexed completion transfers.
// - `flow_operations.rs`: operation, successor, terminal, cleanup, and verification transitions.

// Tracks logical claim custody in lockstep with the plain_affine ownership
// walk to publish or verify claim transfers, completion receipts, and return bindings.

use super::Error;
use semantic_vocabulary::{
    BlockId, ClaimId, EdgeId, InvocationSite, OperationId, PlaceId, StructuralTypeId,
};
use std::sync::Arc;
use terminal_psi::TerminalAccessorKind as Kind;
use terminal_psi::{
    ClaimTransfer, CompletionReceipt, EntryClaim, MachineContract, Operation, OperationKind as Op,
    RecordFieldValue, StructuralAccess, StructuralArgument, StructuralPathSegment as Path,
    StructuralResultClaimBinding as Binding, StructuralTypeDeclaration,
    TerminalAffineCleanupAction, TerminalMachine, Terminator,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimLocation {
    pub identity: ClaimId,
    pub place: PlaceId,
    pub path: Vec<Path>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct LiveClaim {
    place_slot: u32,
    claim_slot: u32,
    location: Arc<ClaimLocation>,
}

// Slots come from the declared claim and place rosters, never from the largest
// supplied identity. Currently live claims are stored in one compact table
// sorted by `(place_slot, claim_slot)` so frontier cloning, dropping, and
// join equality scale with the live claim count (`O(K_live)`) rather than the
// total declared claim roster (`O(C_declared)`).
#[derive(Clone, Debug, Default)]
pub(super) struct ClaimsState {
    claim_ids: Arc<[ClaimId]>, // Sorted unique declared ClaimIds for this machine; defines dense claim slots.
    place_ids: Arc<[PlaceId]>, // Sorted unique declared PlaceIds for this machine; defines dense place slots.
    live_claim_bits: Box<[u64]>, // Exact dense occupancy bitset indexed by `claim_slot` for O(1) duplicate checks.
    live: Vec<LiveClaim>, // Sorted by `(place_slot, claim_slot)`; only live claims reside here.
    /// Array fields vacated at a runtime index. Their claims retired with the
    /// take; the store that closes the vacancy re-issues them.
    windows: Vec<(PlaceId, Vec<Path>)>,
}

impl PartialEq for ClaimsState {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.live == other.live
            && self.windows == other.windows
            && (Arc::ptr_eq(&self.claim_ids, &other.claim_ids) || self.claim_ids == other.claim_ids)
            && (Arc::ptr_eq(&self.place_ids, &other.place_ids) || self.place_ids == other.place_ids)
    }
}

impl Eq for ClaimsState {}

fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() > 1 && !items.windows(2).all(|pair| pair[0] < pair[1]) {
        items.sort_unstable();
        items.dedup();
    }
}

mod flow_init;
mod flow_operations;
mod flow_placement;
mod plan_and_catalogues;
mod state;

use plan_and_catalogues::{
    backing, fresh, is_disposable_type_parameter, prepare_loan_completions_body,
    publish_entry_claims, validate_binding_paths, validate_bindings,
};
pub use plan_and_catalogues::{publish_callable_claims, publish_contract_claims};

#[derive(Clone, Debug, PartialEq, Eq)]
struct BindingTable<K> {
    entries: Vec<(K, Option<(u32, u32)>)>,
    bindings: Vec<Binding>,
}

impl<K> Default for BindingTable<K> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            bindings: Vec::new(),
        }
    }
}

impl<K: Copy + Ord> BindingTable<K> {
    fn from_keys(keys: impl IntoIterator<Item = K>) -> Self {
        Self {
            entries: keys.into_iter().map(|key| (key, None)).collect(),
            bindings: Vec::new(),
        }
    }

    fn push(&mut self, key: K, rows: &[Binding]) {
        if rows.is_empty() {
            self.entries.push((key, Some((0, 0))));
            return;
        }
        let start = u32::try_from(self.bindings.len()).expect("claim binding pool exceeds u32");
        let len = u32::try_from(rows.len()).expect("claim binding slice exceeds u32");
        self.bindings.extend_from_slice(rows);
        self.entries.push((key, Some((start, len))));
    }

    fn sort_unique(&mut self, duplicate_detail: &'static str) -> Result<(), Error> {
        if self.entries.len() > 1 && !self.entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            if !self.entries.is_sorted_by_key(|&(key, _)| key) {
                self.entries.sort_unstable_by_key(|&(key, _)| key);
            }
            if self.entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(Error::malformed(duplicate_detail));
            }
        }
        Ok(())
    }

    fn position(&self, key: K) -> Option<usize> {
        self.entries
            .binary_search_by_key(&key, |&(candidate, _)| candidate)
            .ok()
    }

    fn get(&self, key: K) -> Option<&[Binding]> {
        let position = self.position(key)?;
        self.get_at(position)
    }

    fn get_at(&self, position: usize) -> Option<&[Binding]> {
        let (start, len) = self.entries[position].1?;
        let start = start as usize;
        Some(&self.bindings[start..start + len as usize])
    }

    fn set_at(&mut self, position: usize, rows: &[Binding]) {
        if rows.is_empty() {
            self.entries[position].1 = Some((0, 0));
            return;
        }
        let start = u32::try_from(self.bindings.len()).expect("claim binding pool exceeds u32");
        let len = u32::try_from(rows.len()).expect("claim binding slice exceeds u32");
        self.bindings.extend_from_slice(rows);
        self.entries[position].1 = Some((start, len));
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn set_or_insert(&mut self, key: K, rows: &[Binding]) {
        if rows.is_empty() {
            if let Some(position) = self.position(key) {
                self.entries[position].1 = Some((0, 0));
            }
            return;
        }
        let start = u32::try_from(self.bindings.len()).expect("claim binding pool exceeds u32");
        let len = u32::try_from(rows.len()).expect("claim binding slice exceeds u32");
        self.bindings.extend_from_slice(rows);
        let range = Some((start, len));
        if self.entries.is_empty() || self.entries[self.entries.len() - 1].0 < key {
            self.entries.push((key, range));
            return;
        }
        match self
            .entries
            .binary_search_by_key(&key, |&(candidate, _)| candidate)
        {
            Ok(position) => self.entries[position].1 = range,
            Err(insert_index) => {
                self.entries.push((key, range));
                self.entries[insert_index..].rotate_right(1);
            }
        }
    }

    fn all_bindings(&self) -> &[Binding] {
        &self.bindings
    }

    fn iter_present(&self) -> impl Iterator<Item = &[Binding]> + '_ {
        self.entries.iter().filter_map(|&(_, range)| {
            let (start, len) = range?;
            let start = start as usize;
            Some(&self.bindings[start..start + len as usize])
        })
    }
}

#[inline]
fn invocation_site_hash(site: InvocationSite) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(site)
}

/// Flat inline-16-to-open-addressed table keyed by `InvocationSite`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SiteTable<V> {
    rows: arena::InlineProbeTable<(InvocationSite, V)>,
}

impl<V> Default for SiteTable<V> {
    fn default() -> Self {
        Self {
            rows: arena::InlineProbeTable::new(),
        }
    }
}

impl<V> SiteTable<V> {
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn contains(&self, site: InvocationSite) -> bool {
        let hash = invocation_site_hash(site);
        self.rows
            .contains(hash, |(candidate, _)| *candidate == site)
    }

    pub fn get(&self, site: InvocationSite) -> Option<&V> {
        let hash = invocation_site_hash(site);
        self.rows
            .get(hash, |(candidate, _)| *candidate == site)
            .map(|(_, value)| value)
    }

    pub fn insert(&mut self, site: InvocationSite, value: V) {
        let hash = invocation_site_hash(site);
        if let Some((_, existing)) = self.rows.get_mut(hash, |(candidate, _)| *candidate == site) {
            *existing = value;
        } else {
            let _ = self.rows.push_unchecked(hash, (site, value));
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimsPlan {
    pub entry_claims: Vec<EntryClaim>,
    pub block_entry_claims: Vec<EntryClaim>,
    operation_results: BindingTable<OperationId>,
    /// Invocation-site table: claim transfers emitted at each call site.
    pub call_transfers: SiteTable<Vec<ClaimTransfer>>,
    /// Invocation-site table: completion receipts emitted at each boundary call site.
    pub completion_receipts: SiteTable<Vec<CompletionReceipt>>,
    returned_claims: BindingTable<EdgeId>,
    loan_completions: Vec<terminal_psi::LoanCompletion>,
    /// Invocation-site table: the claim each activation release consumes.
    released_claims: SiteTable<ClaimId>,
    /// Retain the location visible at each call. Relocation uses copy-on-write,
    /// so unchanged claims share their paths across consecutive frontiers.
    frontier_locations: Vec<Arc<ClaimLocation>>,
    /// Invocation-site table: `(start, len)` range in `frontier_locations` per call site.
    frontiers: SiteTable<(u32, u32)>,
    /// Invocation sites in unreachable blocks.
    unreachable: SiteTable<()>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Publish,
    Verify,
}

struct TypeClaims {
    structural_type: StructuralTypeId,
    paths: Option<Vec<Arc<[Path]>>>,
}
/// Lifetime-free module-wide claim type roster and lazily populated per-type
/// claim path tables, built once per `ModuleAnalyses` and shared across all
/// machines in parallel (and across `ReusableModuleAnalyses` epochs).
pub(crate) struct SharedClaimCatalogue {
    sorted_entries: Arc<[(StructuralTypeId, usize)]>, // Strictly sorted `(id, declaration_index)` aligned with `paths_by_slot`.
    paths_by_slot: Arc<[std::sync::OnceLock<Result<Arc<[Arc<[Path]>]>, Error>>]>,
    roster: crate::owned_structure::ClaimRoster,
}

struct Catalogues<'types> {
    rows: Vec<TypeClaims>,
    types: crate::owned_structure::ClaimTypes<'types>,
}

enum CatalogueLedger<'shared, 'types> {
    Shared {
        shared: &'shared SharedClaimCatalogue,
        declarations: &'types [StructuralTypeDeclaration],
    },
    Owned {
        catalogues: Catalogues<'types>,
        declarations: &'types [StructuralTypeDeclaration],
    },
}

/// The array field a runtime-indexed stable transfer selects from.
#[derive(Clone, Copy)]
pub(super) struct IndexedField {
    /// Length of the resident path through the array field itself.
    pub(super) length: usize,
    pub(super) structural_type: StructuralTypeId,
    pub(super) multiplicity: terminal_psi::StructuralMultiplicity,
}

pub(super) enum FieldCustody<'a> {
    Local {
        resident: &'a StructuralArgument,
        incoming: bool,
        indexed: Option<IndexedField>,
    },
    /// None means the incoming resident supplied the value to this activation.
    /// Some carries the exact local claims previously installed in this slot.
    Resident {
        installed: &'a mut Option<Vec<Binding>>,
        value_type: Option<StructuralTypeId>,
    },
}

pub(super) struct Flow<'shared, 'types> {
    // Reused across operations and blocks, outside the cloned frontier.
    pub(super) resident_claim_words: Arc<[u64]>,
    mode: Mode,
    catalogues: CatalogueLedger<'shared, 'types>,
    fresh_results: BindingTable<OperationId>,
    /// Fresh claim identities from calls and exclusive-borrow moves that carry
    /// case-guarded catalogues. Their bindings remain in `fresh_results`.
    guarded_result_claims: Box<[(ClaimId, OperationId)]>,
    /// Publication: fresh names for each runtime-indexed stable store, by
    /// path relative to its array field.
    indexed_reserved: BindingTable<OperationId>,
    /// Verification: the completion rows of runtime-indexed stable transfers.
    indexed_published: Vec<terminal_psi::LoanCompletion>,
    disposable_type_parameters: Vec<PlaceId>,
    pub plan: ClaimsPlan,
}
const CLAIM_SET_MAX_DENSE_WORDS: usize = 1024;
const CLAIM_SET_SPARSE_INITIAL_SLOTS: usize = 16;

/// O(1) uniqueness set for declared `ClaimId`s: packed `u64` bitset up to
/// 65,536 IDs plus open-addressed overflow for larger sparse IDs.
#[derive(Default)]
struct SeenClaimIds {
    dense_words: Vec<u64>, // Packed bitset for 1-based ClaimIds up to `CLAIM_SET_MAX_DENSE_WORDS * 64`.
    sparse_slots: Vec<u64>, // Open-addressed power-of-two table for larger sparse IDs; 0 means empty.
    sparse_len: usize,      // Count of occupied entries in `sparse_slots`.
}

impl SeenClaimIds {
    fn key_hash(raw_id: u64) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(raw_id) as usize
    }

    fn grow_sparse(&mut self, new_capacity: usize) {
        let mut rebuilt = vec![0u64; new_capacity];
        let mask = new_capacity - 1;
        for &existing in &self.sparse_slots {
            if existing != 0 {
                let mut slot_index = Self::key_hash(existing) & mask;
                while rebuilt[slot_index] != 0 {
                    slot_index = (slot_index + 1) & mask;
                }
                rebuilt[slot_index] = existing;
            }
        }
        self.sparse_slots = rebuilt;
    }

    fn insert(&mut self, id: ClaimId) -> bool {
        let raw_id = id.get();
        let zero_based = raw_id - 1;
        if zero_based < (CLAIM_SET_MAX_DENSE_WORDS as u64) * 64 {
            let word_index = (zero_based >> 6) as usize;
            if word_index >= self.dense_words.len() {
                self.dense_words.resize(word_index + 1, 0);
            }
            let bit_mask = 1u64 << (zero_based & 63);
            if (self.dense_words[word_index] & bit_mask) != 0 {
                return false;
            }
            self.dense_words[word_index] |= bit_mask;
            return true;
        }
        if self.sparse_slots.is_empty() {
            self.sparse_slots = vec![0u64; CLAIM_SET_SPARSE_INITIAL_SLOTS];
        }
        let mask = self.sparse_slots.len() - 1;
        let mut slot_index = Self::key_hash(raw_id) & mask;
        loop {
            let existing = self.sparse_slots[slot_index];
            if existing == raw_id {
                return false;
            }
            if existing == 0 {
                break;
            }
            slot_index = (slot_index + 1) & mask;
        }
        if self.sparse_len.saturating_add(1).saturating_mul(4)
            > self.sparse_slots.len().saturating_mul(3)
        {
            self.grow_sparse(self.sparse_slots.len().saturating_mul(2));
            let mask = self.sparse_slots.len() - 1;
            slot_index = Self::key_hash(raw_id) & mask;
            while self.sparse_slots[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
        }
        self.sparse_slots[slot_index] = raw_id;
        self.sparse_len += 1;
        true
    }

    fn extend(&mut self, ids: impl IntoIterator<Item = ClaimId>) {
        for id in ids {
            self.insert(id);
        }
    }
}

#[cfg(test)]
mod claims_plan_table_tests {
    use super::*;

    #[test]
    fn claims_plan_site_tables_preserve_sorted_lookup_and_overwrite() {
        let mut plan = ClaimsPlan::default();
        let op1 = InvocationSite::Operation(OperationId::new(1).expect("nonzero op"));
        let op5 = InvocationSite::Operation(OperationId::new(5).expect("nonzero op"));
        let op3 = InvocationSite::Operation(OperationId::new(3).expect("nonzero op"));
        let missing = InvocationSite::Operation(OperationId::new(9).expect("nonzero op"));

        let first_claim = ClaimId::new(10).expect("nonzero claim");
        let second_claim = ClaimId::new(20).expect("nonzero claim");
        let first_transfer = ClaimTransfer {
            claim: first_claim,
            argument_index: 0,
            path: Vec::new().into(),
        };
        let second_transfer = ClaimTransfer {
            claim: second_claim,
            argument_index: 1,
            path: Vec::new().into(),
        };
        plan.record_call_transfers(op1, vec![first_transfer.clone()]);
        plan.record_call_transfers(op5, vec![second_transfer.clone()]);
        plan.record_call_transfers(op3, vec![first_transfer.clone(), second_transfer.clone()]);
        let before_transfer_change = plan.clone();
        plan.record_call_transfers(op1, vec![second_transfer.clone()]);
        assert_ne!(plan, before_transfer_change);

        assert_eq!(plan.call_transfers.len(), 3);
        assert_eq!(
            plan.call_transfers_at(op1),
            Some(std::slice::from_ref(&second_transfer))
        );
        assert_eq!(
            plan.call_transfers_at(op3),
            Some(&[first_transfer, second_transfer][..])
        );
        assert_eq!(plan.call_transfers_at(missing), None);

        let first_receipt = CompletionReceipt {
            claim: first_claim,
            argument_index: 0,
            path: Vec::new().into(),
        };
        let second_receipt = CompletionReceipt {
            claim: second_claim,
            argument_index: 2,
            path: Vec::new().into(),
        };
        plan.record_completion_receipts(op5, vec![first_receipt.clone()]);
        plan.record_completion_receipts(op1, vec![second_receipt.clone()]);
        plan.record_completion_receipts(op5, vec![second_receipt.clone()]);

        assert_eq!(plan.completion_receipts.len(), 2);
        assert_eq!(
            plan.completion_receipts_at(op1),
            Some(std::slice::from_ref(&second_receipt))
        );
        assert_eq!(
            plan.completion_receipts_at(op5),
            Some(std::slice::from_ref(&second_receipt))
        );
        assert_eq!(plan.completion_receipts_at(missing), None);
    }

    #[test]
    fn claims_plan_site_tables_promote_past_inline_threshold() {
        let mut plan = ClaimsPlan::default();
        for raw_id in (1u64..=32u64).rev() {
            let site = InvocationSite::Operation(OperationId::new(raw_id).expect("nonzero op"));
            let claim = ClaimId::new(raw_id).expect("nonzero claim");
            plan.record_call_transfers(
                site,
                vec![ClaimTransfer {
                    claim,
                    argument_index: u32::try_from(raw_id).unwrap(),
                    path: Vec::new().into(),
                }],
            );
            plan.record_frontier(site, &ClaimsState::default());
            plan.record_released_claim(site, claim);
            plan.mark_unreachable(site);
        }
        assert!(plan.call_transfers.rows.is_promoted());
        assert!(plan.frontiers.rows.is_promoted());
        assert!(plan.released_claims.rows.is_promoted());
        assert!(plan.unreachable.rows.is_promoted());
        for raw_id in 1u64..=32u64 {
            let site = InvocationSite::Operation(OperationId::new(raw_id).expect("nonzero op"));
            let rows = plan.call_transfers_at(site).expect("site present");
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].argument_index, u32::try_from(raw_id).unwrap());
            assert!(plan.call_frontier(site).is_some());
            assert_eq!(
                plan.released_claim_at(site),
                Some(ClaimId::new(raw_id).expect("nonzero claim"))
            );
            assert!(plan.call_is_unreachable(site));
        }
        let absent = InvocationSite::Operation(OperationId::new(99).expect("nonzero op"));
        assert_eq!(plan.call_transfers_at(absent), None);
        assert_eq!(plan.call_frontier(absent), None);
        assert_eq!(plan.released_claim_at(absent), None);
        assert!(!plan.call_is_unreachable(absent));
    }

    #[test]
    fn call_frontiers_share_locations_until_relocation() {
        let site = |id| InvocationSite::Operation(OperationId::new(id).unwrap());
        let identity = ClaimId::new(1).unwrap();
        let from = PlaceId::new(1).unwrap();
        let to = PlaceId::new(2).unwrap();
        let mut state = ClaimsState {
            claim_ids: Arc::from([identity]),
            place_ids: Arc::from([from, to]),
            ..Default::default()
        };
        let mut plan = ClaimsPlan::default();
        plan.record_frontier(site(1), &state);
        state
            .put(ClaimLocation {
                identity,
                place: from,
                path: vec![Path::FixedIndex(4)],
            })
            .unwrap();
        plan.record_frontier(site(2), &state);
        plan.record_frontier(site(3), &state);
        state
            .relocate_from(
                &StructuralArgument::whole(from, StructuralAccess::Owned),
                to,
                &[Path::FixedIndex(3)],
            )
            .unwrap();
        plan.record_frontier(site(4), &state);
        drop(state);

        assert!(plan.call_frontier(site(1)).unwrap().is_empty());
        let [first] = plan.call_frontier(site(2)).unwrap() else {
            panic!("expected one claim")
        };
        let [next] = plan.call_frontier(site(3)).unwrap() else {
            panic!("expected one claim")
        };
        let [moved] = plan.call_frontier(site(4)).unwrap() else {
            panic!("expected one claim")
        };
        assert!(Arc::ptr_eq(first, next));
        assert_eq!(first.identity, identity);
        assert_eq!(first.place, from);
        assert_eq!(first.path, [Path::FixedIndex(4)]);
        assert_eq!(moved.identity, identity);
        assert_eq!(moved.place, to);
        assert_eq!(moved.path, [Path::FixedIndex(3), Path::FixedIndex(4)]);
    }

    #[test]
    fn resident_claims_use_roster_slots_and_reuse_words_after_errors() {
        let claim = |raw| ClaimId::new(raw).unwrap();
        let sparse = claim(u64::MAX);
        let place = PlaceId::new(1).unwrap();
        let mut state = ClaimsState {
            claim_ids: (1..=64).map(claim).chain([claim(256), sparse]).collect(),
            place_ids: Arc::from([place]),
            ..Default::default()
        };
        let mut words = Arc::default();
        let installed = [claim(1), claim(64), claim(256), sparse];
        state
            .check_resident_claims([].into_iter(), &mut words)
            .unwrap();
        assert!(words.is_empty());
        state
            .check_resident_claims(installed.into_iter(), &mut words)
            .unwrap();
        assert_eq!(words.len(), 2);
        let storage = words.as_ptr();
        state
            .put(ClaimLocation {
                identity: sparse,
                place,
                path: Vec::new(),
            })
            .unwrap();
        assert!(matches!(
            state.check_resident_claims(installed.into_iter(), &mut words),
            Err(Error::Malformed {
                detail: "a logical claim is live in both resident and local storage",
                ..
            })
        ));
        assert!(matches!(
            state.check_resident_claims([sparse, claim(256), sparse].into_iter(), &mut words),
            Err(Error::Malformed {
                detail: "two resident fields hold the same logical claim",
                ..
            })
        ));
        assert!(
            state
                .check_resident_claims([claim(65)].into_iter(), &mut words)
                .is_err()
        );
        state.retire_assembly_disposed(place);
        state
            .check_resident_claims(installed.into_iter(), &mut words)
            .unwrap();
        assert_eq!(storage, words.as_ptr());
    }

    #[test]
    fn seen_claim_ids_handles_dense_word_boundaries_and_sparse_overflow() {
        let mut seen = SeenClaimIds::default();
        for raw_id in [1u64, 64, 65, 128, 129, 65_536] {
            let id = ClaimId::new(raw_id).expect("nonzero claim");
            assert!(seen.insert(id));
            assert!(!seen.insert(id));
        }
        for offset in (0u64..32).rev() {
            let id = ClaimId::new(100_000 + offset * 13).expect("nonzero claim");
            assert!(seen.insert(id));
            assert!(!seen.insert(id));
        }
        for offset in 0u64..32 {
            let id = ClaimId::new(100_000 + offset * 13).expect("nonzero claim");
            assert!(!seen.insert(id));
        }
    }

    #[test]
    fn sparse_claims_state_relocate_partial_take_equality_and_rejections() {
        let claim = |raw| ClaimId::new(raw).expect("nonzero claim");
        let place = |raw| PlaceId::new(raw).expect("nonzero place");
        let field = |raw| Path::Field(terminal_psi::TerminalIdentityIndex(raw));

        let mut state = ClaimsState {
            claim_ids: Arc::from([claim(1), claim(2), claim(3), claim(4)]),
            place_ids: Arc::from([place(1), place(2), place(3)]),
            ..Default::default()
        };
        // Place lower ClaimId in higher PlaceId to verify frontier sorting by ClaimId.
        state
            .put(ClaimLocation {
                identity: claim(3),
                place: place(1),
                path: vec![field(1)],
            })
            .unwrap();
        state
            .put(ClaimLocation {
                identity: claim(4),
                place: place(1),
                path: vec![field(2)],
            })
            .unwrap();
        state
            .put(ClaimLocation {
                identity: claim(1),
                place: place(2),
                path: Vec::new(),
            })
            .unwrap();

        // Duplicate live identity and overlapping path fail closed.
        assert!(
            state
                .put(ClaimLocation {
                    identity: claim(1),
                    place: place(3),
                    path: Vec::new(),
                })
                .is_err()
        );
        assert!(
            state
                .put(ClaimLocation {
                    identity: claim(2),
                    place: place(1),
                    path: vec![field(1), field(9)],
                })
                .is_err()
        );
        // Undeclared identity and place fail closed.
        assert!(
            state
                .put(ClaimLocation {
                    identity: claim(99),
                    place: place(3),
                    path: Vec::new(),
                })
                .is_err()
        );
        assert!(
            state
                .put(ClaimLocation {
                    identity: claim(2),
                    place: place(99),
                    path: Vec::new(),
                })
                .is_err()
        );

        // Frontier records live claims in ascending ClaimId order regardless of place slots.
        let site = InvocationSite::Operation(OperationId::new(7).expect("nonzero op"));
        let mut plan = ClaimsPlan::default();
        plan.record_frontier(site, &state);
        let frontier_ids: Vec<ClaimId> = plan
            .call_frontier(site)
            .expect("frontier present")
            .iter()
            .map(|entry| entry.identity)
            .collect();
        assert_eq!(frontier_ids, vec![claim(1), claim(3), claim(4)]);

        // PartialEq holds for both pointer-equal and separately-allocated identical rosters.
        let mut distinct_roster = state.clone();
        distinct_roster.claim_ids = Arc::from([claim(1), claim(2), claim(3), claim(4)]);
        distinct_roster.place_ids = Arc::from([place(1), place(2), place(3)]);
        assert_eq!(state, distinct_roster);

        // Partial take_at preserves remaining claims and exact order.
        let moved = state.take_at(place(1), |loc| loc.path == [field(1)]);
        assert_eq!(moved.len(), 1);
        assert_eq!(moved[0].identity, claim(3));
        assert_ne!(state, distinct_roster);
        let remaining_at_1: Vec<ClaimId> = state.at(place(1)).map(|loc| loc.identity).collect();
        assert_eq!(remaining_at_1, vec![claim(4)]);

        // Split-claim relocation fails closed without mutating state.
        let before_split = state.clone();
        assert!(
            state
                .relocate_from(
                    &StructuralArgument {
                        place: place(2),
                        path: vec![field(5)].into(),
                        access: StructuralAccess::Owned,
                    },
                    place(3),
                    &[],
                )
                .is_err()
        );
        assert_eq!(state, before_split);

        // Whole relocation updates place and preserves ClaimId identity.
        state
            .relocate_from(
                &StructuralArgument::whole(place(2), StructuralAccess::Owned),
                place(3),
                &[field(8)],
            )
            .unwrap();
        assert!(!state.has_claims_at(place(2)));
        let moved_to_3: Vec<(ClaimId, Vec<Path>)> = state
            .at(place(3))
            .map(|loc| (loc.identity, loc.path.clone()))
            .collect();
        assert_eq!(moved_to_3, vec![(claim(1), vec![field(8)])]);
    }

    #[test]
    fn projected_entry_sum_requires_one_complete_original_field() {
        let input = PlaceId::new(1).unwrap();
        let temporary = PlaceId::new(2).unwrap();
        let field = |index| Path::Field(terminal_psi::TerminalIdentityIndex(index));
        let first = semantic_vocabulary::StructuralCaseId::new(1).unwrap();
        let second = semantic_vocabulary::StructuralCaseId::new(2).unwrap();
        let expected: [Arc<[Path]>; 2] = [
            Arc::from([Path::Case(first), field(3)]),
            Arc::from([Path::Case(second), field(3)]),
        ];
        let entries: Vec<_> = (0..4)
            .map(|index| {
                let mut path = vec![field(1 + index / 2)];
                path.extend_from_slice(&expected[(index % 2) as usize]);
                EntryClaim {
                    input,
                    path: path.into(),
                    claim: ClaimId::new(u64::from(index) + 1).unwrap(),
                }
            })
            .collect();
        let mut state = ClaimsState {
            claim_ids: entries.iter().map(|row| row.claim).collect(),
            place_ids: Arc::from([input, temporary]),
            ..Default::default()
        };
        for row in &entries {
            state
                .put(ClaimLocation {
                    identity: row.claim,
                    place: input,
                    path: row.path.to_vec(),
                })
                .unwrap();
        }
        let mut source = StructuralArgument::whole(input, StructuralAccess::Owned);
        source.path = vec![field(1)].into();
        assert!(state.matches_entry_projection(&source, &entries, &expected));
        state.relocate_from(&source, temporary, &[]).unwrap();
        let moved = StructuralArgument::whole(temporary, StructuralAccess::Owned);
        assert!(state.matches_entry_projection(&moved, &entries, &expected));
        let mut wrong_case = entries.clone();
        wrong_case[1].path = vec![field(1), Path::Case(first), field(3)].into();
        assert!(!state.matches_entry_projection(&moved, &wrong_case, &expected));
        state.select_case(temporary, &[], first);
        assert!(!state.matches_entry_projection(&moved, &entries, &expected));
        assert_eq!(state.at(input).count(), 2);
        assert_eq!(
            state.at(temporary).next().unwrap().identity,
            entries[0].claim
        );
        // Same paths, but the second claim came from the sibling field.
        let mut sibling = StructuralArgument::whole(input, StructuralAccess::Owned);
        sibling.path = vec![field(2), Path::Case(second)].into();
        state
            .relocate_from(&sibling, temporary, &[Path::Case(second)])
            .unwrap();
        assert_eq!(state.at(temporary).count(), 2);
        assert!(!state.matches_entry_projection(&moved, &entries, &expected));
    }

    #[test]
    fn guarded_binding_projection_accepts_relocated_and_projected_results_and_fails_closed() {
        let call_result_place = PlaceId::new(1).unwrap();
        let relocated_local = PlaceId::new(2).unwrap();
        let second_call_place = PlaceId::new(3).unwrap();
        let field = |index| Path::Field(terminal_psi::TerminalIdentityIndex(index));
        let first_case = semantic_vocabulary::StructuralCaseId::new(1).unwrap();
        let second_case = semantic_vocabulary::StructuralCaseId::new(2).unwrap();
        let expected: [Arc<[Path]>; 2] = [
            Arc::from([Path::Case(first_case), field(5)]),
            Arc::from([Path::Case(second_case), field(5)]),
        ];
        // A call returning a record with two sibling sum fields (`field(1)` and `field(2)`),
        // stored out of ascending ClaimId order to exercise verified-mode order independence.
        let bindings = vec![
            Binding {
                claim: ClaimId::new(2).unwrap(),
                path: Arc::from([field(1), Path::Case(second_case), field(5)]),
            },
            Binding {
                claim: ClaimId::new(1).unwrap(),
                path: Arc::from([field(1), Path::Case(first_case), field(5)]),
            },
            Binding {
                claim: ClaimId::new(3).unwrap(),
                path: Arc::from([field(2), Path::Case(first_case), field(5)]),
            },
            Binding {
                claim: ClaimId::new(4).unwrap(),
                path: Arc::from([field(2), Path::Case(second_case), field(5)]),
            },
        ];
        let other_call_claim = ClaimId::new(5).unwrap();
        let mut state = ClaimsState {
            claim_ids: Arc::from([
                ClaimId::new(1).unwrap(),
                ClaimId::new(2).unwrap(),
                ClaimId::new(3).unwrap(),
                ClaimId::new(4).unwrap(),
                other_call_claim,
            ]),
            place_ids: Arc::from([call_result_place, relocated_local, second_call_place]),
            ..Default::default()
        };
        for binding in &bindings {
            state
                .put(ClaimLocation {
                    identity: binding.claim,
                    place: call_result_place,
                    path: binding.path.to_vec(),
                })
                .unwrap();
        }
        state
            .put(ClaimLocation {
                identity: other_call_claim,
                place: second_call_place,
                path: vec![Path::Case(second_case), field(5)],
            })
            .unwrap();

        // Direct field projection out of the call result succeeds.
        let mut projected_field =
            StructuralArgument::whole(call_result_place, StructuralAccess::Owned);
        projected_field.path = vec![field(1)].into();
        assert!(state.matches_binding_projection(&projected_field, &bindings, &expected));

        // Relocating the projected sum to another local preserves intact guardedness.
        state
            .relocate_from(&projected_field, relocated_local, &[])
            .unwrap();
        let relocated = StructuralArgument::whole(relocated_local, StructuralAccess::Owned);
        assert!(state.matches_binding_projection(&relocated, &bindings, &expected));

        // Narrowing to one case makes the full-catalogue check return false.
        state.select_case(relocated_local, &[], first_case);
        assert!(!state.matches_binding_projection(&relocated, &bindings, &expected));

        // Mixing the remaining first_case claim with a second_case claim from a different call
        // must fail closed even though all expected paths are present.
        let mut other_arg = StructuralArgument::whole(second_call_place, StructuralAccess::Owned);
        other_arg.path = vec![Path::Case(second_case)].into();
        state
            .relocate_from(&other_arg, relocated_local, &[Path::Case(second_case)])
            .unwrap();
        assert_eq!(state.at(relocated_local).count(), 2);
        assert!(!state.matches_binding_projection(&relocated, &bindings, &expected));
    }

    #[test]
    fn selecting_a_known_result_filters_claims_even_with_one_payload_case() {
        let inactive = semantic_vocabulary::StructuralCaseId::new(1).unwrap();
        let active = semantic_vocabulary::StructuralCaseId::new(2).unwrap();
        let place = PlaceId::new(1).unwrap();
        let identity = ClaimId::new(1).unwrap();
        for selected in [inactive, active] {
            let mut state = ClaimsState {
                claim_ids: Arc::from([identity]),
                place_ids: Arc::from([place]),
                ..Default::default()
            };
            state
                .put(ClaimLocation {
                    identity,
                    place,
                    path: vec![
                        Path::Case(active),
                        Path::Field(terminal_psi::TerminalIdentityIndex(1)),
                    ],
                })
                .unwrap();
            state.select_case(place, &[], selected);
            assert_eq!(
                state.at(place).next().map(|claim| claim.identity),
                (selected == active).then_some(identity)
            );
        }
    }

    #[test]
    fn put_batch_matches_sequential_put_and_fails_closed_without_mutation() {
        let claim = |raw: u64| ClaimId::new(raw).expect("nonzero claim");
        let place = |raw: u64| PlaceId::new(raw).expect("nonzero place");
        let field = |raw: u32| Path::Field(terminal_psi::TerminalIdentityIndex(raw));

        let total_claims: u64 = 64;
        let claim_ids: Arc<[ClaimId]> =
            Arc::from((1..=total_claims).map(claim).collect::<Vec<_>>());
        let place_ids: Arc<[PlaceId]> = Arc::from([place(1), place(2), place(3)]);

        // Large batch across multiple places matches sequential `put` identically.
        let mut sequential = ClaimsState {
            claim_ids: Arc::clone(&claim_ids),
            place_ids: Arc::clone(&place_ids),
            ..Default::default()
        };
        let mut batched = ClaimsState {
            claim_ids: Arc::clone(&claim_ids),
            place_ids: Arc::clone(&place_ids),
            ..Default::default()
        };
        let mut batch = Vec::new();
        for index in 0..total_claims {
            let target_place = place((index % 2) + 1);
            let location = ClaimLocation {
                identity: claim(index + 1),
                place: target_place,
                path: vec![field((index / 2 + 1) as u32), field(1)],
            };
            sequential.put(location.clone()).unwrap();
            batch.push(location);
        }
        // Reverse order exercises the unsorted path-overlap and live-slot sort paths.
        batch.reverse();
        batched.put_batch(batch).unwrap();
        assert_eq!(batched, sequential);

        // Zero-allocation `matches_bindings` agrees on exact match and fails closed on mismatch.
        let expected_at_1: Vec<Binding> = batched
            .at(place(1))
            .map(|loc| Binding {
                claim: loc.identity,
                path: Arc::from(loc.path.as_slice()),
            })
            .collect();
        assert!(batched.matches_bindings(place(1), &expected_at_1));
        assert!(!batched.matches_bindings(place(2), &expected_at_1));
        let mut mutated = expected_at_1.clone();
        mutated[0].path = Arc::from([field(99)]);
        assert!(!batched.matches_bindings(place(1), &mutated));

        // Fail-closed checks: errors must leave `ClaimsState` completely unchanged.
        let mut state = ClaimsState {
            claim_ids: Arc::from((1..=6).map(claim).collect::<Vec<_>>()),
            place_ids,
            ..Default::default()
        };
        state
            .put_batch(vec![
                ClaimLocation {
                    identity: claim(1),
                    place: place(1),
                    path: vec![field(1), field(2)],
                },
                ClaimLocation {
                    identity: claim(2),
                    place: place(2),
                    path: vec![field(3)],
                },
            ])
            .unwrap();
        let snapshot = state.clone();

        // Duplicate live identity.
        assert!(
            state
                .put_batch(vec![
                    ClaimLocation {
                        identity: claim(3),
                        place: place(1),
                        path: vec![field(4)],
                    },
                    ClaimLocation {
                        identity: claim(1),
                        place: place(2),
                        path: vec![field(5)],
                    },
                ])
                .is_err()
        );
        assert_eq!(state, snapshot);

        // Intra-batch duplicate identity.
        assert!(
            state
                .put_batch(vec![
                    ClaimLocation {
                        identity: claim(3),
                        place: place(1),
                        path: vec![field(4)],
                    },
                    ClaimLocation {
                        identity: claim(3),
                        place: place(2),
                        path: vec![field(5)],
                    },
                ])
                .is_err()
        );
        assert_eq!(state, snapshot);

        // Prefix overlap against an existing live path.
        assert!(
            state
                .put_batch(vec![
                    ClaimLocation {
                        identity: claim(3),
                        place: place(1),
                        path: vec![field(4)],
                    },
                    ClaimLocation {
                        identity: claim(4),
                        place: place(1),
                        path: vec![field(1)],
                    },
                ])
                .is_err()
        );
        assert_eq!(state, snapshot);

        // Intra-batch prefix overlap on the same place.
        assert!(
            state
                .put_batch(vec![
                    ClaimLocation {
                        identity: claim(3),
                        place: place(3),
                        path: vec![field(7), field(1)],
                    },
                    ClaimLocation {
                        identity: claim(4),
                        place: place(3),
                        path: vec![field(7)],
                    },
                ])
                .is_err()
        );
        assert_eq!(state, snapshot);

        // Undeclared place.
        assert!(
            state
                .put_batch(vec![
                    ClaimLocation {
                        identity: claim(3),
                        place: place(1),
                        path: vec![field(4)],
                    },
                    ClaimLocation {
                        identity: claim(4),
                        place: place(99),
                        path: vec![field(1)],
                    },
                ])
                .is_err()
        );
        assert_eq!(state, snapshot);
    }
}
