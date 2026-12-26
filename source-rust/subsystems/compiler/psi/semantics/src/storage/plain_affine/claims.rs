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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct LiveClaimSlot {
    place_slot: u32,
    claim_slot: u32,
}

// Slots come from the declared claim and place rosters, never from the largest
// supplied identity. Live `(place_slot, claim_slot)` pairs are kept in one flat
// sorted table so cloning a claim frontier copies a single contiguous buffer.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ClaimsState {
    claim_ids: Arc<[ClaimId]>, // Sorted unique declared ClaimIds for this machine; defines dense claim slots.
    place_ids: Arc<[PlaceId]>, // Sorted unique declared PlaceIds for this machine; defines dense place slots.
    claims: Vec<Option<Arc<ClaimLocation>>>, // Indexed by claim slot; `Some` iff that claim is currently live in local storage.
    place_claims: Vec<LiveClaimSlot>, // Sorted `(place_slot, claim_slot)` pairs mirroring live entries in `claims`.
    /// Array fields vacated at a runtime index. Their claims retired with the
    /// take; the store that closes the vacancy re-issues them.
    windows: Vec<(PlaceId, Vec<Path>)>,
}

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
    backing, fresh, is_disposable_type_parameter, prepare_loan_completions, publish_entry_claims,
    validate_binding_paths, validate_bindings,
};
pub use plan_and_catalogues::{publish_callable_claims, publish_contract_claims};

#[derive(Clone, Debug)]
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

    fn keys(&self) -> impl Iterator<Item = K> + '_ {
        self.entries.iter().map(|&(key, _)| key)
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

const SITE_TABLE_INLINE_LIMIT: usize = 16;
const EMPTY_SITE_SLOT: u32 = u32::MAX;

fn encode_site_slot(row_position: usize) -> u32 {
    u32::try_from(row_position)
        .ok()
        .filter(|&slot| slot != EMPTY_SITE_SLOT)
        .expect("site table row index fits in u32 slot")
}

#[inline]
fn invocation_site_hash(site: InvocationSite) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(site)
}

/// Flat inline-16-to-open-addressed table keyed by `InvocationSite`.
#[derive(Clone, Debug)]
pub struct SiteTable<V> {
    rows: Vec<(InvocationSite, V)>,
    slots: Option<Arc<[u32]>>,
}

impl<V> Default for SiteTable<V> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            slots: None,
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

    fn find_row_position(&self, site: InvocationSite) -> Option<usize> {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (invocation_site_hash(site) as usize) & mask;
            loop {
                let slot_value = slots[slot_position];
                if slot_value == EMPTY_SITE_SLOT {
                    return None;
                }
                let row_position = slot_value as usize;
                if self.rows[row_position].0 == site {
                    return Some(row_position);
                }
                slot_position = (slot_position + 1) & mask;
            }
        } else {
            self.rows
                .iter()
                .position(|(candidate, _)| *candidate == site)
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SITE_SLOT; slot_count];
        let mask = slot_count - 1;
        for (row_position, (candidate, _)) in self.rows.iter().enumerate() {
            let mut slot_position = (invocation_site_hash(*candidate) as usize) & mask;
            while slots[slot_position] != EMPTY_SITE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = encode_site_slot(row_position);
        }
        self.slots = Some(Arc::from(slots));
    }

    fn index_new_row(&mut self, row_position: usize) {
        if let Some(slots_arc) = &mut self.slots {
            let slot_count = slots_arc.len();
            if self.rows.len() * 2 >= slot_count {
                let next_slot_count = slot_count * 2;
                self.rebuild_slots(next_slot_count);
                return;
            }
            if let Some(slots) = Arc::get_mut(slots_arc) {
                let mask = slot_count - 1;
                let mut slot_position =
                    (invocation_site_hash(self.rows[row_position].0) as usize) & mask;
                while slots[slot_position] != EMPTY_SITE_SLOT {
                    slot_position = (slot_position + 1) & mask;
                }
                slots[slot_position] = encode_site_slot(row_position);
            } else {
                self.rebuild_slots(slot_count);
            }
        } else if self.rows.len() > SITE_TABLE_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }

    pub fn contains(&self, site: InvocationSite) -> bool {
        self.find_row_position(site).is_some()
    }

    pub fn get(&self, site: InvocationSite) -> Option<&V> {
        let row_position = self.find_row_position(site)?;
        Some(&self.rows[row_position].1)
    }

    pub fn insert(&mut self, site: InvocationSite, value: V) {
        if let Some(row_position) = self.find_row_position(site) {
            self.rows[row_position].1 = value;
            return;
        }
        let row_position = self.rows.len();
        self.rows.push((site, value));
        self.index_new_row(row_position);
    }
}

#[derive(Clone, Debug, Default)]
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
    paths: Option<Vec<Vec<Path>>>,
}
/// Lifetime-free module-wide claim type roster and lazily populated per-type
/// claim path tables, built once per `ModuleAnalyses` and shared across all
/// machines in parallel (and across `ReusableModuleAnalyses` epochs).
pub(crate) struct SharedClaimCatalogue {
    sorted_entries: Arc<[(StructuralTypeId, usize)]>, // Strictly sorted `(id, declaration_index)` aligned with `paths_by_slot`.
    paths_by_slot: Arc<[std::sync::OnceLock<Result<Arc<[Vec<Path>]>, Error>>]>,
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

        let c1 = ClaimId::new(10).expect("nonzero claim");
        let c2 = ClaimId::new(20).expect("nonzero claim");
        let t1 = ClaimTransfer {
            claim: c1,
            argument_index: 0,
            path: Vec::new(),
        };
        let t2 = ClaimTransfer {
            claim: c2,
            argument_index: 1,
            path: Vec::new(),
        };
        plan.record_call_transfers(op1, vec![t1.clone()]);
        plan.record_call_transfers(op5, vec![t2.clone()]);
        plan.record_call_transfers(op3, vec![t1.clone(), t2.clone()]);
        plan.record_call_transfers(op1, vec![t2.clone()]);

        assert_eq!(plan.call_transfers.len(), 3);
        assert_eq!(plan.call_transfers_at(op1), Some(std::slice::from_ref(&t2)));
        assert_eq!(plan.call_transfers_at(op3), Some(&[t1, t2][..]));
        assert_eq!(plan.call_transfers_at(missing), None);

        let r1 = CompletionReceipt {
            claim: c1,
            argument_index: 0,
            path: Vec::new(),
        };
        let r2 = CompletionReceipt {
            claim: c2,
            argument_index: 2,
            path: Vec::new(),
        };
        plan.record_completion_receipts(op5, vec![r1.clone()]);
        plan.record_completion_receipts(op1, vec![r2.clone()]);
        plan.record_completion_receipts(op5, vec![r2.clone()]);

        assert_eq!(plan.completion_receipts.len(), 2);
        assert_eq!(
            plan.completion_receipts_at(op1),
            Some(std::slice::from_ref(&r2))
        );
        assert_eq!(
            plan.completion_receipts_at(op5),
            Some(std::slice::from_ref(&r2))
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
                    path: Vec::new(),
                }],
            );
            plan.record_frontier(site, &ClaimsState::default());
            plan.record_released_claim(site, claim);
            plan.mark_unreachable(site);
        }
        assert!(plan.call_transfers.slots.is_some());
        assert!(plan.frontiers.slots.is_some());
        assert!(plan.released_claims.slots.is_some());
        assert!(plan.unreachable.slots.is_some());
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
            claims: vec![None],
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
            claims: vec![None; 66],
            ..Default::default()
        };
        let mut words = Box::default();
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
}
