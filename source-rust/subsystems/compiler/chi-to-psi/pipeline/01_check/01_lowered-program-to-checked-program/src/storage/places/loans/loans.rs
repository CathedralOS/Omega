// Loan formation, ancestry, and conflict checking for one machine: we recompute
// every `Loan` obligation row the lowered form owes (`formed`), authenticate it
// against `tables.obligations`, and judge whether each loan may be formed and
// held without conflicting with concurrent loans or storage uses
// (`loans_with_index_proof`).
//
// Loans come in three lifetimes:
// - call-duration loans, formed for a call's borrowed structural arguments and
//   released when the call returns (never live on an edge);
// - terminal-transfer loans, formed for a no-normal call and consumed once on
//   its outgoing edge (`state_contracts.md`);
// - retained loans, kept live after formation by transported descriptors — a
//   reference/view formation op, a successor-edge borrow, or a call result
//   retaining a narrower region (which gets its own `Loan` row while the
//   argument's own loan ends at call return).
//
// Each loan's provenance is normalized into `LoanRegion` (storage `Backing`,
// sorted immutable program-image literals, and optional provider permission) so
// coverage (`covered_by`) and conflict checks (`competing_borrows`) compose
// uniformly across single-parent and branch-joined `Lender::Selected` loans.
// In `loans_with_index_proof`, we trim dead address headers, authenticate
// immediate parents (`parents`), check successor borrows and return completions,
// extend lifetimes for projected runtime callables (`retain_projected_callables`),
// propagate child lifetimes upward to ancestors (`retain_ancestors`), build
// `PostRetentionLoanIndex` and `CleanupCohorts`, and finally check every loan
// against concurrent earlier loans and retained-loan storage uses.

// Scope boundary: loan descent, access attenuation, temporal containment, and
// restoration are resource judgments, not propositions (`loans.md`), so they
// emit no proof evidence. Missing immediate-parent or returned-call
// correspondence fails closed rather than degrading to a call-duration loan,
// and any `Loan` row in `tables` not owed by the lowered form (or owed
// elsewhere) is refused as `ForeignIdentity`. Two compile-error conflicts
// refuse as `RefusalReason::Conflict`: overlapping concurrent loans where
// either is exclusive (`places::overlap`, unless proved distinct by
// `IndexOracle`), and an exclusive reborrow of a shared parent without a
// checked mutability upgrade.

mod formation;

mod ancestry;
mod conflicts;
mod projected_callables;
mod site_effects;
mod sources;
#[cfg(test)]
mod tests;
use language_core::ReferenceAccess;
use semantic_vocabulary::{EdgeId, MachineId, ObligationId, PlaceId};
use site_effects::{ActiveLoanIndex, PostRetentionLoanIndex, PreparedSiteEffects, holds};
use terminal_check_tables::edges::Fate;
use terminal_check_tables::obligations::{Lender, ObligationKind};
use terminal_check_tables::{
    Checked, Construct, InvocationId, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::StructuralAccess;
use terminal_semantics::descriptor_lifetimes::DescriptorSteps;
use terminal_semantics::descriptor_lifetimes::{
    DescriptorFlowStep, DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
};
use terminal_semantics::descriptor_results::FlatIdSet;

use super::{Backing, Storage, index};

/// Each formation consumes one row at its exact point, place and access.
struct LoanOccurrences {
    rows: Vec<(
        (
            ProgramPoint,
            terminal_check_tables::ExactPlaceId,
            ReferenceAccess,
        ),
        ObligationId,
        Lender,
    )>,
    next: Vec<usize>,
}

impl LoanOccurrences {
    fn new(tables: &MachineTables) -> Self {
        let mut rows = tables
            .obligations
            .iter()
            .filter_map(|(id, row)| {
                let ObligationKind::Loan {
                    captured,
                    access,
                    lender,
                } = row.kind
                else {
                    return None;
                };
                Some(((row.created_at, captured, access), id, lender))
            })
            .collect::<Vec<_>>();
        if rows.len() > 1 && !rows.is_sorted_by_key(|row| (row.0, row.1)) {
            rows.sort_unstable_by_key(|row| (row.0, row.1));
        }
        let next = (0..rows.len()).collect();
        Self { rows, next }
    }

    fn take(
        &mut self,
        point: ProgramPoint,
        place: terminal_check_tables::ExactPlaceId,
        access: ReferenceAccess,
    ) -> Option<(ObligationId, Lender)> {
        let key = (point, place, access);
        let first = self.rows.partition_point(|row| row.0 < key);
        let next = self.next.get_mut(first)?;
        let &(found, id, lender) = self.rows.get(*next)?;
        if found != key {
            return None;
        }
        *next += 1;
        Some((id, lender))
    }

    fn first_unclaimed(&self) -> Option<ObligationId> {
        let mut first = 0;
        self.rows
            .chunk_by(|first, second| first.0 == second.0)
            .filter_map(|group| {
                let unclaimed = group.get(self.next[first] - first).map(|row| row.1);
                first += group.len();
                unclaimed
            })
            .min()
    }
}

pub use terminal_check_tables::LoanConflict;

/// A retained loan has one known holder at the conflicting operation. An
/// address with a dynamic path may have no printable static field location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RetainedAccess {
    pub(crate) holder: DescriptorLocation,
    pub(crate) target: Option<DescriptorLocation>,
}

/// A loan that may not be formed: its row, optional call invocation and
/// argument position. A persistent reference has its own formation operation
/// and no fabricated invocation. `with` names an earlier conflicting position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConflictingLoan {
    pub loan: ObligationId,
    pub invocation: Option<InvocationId>,
    pub position: usize,
    pub with: Option<usize>,
    pub earlier_loan: Option<ObligationId>,
    pub(crate) retained_access: Option<RetainedAccess>,
    pub conflict: LoanConflict,
    pub at: Construct,
}

/// One loan the lowered form forms, as recomputed from its actual occurrence.
struct Formed {
    /// Storage permission carried directly from a dominating block input
    /// into this invocation. Only comparable within that same call.
    call_input: Option<(semantic_vocabulary::BlockId, PlaceId)>,
    obligation: ObligationId,
    invocation: Option<InvocationId>,
    position: usize,
    access: ReferenceAccess,
    lineage: LoanRegion,
    /// For a reborrow, the access of the formal it reborrows.
    parent: Option<ReferenceAccess>,
    lender: Lender,
    selected_parents: std::sync::Arc<[ObligationId]>,
    from: Option<terminal_semantics::descriptor_results::DescriptorContentsQuery>,
    /// Only a checked mutability-upgrade occurrence may strengthen a shared
    /// parent. Its identity and lifetime still govern every overlapping use.
    upgrades_shared: bool,
    /// Derived at this formation from the canonical source path, never a
    /// supplied acceptance marker or a property of a descriptor's shape alone.
    permitted: bool,
    /// The exact formation occurrence and its transported descriptor lifetime.
    /// A call-duration argument has no retained descriptor after its call.
    at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    /// An edge loan comes into existence only on its selected successor.
    formed_in: semantic_vocabulary::BlockId,
    lifetime: Option<terminal_semantics::descriptor_lifetimes::DescriptorLifetime>,
    /// For the narrower region a returned reference retains, the call that
    /// formed it. That call's own argument loans cover it only for the call.
    returned_by: Option<InvocationId>,
    /// For a loan an edge forms into a successor's parameter, that parameter.
    /// Until the successor first names it, the loan only reserves its storage
    /// (`reserved_before_use`).
    holder: Option<semantic_vocabulary::PlaceId>,
}

#[derive(Clone, Copy)]
enum Ancestry {
    Visiting,
    Checked(bool),
}

/// Inline `u64` bitmask state table for loan ancestry DFS (zero heap
/// allocation for `<= 64` loans, transparent growable spill for `> 64`).
struct AncestryVisited {
    visiting: super::InlineBitset,
    checked: super::InlineBitset,
    verdict: super::InlineBitset,
}

impl AncestryVisited {
    #[inline]
    const fn new() -> Self {
        Self {
            visiting: super::InlineBitset::new(),
            checked: super::InlineBitset::new(),
            verdict: super::InlineBitset::new(),
        }
    }

    #[inline]
    fn get(&self, position: usize) -> Option<Ancestry> {
        if self.checked.contains(position) {
            Some(Ancestry::Checked(self.verdict.contains(position)))
        } else if self.visiting.contains(position) {
            Some(Ancestry::Visiting)
        } else {
            None
        }
    }

    #[inline]
    fn mark_visiting(&mut self, position: usize) {
        self.visiting.insert(position);
    }

    #[inline]
    fn mark_checked(&mut self, position: usize, verdict: bool) {
        self.visiting.remove(position);
        self.checked.insert(position);
        self.verdict.set(position, verdict);
    }
}

impl Formed {
    /// Whether `self` and `other` are mutually exclusive recurring view-reborrow
    /// siblings that close each other's dynamic activation on the same recursive
    /// carrier while sharing the same external lender and access.
    fn is_recurring_sibling_of(&self, other: &Self) -> bool {
        self.invocation.is_none()
            && other.invocation.is_none()
            && self.lender == other.lender
            && self.selected_parents == other.selected_parents
            && self.access == other.access
            && self
                .lifetime
                .as_ref()
                .is_some_and(|life| life.is_recurring_sibling(other.at))
            && other
                .lifetime
                .as_ref()
                .is_some_and(|life| life.is_recurring_sibling(self.at))
    }

    /// A joined descriptor can select loans formed on different arms against
    /// exactly the same backing. If neither loan survives at the other's
    /// formation, or they are mutually exclusive recurring view-reborrow
    /// siblings, they cannot govern the same execution of the joined use.
    fn can_govern_same_use(&self, storage: &Storage, parent: &Self) -> bool {
        if self.is_recurring_sibling_of(parent) {
            return false;
        }
        if let (Some(self_storage), Some(parent_storage)) =
            (self.lineage.storage(), parent.lineage.storage())
            && !crate::places::overlap(&storage.field_overlaps, self_storage, parent_storage)
        {
            return false;
        }
        if self.formed_in != parent.formed_in
            && let (Some(self_lifetime), Some(parent_lifetime)) = (&self.lifetime, &parent.lifetime)
            && !holds(self_lifetime, &parent.at)
            && !holds(parent_lifetime, &self.at)
        {
            return false;
        }
        true
    }

    fn immediate_parents(&self) -> impl Iterator<Item = &ObligationId> {
        let single = match &self.lender {
            Lender::Loan(parent) => Some(parent),
            Lender::NativeAddress
            | Lender::Owner
            | Lender::Selected
            | Lender::Incoming
            | Lender::Provider => None,
        };
        single.into_iter().chain(self.selected_parents.iter())
    }
}

/// Action prestates are projections of the existing lifetime authority flow.
/// Cache each prefix once; no cleanup action creates a new loan occurrence.
#[derive(Default)]
struct CleanupCohort {
    surviving: FlatIdSet<DescriptorLocation>,
    authorized: FlatIdSet<DescriptorLocation>,
}
struct CleanupEntry {
    obligation: ObligationId,
    cohort: CleanupCohort,
}
#[derive(Clone, Copy)]
struct CleanupLoanSite {
    edge: EdgeId,
    block_idx: u32,
    edge_pos: u32,
    ordinal: u32,
    action_idx: u32,
}

const _: () = assert!(std::mem::size_of::<CleanupLoanSite>() == 24);

struct CleanupCohorts {
    loan_offsets: Vec<u32>, // CSR offsets per loan index into `loan_entries`; empty when no loan reaches cleanup.
    loan_entries: Vec<CleanupLoanSite>,
    action_keys: Vec<(EdgeId, u32)>, // Sorted ascending `(edge, action_ordinal)` for binary search.
    action_offsets: Vec<u32>,        // CSR offsets per action key into `action_entries`.
    action_entries: Vec<CleanupEntry>,
}

impl CleanupCohorts {
    fn from_action_entries(
        loan_count: usize,
        raw_by_loan: Vec<(u32, CleanupLoanSite)>,
        mut raw_by_action: Vec<((EdgeId, u32), CleanupEntry)>,
    ) -> Self {
        let (loan_offsets, loan_entries) = if raw_by_loan.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            let mut offsets = vec![0u32; loan_count + 1];
            for &(loan_idx, _) in &raw_by_loan {
                offsets[loan_idx as usize + 1] += 1;
            }
            for slot in 0..loan_count {
                offsets[slot + 1] += offsets[slot];
            }
            let total = offsets[loan_count] as usize;
            let mut cursor = offsets[..loan_count].to_vec();
            let placeholder = raw_by_loan[0].1;
            let mut entries = vec![placeholder; total];
            for (loan_idx, site) in raw_by_loan {
                let destination = cursor[loan_idx as usize] as usize;
                entries[destination] = site;
                cursor[loan_idx as usize] += 1;
            }
            (offsets, entries)
        };
        if raw_by_action.is_empty() {
            return Self {
                loan_offsets,
                loan_entries,
                action_keys: Vec::new(),
                action_offsets: Vec::new(),
                action_entries: Vec::new(),
            };
        }
        if raw_by_action.len() > 1 && !raw_by_action.is_sorted_by_key(|(key, _)| *key) {
            raw_by_action.sort_by_key(|(key, _)| *key);
        }
        let mut action_keys = Vec::new();
        let mut action_offsets = Vec::new();
        let mut action_entries = Vec::with_capacity(raw_by_action.len());
        for (action_key, entry) in raw_by_action {
            if action_keys.last() != Some(&action_key) {
                action_keys.push(action_key);
                action_offsets.push(action_entries.len() as u32);
            }
            action_entries.push(entry);
        }
        action_offsets.push(action_entries.len() as u32);
        Self {
            loan_offsets,
            loan_entries,
            action_keys,
            action_offsets,
            action_entries,
        }
    }

    fn sites_for_loan(&self, loan_index: usize) -> &[CleanupLoanSite] {
        if self.loan_offsets.is_empty() {
            return &[];
        }
        let start = self.loan_offsets[loan_index] as usize;
        let end = self.loan_offsets[loan_index + 1] as usize;
        &self.loan_entries[start..end]
    }

    fn entries_for_action(&self, action: (EdgeId, u32)) -> &[CleanupEntry] {
        let Ok(action_index) = self.action_keys.binary_search(&action) else {
            return &[];
        };
        let start = self.action_offsets[action_index] as usize;
        let end = self.action_offsets[action_index + 1] as usize;
        &self.action_entries[start..end]
    }
}
// Loan checking reads the analysis cache until a proof changes a store or
// an edge. A refinement must never change the canonical flow seen by other checks.
type LoanFlow = std::sync::Arc<terminal_semantics::descriptor_lifetimes::PreparedFlow>;

struct FormedLoans {
    loans: Vec<Formed>,
    header_ends: Vec<BorrowedHeaderEnd>,
    flow: Option<LoanFlow>,
}

struct BorrowedHeaderEnd {
    edge: EdgeId,
    target: DescriptorPosition,
    places: Vec<PlaceId>,
}

// An edge checks its arguments together. Two inline storage inputs
// from one entry remain separate even when back edges permute them.
fn separate_inputs(
    left: Option<(semantic_vocabulary::BlockId, PlaceId)>,
    right: Option<(semantic_vocabulary::BlockId, PlaceId)>,
) -> bool {
    matches!((left, right), (Some((block, a)), Some((other, b))) if block == other && a != b)
}

#[derive(Clone, Copy)]
pub(super) enum BorrowedResource {
    Storage,
    ViewPayload,
}

pub(super) enum ExternalReferent {
    Provider,
    Native,
}

/// Unified compositional provenance for a loan or storage effect.
///
/// Normalizes storage backings, immutable program-image literals, and admitted
/// provider permissions into a single closed representation under `join`,
/// `covered_by`, and `conflicts_with` instead of branching on ad-hoc
/// shape-keyed enum combinations.
#[derive(Debug, Clone)]
pub(super) struct LoanRegion {
    storage: Option<Backing>,
    immutable_images: std::sync::Arc<[(MachineId, PlaceId)]>, // Sorted and deduplicated for binary search in `covered_by`.
    provider: Option<StructuralAccess>,
    provider_backing: Option<Backing>, // Lifetime-bound storage owner for provider views; None fails closed on overlap.
}

struct PayloadCapture {
    region: LoanRegion,
    /// A widened window can identify its enclosing backing without naming
    /// the exact address at which an element selector would begin.
    exact: bool,
}

impl LoanRegion {
    pub(super) fn storage_only(backing: Backing) -> Self {
        Self {
            storage: Some(backing),
            immutable_images: std::sync::Arc::default(),
            provider: None,
            provider_backing: None,
        }
    }

    pub(super) fn immutable_images(mut literals: Vec<(MachineId, PlaceId)>) -> Self {
        if literals.len() > 1 {
            if !literals.is_sorted() {
                literals.sort_unstable();
            }
            literals.dedup();
        }
        Self {
            storage: None,
            immutable_images: std::sync::Arc::from(literals),
            provider: None,
            provider_backing: None,
        }
    }

    pub(super) fn provider_only(access: StructuralAccess) -> Self {
        Self {
            storage: None,
            immutable_images: std::sync::Arc::default(),
            provider: Some(access),
            provider_backing: None,
        }
    }

    pub(super) fn provider_with_backing(
        access: StructuralAccess,
        provider_backing: Option<Backing>,
    ) -> Self {
        Self {
            storage: None,
            immutable_images: std::sync::Arc::default(),
            provider: Some(access),
            provider_backing,
        }
    }

    pub(super) fn from_parts(
        storage: Option<Backing>,
        mut literals: Vec<(MachineId, PlaceId)>,
        provider: Option<StructuralAccess>,
    ) -> Self {
        if literals.len() > 1 {
            if !literals.is_sorted() {
                literals.sort_unstable();
            }
            literals.dedup();
        }
        Self {
            storage,
            immutable_images: std::sync::Arc::from(literals),
            provider,
            provider_backing: None,
        }
    }

    pub(super) fn storage(&self) -> Option<&Backing> {
        self.storage.as_ref()
    }

    pub(super) fn storage_mut(&mut self) -> Option<&mut Backing> {
        self.storage.as_mut()
    }

    pub(super) fn provider(&self) -> Option<StructuralAccess> {
        self.provider
    }

    pub(super) fn provider_backing(&self) -> Option<&Backing> {
        self.provider_backing.as_ref()
    }

    pub(super) fn is_pure_storage(&self) -> bool {
        self.storage.is_some() && self.provider.is_none() && self.immutable_images.is_empty()
    }

    pub(super) fn has_provider(&self) -> bool {
        self.provider.is_some()
    }

    pub(super) fn is_pure_immutable_images(&self) -> bool {
        self.storage.is_none() && self.provider.is_none() && !self.immutable_images.is_empty()
    }

    pub(super) fn has_immutable_images(&self) -> bool {
        !self.immutable_images.is_empty()
    }

    /// Unified inductive reborrow coverage check over compositional origins.
    ///
    /// Handles single-parent loans, branch-joined `Lender::Selected` loans,
    /// mixed provider+storage+literal joins, captured windows, runtime-indexed
    /// elements, and complete fixed-array expansions through one code path.
    pub(super) fn covered_by<E>(
        &self,
        owners: &[&Self],
        require_bijective_owners: bool,
        mut fixed_array_length: impl FnMut(&super::Lineage) -> Result<Option<u64>, E>,
        mut window_extends: impl FnMut(
            PlaceId,
            &terminal_semantics::borrowed_storage::Projection,
            &terminal_semantics::borrowed_storage::Projection,
        ) -> Result<bool, E>,
    ) -> Result<bool, E> {
        if owners.is_empty() {
            return Ok(false);
        }
        let provider_permits = |parent: StructuralAccess, child: StructuralAccess| {
            child == parent
                || (parent == StructuralAccess::MutableBorrow
                    && child == StructuralAccess::SharedBorrow)
        };
        let mut owner_matched = vec![false; owners.len()];

        // 1. Storage component: every storage region in `self` must be covered
        //    by the owners' storage regions under the unified origin algebra.
        if let Some(child_storage) = &self.storage {
            let mut owner_storages = Vec::with_capacity(owners.len());
            let mut owner_indices = Vec::with_capacity(owners.len());
            for (owner_index, owner) in owners.iter().enumerate() {
                if let Some(parent_storage) = &owner.storage {
                    owner_storages.push(parent_storage);
                    owner_indices.push(owner_index);
                }
            }
            if owner_storages.is_empty() {
                return Ok(false);
            }
            // When an owner has both provider and storage or only storage, check
            // storage coverage; bijective owner matching is enforced across all
            // components below.
            if !super::views::backing_covered_by_owners(
                child_storage,
                &owner_storages,
                false,
                &mut fixed_array_length,
                &mut window_extends,
            )? {
                return Ok(false);
            }
            if require_bijective_owners {
                for (storage_slot, &owner_index) in owner_indices.iter().enumerate() {
                    if super::views::backing_owner_covers_any(
                        owner_storages[storage_slot],
                        child_storage,
                        &mut fixed_array_length,
                        &mut window_extends,
                    )? {
                        owner_matched[owner_index] = true;
                    }
                }
            }
        }

        // 2. A mixed shared view already proved its independent provider grant
        //    at payload capture. The storage parent covers the storage alternatives.
        //    Any inherited provider permission must still attenuate, and a writable
        //    provider child always requires a matching parent permission.
        if let Some(child_provider) = self.provider {
            let mut matched_provider =
                self.storage.is_some() && child_provider == StructuralAccess::SharedBorrow;
            for (owner_index, owner) in owners.iter().enumerate() {
                if let Some(parent_provider) = owner.provider {
                    if !provider_permits(parent_provider, child_provider) {
                        return Ok(false);
                    }
                    owner_matched[owner_index] = true;
                    matched_provider = true;
                }
            }
            if !matched_provider {
                return Ok(false);
            }
        }

        // 3. Immutable image component: when `self` is purely immutable image
        //    bytes, every literal origin must appear in an owner; when joined
        //    with storage or provider atoms, immutable image bytes are static
        //    read-only data and need no parent loan.
        if self.storage.is_none() && self.provider.is_none() {
            if self.immutable_images.is_empty() {
                return Ok(false);
            }
            for origin in self.immutable_images.iter() {
                let mut matched_origin = false;
                for (owner_index, owner) in owners.iter().enumerate() {
                    if owner.immutable_images.binary_search(origin).is_ok() {
                        owner_matched[owner_index] = true;
                        matched_origin = true;
                    }
                }
                if !matched_origin {
                    return Ok(false);
                }
            }
        } else if require_bijective_owners {
            // Even in a mixed join, an immutable-image-only owner cannot be
            // silently ignored unless `self` actually carries its image bytes.
            for (owner_index, owner) in owners.iter().enumerate() {
                if owner.storage.is_none()
                    && owner.provider.is_none()
                    && !owner.immutable_images.is_empty()
                    && owner
                        .immutable_images
                        .iter()
                        .any(|origin| self.immutable_images.binary_search(origin).is_ok())
                {
                    owner_matched[owner_index] = true;
                }
            }
        }

        Ok(!require_bijective_owners || owner_matched.into_iter().all(|matched| matched))
    }
}

fn reference_access(access: StructuralAccess) -> Option<ReferenceAccess> {
    match access {
        StructuralAccess::SharedBorrow => Some(ReferenceAccess::Shared),
        StructuralAccess::MutableBorrow => Some(ReferenceAccess::Mutable),
        StructuralAccess::WriteOnlyBorrow => Some(ReferenceAccess::WriteOnly),
        StructuralAccess::Owned => None,
    }
}

fn loan_lender(source: terminal_semantics::BorrowedLoanSource) -> Lender {
    match source {
        terminal_semantics::BorrowedLoanSource::Owner => Lender::Owner,
        terminal_semantics::BorrowedLoanSource::Incoming => Lender::Incoming,
        terminal_semantics::BorrowedLoanSource::Loan(parent) => Lender::Loan(parent),
        terminal_semantics::BorrowedLoanSource::Provider => Lender::Provider,
    }
}

fn competing_borrows(
    storage: &Storage,
    left: ReferenceAccess,
    left_place: &LoanRegion,
    right: ReferenceAccess,
    right_place: &LoanRegion,
) -> Option<LoanConflict> {
    // Immutable image bytes and shared provider permissions can never be
    // borrowed exclusively.
    if (left_place.has_immutable_images()
        || left_place.provider() == Some(StructuralAccess::SharedBorrow))
        && left.is_exclusive()
        || (right_place.has_immutable_images()
            || right_place.provider() == Some(StructuralAccess::SharedBorrow))
            && right.is_exclusive()
    {
        return Some(LoanConflict::AccessExceedsParent);
    }
    // Two provider permissions with lifetime-bound linear storage owners
    // (such as `DynamicBuffer<T>::as_slice` / `as_mut_slice` over disjoint
    // `PageBuffer<T>` locals or fields) are disjoint whenever their owner
    // backings are disjoint. Unanchored provider permissions fail closed.
    if left_place.has_provider() && right_place.has_provider() {
        if let (Some(left_owner), Some(right_owner)) = (
            left_place.provider_backing(),
            right_place.provider_backing(),
        ) {
            if let Some(conflict) = competing_backing(storage, left, left_owner, right, right_owner)
            {
                return Some(conflict);
            }
        } else if let Some(conflict) = match (left.is_exclusive(), right.is_exclusive()) {
            (true, true) => Some(LoanConflict::TwiceExclusive),
            (true, false) | (false, true) => Some(LoanConflict::ExclusiveAndShared),
            _ => None,
        } {
            return Some(conflict);
        }
    }
    if let (Some(left_backing), Some(right_backing)) = (left_place.storage(), right_place.storage())
    {
        return competing_backing(storage, left, left_backing, right, right_backing);
    }
    None
}

fn competing_backing(
    storage: &Storage,
    left: ReferenceAccess,
    left_place: &Backing,
    right: ReferenceAccess,
    right_place: &Backing,
) -> Option<LoanConflict> {
    let same_address = left_place
        .native_operand
        .is_some_and(|address| right_place.native_operand == Some(address));
    if (!same_address && !crate::places::overlap(&storage.field_overlaps, left_place, right_place))
        || (!left.is_exclusive() && !right.is_exclusive())
    {
        None
    } else if left.is_exclusive() && right.is_exclusive() {
        Some(LoanConflict::TwiceExclusive)
    } else {
        Some(LoanConflict::ExclusiveAndShared)
    }
}

/// One canonical descriptor closure per machine judgment. If the module has
/// no reference-bearing storage there is no reference work; otherwise a missing closure
/// is an explicit refusal, never an empty approximation.
#[cfg(test)]
pub(crate) fn reference_graph(
    module: &terminal_psi::TerminalModule,
    machine: semantic_vocabulary::MachineId,
) -> Checked<terminal_semantics::DescriptorRows<'static>> {
    reference_graph_with_generic_calls(module, None, machine, &[], &[])
}

/// The machine's borrowed-storage closure with the module's generic calls.
///
/// `analyses`, when given over `module`, share their rows when the generic
/// calls ask for none of their own: with no nominal call types and no scoped
/// requirement address, adapting a body with the generic calls reads the
/// same inputs as adapting it with none, which is how the analyses adapt
/// their rows. Otherwise the closure is adapted for these inputs alone.
pub(crate) fn reference_graph_with_generic_calls<'r>(
    module: &terminal_psi::TerminalModule,
    analyses: Option<&'r terminal_semantics::ModuleAnalyses<'_>>,
    machine: semantic_vocabulary::MachineId,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    schemas: &[terminal_check_tables::contracts::StaticSchemaQuestion],
) -> Checked<terminal_semantics::DescriptorRows<'r>> {
    let lowered = module.machine(machine).ok_or_else(|| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            "reference closure has no exact machine",
        )
    })?;
    let contains = |root| {
        if let Some(analyses) = analyses {
            analyses
                .layout_properties()
                .has_borrowed_storage(analyses.type_index(), root)
        } else {
            terminal_psi::structural_type_has_borrowed_storage_by(
                |id| module.structural_type(id),
                root,
            )
        }
    };
    let callee_publishes_sum_write = |callee_id| {
        let Some(callee) = module.machine(callee_id) else {
            return false;
        };
        if callee.blocks.is_empty() {
            return false;
        }
        let Some(writes) = callee.contract.published_writes.as_ref() else {
            return false;
        };
        writes.iter().any(|(ordinal, fields)| {
            let Some((terminal_psi::BoundaryParameterKind::Structural, position)) =
                callee.contract.write_formal(*ordinal)
            else {
                return false;
            };
            let Some(formal) = callee.structural_parameters.get(position) else {
                return false;
            };
            let path: Vec<_> = fields
                .iter()
                .copied()
                .map(semantic_vocabulary::CanonicalStructuralPathSegment::Field)
                .collect();
            match analyses.filter(|analyses| std::ptr::eq(analyses.module(), module)) {
                Some(analyses) => terminal_semantics::canonical_structural_path_tip(
                    analyses.types(),
                    formal.structural_type,
                    &path,
                ),
                None => terminal_semantics::canonical_structural_path_tip(
                    module.types.structural_types.iter(),
                    formal.structural_type,
                    &path,
                ),
            }
            .is_some_and(|decl| decl.shape.sum_cases().is_some())
        })
    };
    let demanded = lowered
        .result
        .structural()
        .is_some_and(|result| contains(result.structural_type))
        || lowered
            .structural_parameters
            .iter()
            .any(|parameter| contains(parameter.structural_type))
        // Byte literals have declared storage even without a producing operation.
        || lowered
            .structural_places
            .iter()
            .filter_map(|place| place.kind.produced_structural_type())
            .any(contains)
        || lowered.blocks.iter().any(|block| {
            block.structural_parameters.iter().any(|parameter| {
                parameter.access != StructuralAccess::Owned || contains(parameter.structural_type)
            }) || block.operations.iter().any(|operation| {
                matches!(
                    operation.kind,
                    terminal_psi::OperationKind::EstablishReference { .. }
                        | terminal_psi::OperationKind::EstablishAccessReference { .. }
                        | terminal_psi::OperationKind::BorrowAt { .. }
                        | terminal_psi::OperationKind::UpgradeMutability { .. }
                        | terminal_psi::OperationKind::EstablishElementView { .. }
                        | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                        | terminal_psi::OperationKind::ReleaseReference { .. }
                ) || terminal_psi::direct_call_parts(&operation.kind)
                    .is_some_and(|call| callee_publishes_sum_write(call.callee))
            })
        });
    if !demanded {
        return Ok(terminal_semantics::DescriptorRows::Owned(Vec::new()));
    }
    let scoped =
        terminal_check_tables::contracts::scoped_requirement_addresses(&module.machines, schemas);
    if let Some(analyses) = analyses.filter(|analyses| std::ptr::eq(analyses.module(), module)) {
        return analyses
            .borrowed_storage_closure([machine], nominal_calls, &scoped)
            .map_err(|error| graph_refusal(module, error));
    }
    terminal_semantics::descriptor_results::terminal_borrowed_storage_graph_with_generic_calls(
        module,
        [machine],
        &[],
        nominal_calls,
        &scoped,
    )
    .map(terminal_semantics::DescriptorRows::Owned)
    .map_err(|error| graph_refusal(module, error))
}

fn graph_refusal(
    module: &terminal_psi::TerminalModule,
    error: terminal_semantics::descriptor_results::DescriptorGraphError,
) -> terminal_check_tables::Refusal {
    crate::refusal(
        crate::storage::owned_cleanup::descriptor_graph_refusal_reason(&error),
        error.machine(),
        error
            .operation(module)
            .map(Construct::Operation)
            .unwrap_or(Construct::Machine),
        &error.in_module(module),
    )
}

use terminal_semantics::plain_affine::IndexSelector;

/// Logical relation over array index selectors proved by the kernel at a cut.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum IndexRelation {
    /// Two captured index selectors denote distinct elements across points.
    Distinct,
    /// Two index selectors evaluate to the same element at this prestate.
    Equal,
    /// A selected element precedes the first element of a window.
    LessThan,
    /// Left captured endpoint is less than or equal to right captured endpoint.
    LessOrEqual,
}

pub(crate) trait IndexOracle {
    fn prove_relation(
        &mut self,
        point: ProgramPoint,
        relation: IndexRelation,
        left: IndexSelector,
        right: IndexSelector,
    ) -> Checked<bool>;

    fn prove_fixed_index(
        &mut self,
        point: ProgramPoint,
        index: semantic_vocabulary::ValueId,
        extent: u64,
    ) -> Checked<Option<u64>>;
}

impl<'a> super::Storage<'a> {
    /// Translate an error from `terminal_semantics` loan-source resolution into
    /// its semantic refusal class: borrow access conflicts, language rule
    /// violations, malformed-IR defects, or genuinely unserved semantics cases.
    pub(super) fn loan_source_refusal(&self, concerns: Construct, reason: &str) -> Refusal {
        match reason {
            "borrowed successor exceeds its original incoming access" => crate::refusal(
                RefusalReason::ConflictingLoan(LoanConflict::AccessExceedsParent),
                self.machine,
                concerns,
                reason,
            ),
            "owned view backing is not an incoming reference occurrence" => {
                crate::refusal(RefusalReason::Violation, self.machine, concerns, reason)
            }
            "reference descriptor has ambiguous immediate loan occurrences"
            | "reference descriptor has an unresolved surviving immediate loan occurrence"
            | "reference descriptor has no complete original loan correspondence"
            | "reference descriptor has no authenticated formation or incoming loan"
            | "reference descriptor has no single immediate incoming occurrence"
            | "returned reference needs the exact loans selected by its producing call"
            | "a view inside provider storage needs its own original borrow"
            | "a writable provider borrow needs its exact payload region" => {
                self.unsupported(concerns, reason)
            }
            _ => self.foreign(concerns, reason),
        }
    }

    /// Use the checked relation between the selected indices or between a
    /// captured window and one element of its backing array.
    pub(super) fn selected_cells_are_disjoint(
        &self,
        first: &Backing,
        second: &Backing,
        point: ProgramPoint,
        concerns: Construct,
        prove: &mut impl FnMut(
            ProgramPoint,
            IndexRelation,
            IndexSelector,
            IndexSelector,
        ) -> Checked<bool>,
    ) -> Checked<bool> {
        if let Some((left, right)) = first.competing_indices(second) {
            return prove(point, IndexRelation::Distinct, left, right);
        }
        for (window, cell) in [(first, second), (second, first)] {
            if let Some((point, start, end, index)) =
                self.array_window_and_element(window, cell, point, concerns)?
            {
                return Ok(prove(point, IndexRelation::LessThan, index, start)?
                    || prove(point, IndexRelation::LessOrEqual, end, index)?);
            }
        }
        Ok(false)
    }

    fn proved_distinct_elements(
        &self,
        first: &LoanRegion,
        second: &LoanRegion,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        prove: &mut impl FnMut(
            ProgramPoint,
            IndexRelation,
            IndexSelector,
            IndexSelector,
        ) -> Checked<bool>,
    ) -> Checked<bool> {
        let (true, true, Some(first_storage), Some(second_storage)) = (
            first.is_pure_storage(),
            second.is_pure_storage(),
            first.storage(),
            second.storage(),
        ) else {
            return Ok(false);
        };
        let point = self.block_point(at.0, at.1 as usize)?;
        if self.selected_cells_are_disjoint(
            first_storage,
            second_storage,
            point,
            Construct::Machine,
            prove,
        )? {
            return Ok(true);
        }
        if let Some(((left_start, left_end), (right_start, right_end), captured)) =
            first_storage.competing_windows(second_storage)
        {
            // Inline range endpoints (for example `items[2..4]`) are evaluated
            // between `EstablishMutableElementView` and `ElementViewSubslice` in
            // the same block, with only pure length/constant ops in between.
            let mut proof_pos = at;
            for captured_position in captured.into_iter().flatten() {
                if captured_position.0 == at.0 && captured_position.1 > proof_pos.1 {
                    proof_pos = captured_position;
                }
            }
            let window_point = self.block_point(proof_pos.0, proof_pos.1 as usize)?;
            if prove(
                window_point,
                IndexRelation::LessOrEqual,
                IndexSelector::Runtime(left_end),
                IndexSelector::Runtime(right_start),
            )? || prove(
                window_point,
                IndexRelation::LessOrEqual,
                IndexSelector::Runtime(right_end),
                IndexSelector::Runtime(left_start),
            )? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The verdict on every `Loan` row, and each conflict found. A loan
    /// that may be formed is `Ok`; one that may not is a `Conflict`
    /// refusal, listed once in the conflicts with what it conflicts with.
    pub(crate) fn loans_with_index_proof(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        tables: &MachineTables,
        borrow_ends: Option<&[(EdgeId, PlaceId)]>,
        prove_index: &mut (impl IndexOracle + ?Sized),
    ) -> Checked<(Vec<(ObligationId, Checked<()>)>, Vec<ConflictingLoan>)> {
        let module = analyses.module();
        self.reference_results(references, module)?;
        let FormedLoans {
            loans: mut formed,
            header_ends,
            flow,
        } = self.formed(references, analyses, tables, borrow_ends, prove_index)?;
        if formed.is_empty() && self.lowered.result.structural().is_none() {
            return Ok((Vec::new(), Vec::new()));
        }
        let addresses =
            terminal_semantics::plain_affine::borrowed_address_liveness(self.lowered, self.types)
                .map_err(|error| crate::minted::affine_refusal(self.machine, error))?;
        for loan in &mut formed {
            let Some(lifetime) = &mut loan.lifetime else {
                continue;
            };
            // A non-owning block header retains an address, not a descriptor
            // cell whose disposal must be emitted. Its future uses and every
            // child debt remain live independently of that temporary spelling.
            // Plain-affine verification still requires complete restoration.
            for positions in [&mut lifetime.authorized, &mut lifetime.surviving] {
                for (at, names) in &mut *positions {
                    let mut missing = false;
                    names.retain(|name| {
                        if !name.path.is_empty() || !addresses.is_address_header(name.root) {
                            return true;
                        }
                        match addresses.is_live(name.root, *at) {
                            Some(live) => live,
                            None => {
                                missing = true;
                                true
                            }
                        }
                    });
                    if missing {
                        return Err(self.foreign(
                            Construct::Obligation(loan.obligation),
                            "borrowed address retirement lost its actual control-flow cut",
                        ));
                    }
                }
                positions.retain(|_, names| !names.is_empty());
            }
        }

        let active_loans = ActiveLoanIndex::build(&formed, tables.obligations.len());
        self.parents(references, module, &mut formed, &active_loans)?;
        self.successor_borrows(
            references,
            &formed,
            &active_loans,
            &mut |point, relation, left, right| {
                prove_index.prove_relation(point, relation, left, right)
            },
        )?;
        self.reference_completions(
            references,
            module,
            &formed,
            active_loans.by_obligation(),
            flow.as_deref(),
        )?;
        let escaped_callables =
            self.retain_projected_callables(module, &mut formed, &active_loans)?;
        self.retain_ancestors(&mut formed, active_loans.by_obligation())?;
        let post_loans = PostRetentionLoanIndex::build(&formed, active_loans.by_obligation());
        let has_retained_loans = formed.iter().any(|loan| loan.lifetime.is_some());
        let mut cleanup_flow: Vec<((EdgeId, u32), DescriptorFlowStep)> = Vec::new();
        if has_retained_loans {
            for block in &self.lowered.blocks {
                let has_invoke_owned_cleanup =
                    block.terminator.cleanup_rosters().any(|(_, actions)| {
                        actions.iter().any(|action| {
                            matches!(
                                action,
                                terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                            )
                        })
                    });
                if !has_invoke_owned_cleanup {
                    continue;
                }
                let position = (
                    block.id,
                    crate::position(block.operations.len(), self.machine)?,
                );
                // Only terminators where a retained loan is surviving or
                // authorized consult cleanup call-flow effects; skip dead or
                // loan-free terminators so unreachable cleanups never fail.
                let has_live_loan = formed.iter().any(|loan| {
                    loan.lifetime.as_ref().is_some_and(|life| {
                        life.surviving
                            .get(&position)
                            .is_some_and(|names| !names.is_empty())
                            || life
                                .authorized
                                .get(&position)
                                .is_some_and(|names| !names.is_empty())
                    })
                });
                if !has_live_loan {
                    continue;
                }
                for (edge, actions) in block.terminator.cleanup_rosters() {
                    for (ordinal, action) in actions.iter().enumerate() {
                        if matches!(
                            action,
                            terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                        ) {
                            let ordinal = crate::position(ordinal, self.machine)?;
                            let effect = references
                                .invocation_flow_at(
                                    self.machine,
                                    position,
                                    terminal_psi::InvocationOwner::Cleanup {
                                        edge,
                                        action_ordinal: ordinal,
                                    },
                                )
                                .map_err(|error| graph_refusal(module, error))?;
                            cleanup_flow.push(((edge, ordinal), effect));
                        }
                    }
                }
            }
            if cleanup_flow.len() > 1 && !cleanup_flow.is_sorted_by_key(|(key, _)| *key) {
                cleanup_flow.sort_by_key(|(key, _)| *key);
            }
        }
        let cleanup_cohorts = self.cleanup_cohorts(&formed, &cleanup_flow, &header_ends)?;
        let mut prepared = PreparedSiteEffects::new(self, has_retained_loans)?;
        let mut events = Vec::new();
        let mut earlier_candidates = super::InlineBitset::new();
        let mut verdicts = Vec::with_capacity(formed.len());
        let mut conflicts = Vec::new();
        for (at, loan) in formed.iter().enumerate() {
            let used = self
                .uses_retained_loan(
                    references,
                    at,
                    loan,
                    &formed,
                    &post_loans,
                    &cleanup_cohorts,
                    &mut prepared,
                    &mut events,
                    &mut |point, relation, left, right| {
                        prove_index.prove_relation(point, relation, left, right)
                    },
                )?
                .or_else(|| {
                    escaped_callables
                        .get(at)
                        .copied()
                        .flatten()
                        .map(|edge| (edge, LoanConflict::ReleaseBeforeChildren, None))
                });

            let exclusive = loan.access.is_exclusive();
            let mut earlier_loan = None;
            let mut found = None;
            if found.is_none()
                && exclusive
                && !loan.upgrades_shared
                && loan.parent == Some(ReferenceAccess::Shared)
            {
                found = Some((None, LoanConflict::ExclusiveOfShared));
            }
            if found.is_none() && !loan.permitted {
                found = Some((None, LoanConflict::AccessExceedsParent));
            }
            if found.is_none() {
                // The later listed loan reports the conflict. Retained
                // lifetimes determine overlap across calls and block order;
                // arena ordering is not lifetime ordering.
                post_loans.concurrent_earlier(at, loan, &mut earlier_candidates);
                for earlier_index in earlier_candidates.iter_ones() {
                    let earlier = &formed[earlier_index];
                    // A retained region and the loans of the call that
                    // returned it: those loans end as the region begins.
                    let returned = |region: &Formed, call: &Formed| {
                        region.returned_by.is_some() && region.returned_by == call.invocation
                    };
                    if returned(loan, earlier) || returned(earlier, loan) {
                        continue;
                    }
                    if self.descends(loan, earlier, &formed, post_loans.by_obligation)?
                        || self.descends(earlier, loan, &formed, post_loans.by_obligation)?
                        || self.descends_from_recurring_sibling(
                            loan,
                            earlier,
                            &formed,
                            post_loans.by_obligation,
                        )?
                        || self.descends_from_recurring_sibling(
                            earlier,
                            loan,
                            &formed,
                            post_loans.by_obligation,
                        )?
                    {
                        continue;
                    }
                    if loan.invocation.is_some()
                        && loan.invocation == earlier.invocation
                        && separate_inputs(loan.call_input, earlier.call_input)
                    {
                        continue;
                    }
                    if let Some(conflict) = competing_borrows(
                        self,
                        loan.access,
                        &loan.lineage,
                        earlier.access,
                        &earlier.lineage,
                    ) {
                        if self.borrows_stored_input_through(references, loan, earlier)
                            || self.borrows_stored_input_through(references, earlier, loan)
                            || self.borrows_stored_view_through(
                                loan,
                                earlier,
                                &formed,
                                post_loans.by_obligation,
                            )
                            || self.borrows_stored_view_through(
                                earlier,
                                loan,
                                &formed,
                                post_loans.by_obligation,
                            )
                            || self.write_only_call_spares(loan, earlier)
                            || self.write_only_call_spares(earlier, loan)
                        {
                            continue;
                        }
                        if self.proved_distinct_elements(
                            &loan.lineage,
                            &earlier.lineage,
                            loan.at,
                            &mut |point, relation, left, right| {
                                prove_index.prove_relation(point, relation, left, right)
                            },
                        )? {
                            continue;
                        }
                        if earlier.invocation.is_none()
                            && earlier.lifetime.is_some()
                            && post_loans.holding_at(loan.at).contains(&earlier_index)
                        {
                            earlier_loan = Some(earlier.obligation);
                        }
                        found = Some((Some(earlier.position), conflict));
                        break;
                    }
                }
            }
            let mut retained_access = None;
            let mut site = Construct::Obligation(loan.obligation);
            if found.is_none()
                && let Some((at, conflict, access)) = used
            {
                site = at;
                retained_access = access;
                found = Some((None, conflict));
            }
            let verdict = if let Some((with, conflict)) = found {
                conflicts.push(ConflictingLoan {
                    loan: loan.obligation,
                    invocation: loan.invocation,
                    position: loan.position,
                    with,
                    earlier_loan,
                    retained_access,
                    conflict,
                    at: site,
                });
                Err(Refusal {
                    reason: RefusalReason::Conflict,
                    site: terminal_check_tables::RefusalSite::Machine(
                        self.machine,
                        Construct::Obligation(loan.obligation),
                    ),
                    source_span: None,
                    detail: Box::from(match conflict {
                        LoanConflict::TwiceExclusive => {
                            "an exclusive loan of storage an earlier argument of the same call \
                                 lends exclusively"
                        }
                        LoanConflict::ExclusiveAndShared => {
                            "a loan of storage an earlier argument of the same call lends, \
                                 one of the two exclusively"
                        }
                        LoanConflict::ExclusiveOfShared => {
                            "an exclusive reborrow of storage this machine holds shared"
                        }
                        LoanConflict::ObserveWhileExclusive => {
                            "storage is observed outside its live exclusive reference"
                        }
                        LoanConflict::ChangeWhileBorrowed => {
                            "storage is changed while a conflicting reference remains live"
                        }
                        LoanConflict::ReleaseBeforeChildren => {
                            "reference release precedes its complete child-loan closure"
                        }
                        LoanConflict::AccessExceedsParent => {
                            "reborrow exceeds the access of its actual source path"
                        }
                    }),
                    obligation: None,
                })
            } else {
                Ok(())
            };
            verdicts.push((loan.obligation, verdict));
        }
        Ok((verdicts, conflicts))
    }
}
