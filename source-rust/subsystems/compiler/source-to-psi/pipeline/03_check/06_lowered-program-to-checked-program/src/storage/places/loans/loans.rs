/*
The loans of one machine: which `Loan` rows the lowered form owes, and
whether each loan may be formed where it is.

A reference can keep a loan live after the operation that formed it. The
existing descriptor flow supplies its transported homes and lifetime; all
reads, writes and later loans resolve the same captured backing. Missing
immediate-parent or returned-call correspondence remains unavailable rather
than being treated as a call-duration loan. A checked call result retains the
input storage its published origin names across every transported result
descriptor: the argument's own loan when the origin is the whole argument,
otherwise a second `Loan` row of the same call capturing the narrower source
path, while the argument's own loan ends when the call returns.

A call-duration loan is a call's structural argument with a borrowed access: the call lends
the place the argument names, for the call's duration, and the place is the
caller's again when the call returns (`wiki/spec/terminal-psi/loans.md`:
"Loan resource | Exact occurrence, owner lineage, captured place, access,
parent lifetime, and restoration obligation."). The occurrence is the call,
the captured place is the argument's place, the access is the argument's,
and the lineage is the root's: a borrowed formal's root reborrows the loan
the invocation passed in (`Lender::Incoming`). A provider-established view
keeps its provider permission (`Lender::Provider`); owned storage lends from
its owner (`Lender::Owner`). A duration-only loan ends when the call returns,
so it is live on no edge and no edge disposes of it. A loan formed
for a call with no normal return is carried into that terminal transfer
(`wiki/spec/language/state_contracts.md`: "A caller-local loan carried into
a terminal machine call closes at the last use of that loan and of every
loan derived from it, even when that use is inside the callee's terminal
chain"): the transfer's edge consumes it, and nothing of this machine runs
after to use the lent place again.

The rows are recomputed from the lowered form, as every other row is
(`minted`): one `Loan` per borrowed argument of each call, plus one per
narrower region a returned reference retains, created at the point before the
call, whose captured place is the invocation row's actual
at that position and is the place the argument's storage path names. A row
the lowered form does not owe, or owes elsewhere or of another kind, is a
defect of the route (`ForeignIdentity`).

Whether a loan may be formed is a resource judgment, not a proposition
(loans.md: "Loan descent, access attenuation, temporal containment and
restoration are resource judgments. Logical facts cannot create, amplify,
transfer, extend, return, consume or duplicate authority."), so it has no
proof evidence, as the initialization judgment has none. Two refusals, each
`RefusalReason::Conflict`, a compile error of the program:

- Two loans of one call whose places may share storage, when either is
  exclusive. The places' overlap is the one relation of `places::overlap`:
  two different fields of one record are disjoint, anything else beneath one
  root may share storage. ownership.md, "Borrows and aliases": "exclusive
  loans must not overlap incompatibly"; loans.md: "A live exclusive loan does
  not prove projections disjoint."
- An exclusive reborrow of a place beneath a borrowed formal declared
  shared. loans.md, "Reborrow lineage and access": a `Read` parent rejects a
  mutable child.
*/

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
use terminal_semantics::descriptor_lifetimes::{
    DescriptorFlowStep, DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
};
use terminal_semantics::descriptor_results::{FlatIdMap, FlatIdSet};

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
            .chunk_by(|a, b| a.0 == b.0)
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
    obligation: ObligationId,
    invocation: Option<InvocationId>,
    position: usize,
    access: ReferenceAccess,
    lineage: LoanRegion,
    /// For a reborrow, the access of the formal it reborrows.
    parent: Option<ReferenceAccess>,
    lender: Lender,
    selected_parents: Box<[ObligationId]>,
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
    /// A joined descriptor can select loans formed on different arms against
    /// exactly the same backing. If neither loan survives at the other's
    /// formation, they cannot govern the same execution of the joined use.
    fn can_govern_same_use(&self, storage: &Storage, parent: &Self) -> bool {
        fn storage_of(region: &LoanRegion) -> Option<&Backing> {
            match region {
                LoanRegion::Storage(backing) | LoanRegion::ProviderAndStorage(_, backing) => {
                    Some(backing)
                }
                LoanRegion::ImmutableImageBytes(_) | LoanRegion::Provider(_) => None,
            }
        }
        if let (Some(a), Some(b)) = (storage_of(&self.lineage), storage_of(&parent.lineage))
            && !crate::places::overlap(&storage.field_overlaps, a, b)
        {
            return false;
        }
        if self.formed_in != parent.formed_in
            && let (Some(a), Some(b)) = (&self.lifetime, &parent.lifetime)
            && !holds(a, &parent.at)
            && !holds(b, &self.at)
        {
            return false;
        }
        true
    }

    fn immediate_parents(&self) -> impl Iterator<Item = &ObligationId> {
        let single = match &self.lender {
            Lender::Loan(parent) => Some(parent),
            _ => None,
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
    loan_offsets: Vec<u32>,
    loan_entries: Vec<CleanupLoanSite>,
    action_keys: Vec<(EdgeId, u32)>,
    action_offsets: Vec<u32>,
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
                let dst = cursor[loan_idx as usize] as usize;
                entries[dst] = site;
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

    fn sites_for_loan(&self, loan_idx: usize) -> &[CleanupLoanSite] {
        if self.loan_offsets.is_empty() {
            return &[];
        }
        let start = self.loan_offsets[loan_idx] as usize;
        let end = self.loan_offsets[loan_idx + 1] as usize;
        &self.loan_entries[start..end]
    }

    fn entries_for_action(&self, action: (EdgeId, u32)) -> &[CleanupEntry] {
        let Ok(pos) = self.action_keys.binary_search(&action) else {
            return &[];
        };
        let start = self.action_offsets[pos] as usize;
        let end = self.action_offsets[pos + 1] as usize;
        &self.action_entries[start..end]
    }
}
struct FormedLoans {
    loans: Vec<Formed>,
    header_ends: Vec<BorrowedHeaderEnd>,
    flow: Option<FlatIdMap<DescriptorPosition, DescriptorFlowStep>>,
}

struct BorrowedHeaderEnd {
    edge: EdgeId,
    target: DescriptorPosition,
    places: Vec<PlaceId>,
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

#[derive(Debug, Clone)]
enum LoanRegion {
    Storage(Backing),
    /// The descriptor borrows read-only bytes in the program image. Retiring
    /// its local home cannot release or overwrite those bytes.
    ImmutableImageBytes(Box<[(MachineId, PlaceId)]>),
    /// An admitted provider establishes a stable reference permission. Its input
    /// loans are retained separately; its address remains unavailable.
    Provider(StructuralAccess),
    /// A view joined across a provider permission and storage backing. Conflicts
    /// are checked against both halves conservatively.
    ProviderAndStorage(StructuralAccess, Backing),
}

struct PayloadCapture {
    region: LoanRegion,
    /// A widened window can identify its enclosing backing without naming
    /// the exact address at which an element selector would begin.
    exact: bool,
}

impl LoanRegion {
    fn respects_parent(&self, parent: &Self) -> bool {
        match (self, parent) {
            (Self::ImmutableImageBytes(child), Self::ImmutableImageBytes(parent)) => child
                .iter()
                .all(|origin| parent.binary_search(origin).is_ok()),
            (Self::Storage(child), Self::Storage(parent))
            | (Self::Storage(child), Self::ProviderAndStorage(_, parent)) => {
                parent.contains_reborrow(child)
            }
            // Exact parent identity was already checked through descriptor
            // flow. This adds no assertion about where its bytes reside.
            (Self::Provider(child), Self::Provider(parent))
            | (Self::Provider(child), Self::ProviderAndStorage(parent, _)) => {
                child == parent
                    || (*parent == StructuralAccess::MutableBorrow
                        && *child == StructuralAccess::SharedBorrow)
            }
            (
                Self::ProviderAndStorage(child_access, child_storage),
                Self::ProviderAndStorage(parent_access, parent_storage),
            ) => {
                Self::Provider(*child_access).respects_parent(&Self::Provider(*parent_access))
                    && parent_storage.contains_reborrow(child_storage)
            }
            _ => false,
        }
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
    if let LoanRegion::ProviderAndStorage(provider, backing) = left_place {
        return competing_borrows(
            storage,
            left,
            &LoanRegion::Provider(*provider),
            right,
            right_place,
        )
        .or_else(|| competing_storage_or_provider(storage, left, backing, right, right_place));
    }
    if let LoanRegion::ProviderAndStorage(provider, backing) = right_place {
        return competing_borrows(
            storage,
            left,
            left_place,
            right,
            &LoanRegion::Provider(*provider),
        )
        .or_else(|| competing_storage_or_provider(storage, right, backing, left, left_place));
    }
    // The boundary contract establishes permission and stability, not a
    // physical region covering the caller. Conflicts with its inputs are
    // checked through the original loans kept alive by the complete result
    // dependencies. No address or disjointness fact follows from this case.
    if matches!(
        left_place,
        LoanRegion::ImmutableImageBytes(_) | LoanRegion::Provider(StructuralAccess::SharedBorrow)
    ) && left.is_exclusive()
        || matches!(
            right_place,
            LoanRegion::ImmutableImageBytes(_)
                | LoanRegion::Provider(StructuralAccess::SharedBorrow)
        ) && right.is_exclusive()
    {
        return Some(LoanConflict::AccessExceedsParent);
    }
    // Two permissions without captured addresses cannot establish disjointness.
    if matches!(
        (left_place, right_place),
        (LoanRegion::Provider(_), LoanRegion::Provider(_))
    ) {
        return match (left.is_exclusive(), right.is_exclusive()) {
            (true, true) => Some(LoanConflict::TwiceExclusive),
            (true, false) | (false, true) => Some(LoanConflict::ExclusiveAndShared),
            _ => None,
        };
    }
    let (LoanRegion::Storage(left_place), LoanRegion::Storage(right_place)) =
        (left_place, right_place)
    else {
        return None;
    };
    competing_backing(storage, left, left_place, right, right_place)
}

fn competing_storage_or_provider(
    storage: &Storage,
    backing_access: ReferenceAccess,
    backing: &Backing,
    other_access: ReferenceAccess,
    other: &LoanRegion,
) -> Option<LoanConflict> {
    match other {
        LoanRegion::Storage(other_backing) | LoanRegion::ProviderAndStorage(_, other_backing) => {
            competing_backing(
                storage,
                backing_access,
                backing,
                other_access,
                other_backing,
            )
        }
        LoanRegion::ImmutableImageBytes(_) | LoanRegion::Provider(_) => None,
    }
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
            terminal_semantics::canonical_structural_path_tip(
                module.types.structural_types.iter(),
                formal.structural_type,
                &path,
            )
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

pub(super) type IndexProof<'p> =
    dyn FnMut(ProgramPoint, IndexRelation, IndexSelector, IndexSelector) -> Checked<bool> + 'p;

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

#[cfg(test)]
struct NoIndexProof;

#[cfg(test)]
impl IndexOracle for NoIndexProof {
    fn prove_relation(
        &mut self,
        _point: ProgramPoint,
        _relation: IndexRelation,
        _left: IndexSelector,
        _right: IndexSelector,
    ) -> Checked<bool> {
        Ok(false)
    }

    fn prove_fixed_index(
        &mut self,
        _point: ProgramPoint,
        _index: semantic_vocabulary::ValueId,
        _extent: u64,
    ) -> Checked<Option<u64>> {
        Ok(None)
    }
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
        a: &Backing,
        b: &Backing,
        point: ProgramPoint,
        concerns: Construct,
        prove: &mut IndexProof<'_>,
    ) -> Checked<bool> {
        if let Some((left, right)) = a.competing_indices(b) {
            return prove(point, IndexRelation::Distinct, left, right);
        }
        for (window, cell) in [(a, b), (b, a)] {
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
        a: &LoanRegion,
        b: &LoanRegion,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        prove: &mut IndexProof<'_>,
    ) -> Checked<bool> {
        let (LoanRegion::Storage(a), LoanRegion::Storage(b)) = (a, b) else {
            return Ok(false);
        };
        let point = self.block_point(at.0, at.1 as usize)?;
        if self.selected_cells_are_disjoint(a, b, point, Construct::Machine, prove)? {
            return Ok(true);
        }
        if let Some(((left_start, left_end), (right_start, right_end), captured)) =
            a.competing_windows(b)
        {
            // Inline range endpoints (for example `items[2..4]`) are evaluated
            // between `EstablishMutableElementView` and `ElementViewSubslice` in
            // the same block, with only pure length/constant ops in between.
            let mut proof_pos = at;
            for pos in captured.into_iter().flatten() {
                if pos.0 == at.0 && pos.1 > proof_pos.1 {
                    proof_pos = pos;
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
    ///
    /// `analyses` are those of this machine's module.
    #[cfg(test)]
    pub(crate) fn loans(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        tables: &MachineTables,
        borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    ) -> Checked<(Vec<(ObligationId, Checked<()>)>, Vec<ConflictingLoan>)> {
        self.loans_with_index_proof(references, analyses, tables, borrow_ends, &mut NoIndexProof)
    }

    pub(crate) fn loans_with_index_proof(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        tables: &MachineTables,
        borrow_ends: Option<&[(EdgeId, PlaceId)]>,
        prove_index: &mut dyn IndexOracle,
    ) -> Checked<(Vec<(ObligationId, Checked<()>)>, Vec<ConflictingLoan>)> {
        let module = analyses.module();
        self.reference_results(references, module)?;
        let FormedLoans {
            loans: mut formed,
            header_ends,
            flow,
        } = self.formed(references, analyses, tables, borrow_ends, prove_index)?;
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
            flow.as_ref(),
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
                for earlier_idx in earlier_candidates.iter_ones() {
                    let earlier = &formed[earlier_idx];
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
                            && post_loans.holding_at(loan.at).contains(&earlier_idx)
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
            let verdict = match found {
                None => Ok(()),
                Some((with, conflict)) => {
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
                        detail: String::from(match conflict {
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
                }
            };
            verdicts.push((loan.obligation, verdict));
        }
        Ok((verdicts, conflicts))
    }
}
