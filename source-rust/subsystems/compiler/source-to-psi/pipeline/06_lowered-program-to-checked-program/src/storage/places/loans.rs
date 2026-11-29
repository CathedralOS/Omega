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
certificate, as the initialization judgment has none. Two refusals, each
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

use super::overlap;
use language_core::ReferenceAccess;
use semantic_vocabulary::StructuralPlaceKind;
use semantic_vocabulary::{EdgeId, InvocationSite, MachineId, ObligationId, PlaceId};
use std::collections::BTreeMap;
use terminal_check_tables::edges::{Actual, Fate};
use terminal_check_tables::obligations::{Lender, ObligationKind};
use terminal_check_tables::{
    Checked, Construct, InvocationId, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::StructuralAccess;
use terminal_semantics::descriptor_lifetimes::{
    DescriptorFlowStep, DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
    descriptor_path,
};

use super::{Backing, Storage, index, lineage};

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
        rows.sort_unstable_by_key(|row| (row.0, row.1));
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

/// A loan that may not be formed: its row, optional call invocation and
/// argument position. A persistent reference has its own formation operation
/// and no fabricated invocation. `with` names an earlier conflicting position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConflictingLoan {
    pub loan: ObligationId,
    pub invocation: Option<InvocationId>,
    pub position: usize,
    pub with: Option<usize>,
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
    from: Option<terminal_semantics::descriptor_lifetimes::DescriptorLocation>,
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
}

#[derive(Clone, Copy)]
enum Ancestry {
    Visiting,
    Checked(bool),
}

impl Formed {
    /// A joined descriptor can select loans formed on different arms against
    /// exactly the same backing. If neither loan survives at the other's
    /// formation, they cannot govern the same execution of the joined use.
    fn can_govern_same_use(&self, parent: &Self) -> bool {
        if let (LoanRegion::Storage(a), LoanRegion::Storage(b)) = (&self.lineage, &parent.lineage)
            && !overlap(a, b)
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
    surviving: std::collections::BTreeSet<DescriptorLocation>,
    authorized: std::collections::BTreeSet<DescriptorLocation>,
}
struct CleanupEntry {
    obligation: ObligationId,
    cohort: CleanupCohort,
}
struct CleanupCohorts {
    by_loan: Vec<Vec<(usize, usize, EdgeId, u32, usize)>>,
    by_action: std::collections::BTreeMap<(EdgeId, u32), Vec<CleanupEntry>>,
}
struct FormedLoans {
    loans: Vec<Formed>,
    header_ends: Vec<BorrowedHeaderEnd>,
    flow: Option<BTreeMap<DescriptorPosition, DescriptorFlowStep>>,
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
            (Self::Storage(child), Self::Storage(parent)) => parent.contains_reborrow(child),
            // Exact parent identity was already checked through descriptor
            // flow. This adds no assertion about where its bytes reside.
            (Self::Provider(child), Self::Provider(parent)) => {
                child == parent
                    || (*parent == StructuralAccess::MutableBorrow
                        && *child == StructuralAccess::SharedBorrow)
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
    left: ReferenceAccess,
    left_place: &LoanRegion,
    right: ReferenceAccess,
    right_place: &LoanRegion,
) -> Option<LoanConflict> {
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
    let same_address = left_place
        .native_operand
        .is_some_and(|address| right_place.native_operand == Some(address));
    if (!same_address && !overlap(left_place, right_place))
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
        terminal_psi::structural_type_has_borrowed_storage_by(|id| module.structural_type(id), root)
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
                        | terminal_psi::OperationKind::BorrowAt { .. }
                        | terminal_psi::OperationKind::UpgradeMutability { .. }
                        | terminal_psi::OperationKind::EstablishElementView { .. }
                        | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                        | terminal_psi::OperationKind::ReleaseReference { .. }
                )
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
        RefusalReason::Unsupported,
        error.machine(),
        error
            .operation(module)
            .map(Construct::Operation)
            .unwrap_or(Construct::Machine),
        &error.in_module(module),
    )
}

impl<'a> Storage<'a> {
    /// During one call, a reference held in a borrowed record may be
    /// reborrowed through the local descriptor that actually holds its
    /// exclusive loan. The field still supplies its own checked input loan.
    fn borrows_stored_input_through(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        call: &Formed,
        carrier: &Formed,
    ) -> bool {
        if call.invocation.is_none()
            || call.lifetime.is_some()
            || call.returned_by.is_some()
            || call.lender != Lender::Incoming
            || !call.permitted
            || carrier.invocation.is_some()
            || carrier.access != ReferenceAccess::Mutable
        {
            return false;
        }
        let (Some(source), Some(live)) = (&call.from, &carrier.lifetime) else {
            return false;
        };
        let [
            DescriptorPathSegment::Referent,
            DescriptorPathSegment::Field(field),
        ] = source.path.as_slice()
        else {
            return false;
        };
        let local = DescriptorLocation::whole(source.root);
        if !live
            .authorized
            .get(&call.at)
            .is_some_and(|names| names.contains(&local))
            || !live
                .surviving
                .get(&call.at)
                .is_some_and(|names| names.contains(&local))
        {
            return false;
        }
        let (LoanRegion::Storage(parent), LoanRegion::Storage(target)) =
            (&carrier.lineage, &call.lineage)
        else {
            return false;
        };
        let slot = super::Lineage {
            root: source.root,
            segments: source.path.clone(),
        };
        let Ok(slot) = self.backing(
            references,
            &slot,
            call.at.0,
            call.at.1 as usize,
            Construct::Obligation(call.obligation),
        ) else {
            return false;
        };
        let (Some(parent_place), Some(slot_place), Some(target_place)) = (
            parent.single_place(),
            slot.single_place(),
            target.single_place(),
        ) else {
            return false;
        };
        // The record covers the field containing the reference. The target
        // crosses that exact slot using the independent permission it holds.
        parent_place.root == slot_place.root
            && slot_place.root == target_place.root
            && slot_place
                .segments
                .strip_prefix(parent_place.segments.as_slice())
                == Some(&[DescriptorPathSegment::Field(*field)][..])
            && target_place
                .segments
                .strip_prefix(slot_place.segments.as_slice())
                == Some(&[DescriptorPathSegment::Referent][..])
            && parent.strictly_contains(&slot)
    }

    pub(super) fn borrowed_resource(
        &self,
        parameter: &terminal_psi::StructuralParameterDeclaration,
    ) -> BorrowedResource {
        if terminal_semantics::borrowed_view_payload_parameter(parameter, self.types.iter()) {
            BorrowedResource::ViewPayload
        } else {
            BorrowedResource::Storage
        }
    }
    fn borrow_backing(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        raw: &super::Lineage,
        path: &[terminal_psi::StructuralPathSegment],
        resource: BorrowedResource,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<LoanRegion> {
        // A descriptor home and its captured payload can be borrowed at the
        // same time. Follow the backing only when the operation lends it.
        let element = terminal_semantics::descriptor_lifetimes::view_element_descriptor_prefix(
            self.types,
            self.root_type(raw.root, concerns)?,
            &raw.segments,
        )
        .map_err(|reason| self.unsupported(concerns, reason))?;
        let shape = self.shape(raw, concerns)?;
        let is_view = matches!(shape, super::Shape::View)
            || matches!(shape, super::Shape::Typed(ty)
                if terminal_semantics::descriptor_results::is_descriptor(self.types.iter(), ty));
        if matches!(resource, BorrowedResource::Storage) || !is_view {
            if let Some(position) = element {
                let prefix = super::Lineage {
                    root: raw.root,
                    segments: raw.segments[..position].to_vec(),
                };
                let mut captured = self.capture_payload(references, &prefix, at, concerns)?;
                if captured.exact && matches!(captured.region, LoanRegion::Storage(_)) {
                    if path.len() != raw.segments.len() {
                        return Err(
                            self.foreign(concerns, "indexed borrow lost its canonical source path")
                        );
                    }
                    // Replay the same actual argument as its block arrival.
                    // The selector's proof and formation point belong to that
                    // capture, not to a reconstructed storage path.
                    let origins = references
                        .borrowed_source_storage_family(self.machine, at, raw.root, path)
                        .map_err(|detail| self.unsupported(concerns, detail))?;
                    captured.region = LoanRegion::Storage(self.captured_backing(
                        raw,
                        &[],
                        origins,
                        None,
                        concerns,
                    )?);
                }
                return Ok(captured.region);
            }
            return self.storage_loan_region(references, raw, at, concerns);
        }
        self.capture_payload(references, raw, at, concerns)
            .map(|capture| capture.region)
    }

    fn capture_payload(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        raw: &super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<PayloadCapture> {
        use terminal_semantics::descriptor_results::{
            DescriptorCallOrigin, DescriptorSourceOrigin,
        };
        let location = raw.descriptor_location().ok_or_else(|| {
            self.unsupported(concerns, "view loan has no exact descriptor coordinate")
        })?;
        let origins = references
            .try_symbolic_source_origins(self.machine, at, &location)
            .map_err(|detail| self.unsupported(concerns, &detail))?;
        if origins.is_empty() {
            return Err(
                self.unsupported(concerns, "view loan has no original payload correspondence")
            );
        }
        if let Some(mut literals) = origins
            .iter()
            .map(|source| match source {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                    machine,
                    place,
                }) => Some((*machine, *place)),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
        {
            literals.sort_unstable();
            literals.dedup();
            return Ok(PayloadCapture {
                region: LoanRegion::ImmutableImageBytes(literals.into_boxed_slice()),
                exact: false,
            });
        }
        let mut captured = None;
        let mut exact = true;
        for origin in origins {
            let next = match &origin {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) => {
                    let path = match projection.captured_storage_path() {
                        Some(path) => path,
                        None => {
                            exact = false;
                            projection
                                .enclosing_storage()
                                .ok_or_else(|| {
                                    self.unsupported(
                                        concerns,
                                        "view loan has unresolved payload projection",
                                    )
                                })?
                                .path
                        }
                    };
                    self.backing(
                        references,
                        &self.stored_at(*source, &path, concerns)?,
                        at.0,
                        at.1 as usize,
                        concerns,
                    )?
                }
                DescriptorSourceOrigin::OwnerBacking(_)
                | DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::IncomingContents { .. } => {
                    if matches!(origin, DescriptorSourceOrigin::OwnerBacking(_)) {
                        exact = false;
                    }
                    if let DescriptorSourceOrigin::IncomingContents { projection, .. } = &origin {
                        exact &= projection.captured_storage_path().is_some();
                    }
                    Backing::direct(self.incoming_view_backing(&origin, concerns)?)
                }
                DescriptorSourceOrigin::Backing(
                    DescriptorCallOrigin::Literal { .. } | DescriptorCallOrigin::Empty,
                ) => {
                    exact = false;
                    Backing::direct(raw.clone())
                }
                DescriptorSourceOrigin::Provider(_) => {
                    return self
                        .provider_permission(
                            references,
                            at,
                            &location,
                            StructuralAccess::SharedBorrow,
                            concerns,
                        )
                        .map(|region| PayloadCapture {
                            region,
                            exact: false,
                        });
                }
                _ => {
                    return Err(self.unsupported(
                        concerns,
                        "view loan has unserved original backing correspondence",
                    ));
                }
            };
            if next.single_place().is_none()
                || captured
                    .as_ref()
                    .is_some_and(|previous: &Backing| !previous.same_single_region(&next))
            {
                return Err(
                    self.unsupported(concerns, "view loan has multiple possible backing regions")
                );
            }
            captured = Some(next);
        }
        captured
            .map(|backing| PayloadCapture {
                region: LoanRegion::Storage(backing),
                exact,
            })
            .ok_or_else(|| self.foreign(concerns, "view loan has no captured payload"))
    }

    fn storage_loan_region(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        raw: &super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<LoanRegion> {
        // Keep the access the provider granted when judging conflicts.
        if let Some((_, access)) = self.provider_referent(references, raw, at, concerns)? {
            return Ok(LoanRegion::Provider(access));
        }
        self.backing(references, raw, at.0, at.1 as usize, concerns)
            .map(LoanRegion::Storage)
    }

    /// Recover the referent's type and access from the admitted provider permission.
    pub(super) fn provider_referent(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        raw: &super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<Option<(semantic_vocabulary::StructuralTypeId, StructuralAccess)>> {
        Ok(self
            .external_referent(references, raw, at, concerns)?
            .and_then(|(referent, access, source)| {
                matches!(source, ExternalReferent::Provider).then_some((referent, access))
            }))
    }

    /// A provider permission or a typed native formation can establish an initialized
    /// referent. An ordinary alternative in the same join still needs its own proof.
    pub(super) fn external_referent(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        raw: &super::Lineage,
        at: DescriptorPosition,
        concerns: Construct,
    ) -> Checked<
        Option<(
            semantic_vocabulary::StructuralTypeId,
            StructuralAccess,
            ExternalReferent,
        )>,
    > {
        use terminal_semantics::descriptor_results::{
            DescriptorCallOrigin, DescriptorSourceOrigin,
        };
        let Ok(Some((
            access @ (StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            referent,
            descriptor,
        ))) = self.reference_parent(raw, concerns)
        else {
            return Ok(None);
        };
        let Some(origins) = references.symbolic_source_origins(self.machine, at, &descriptor)
        else {
            return Ok(None);
        };
        if origins.is_empty() {
            return Ok(None);
        }
        if origins
            .iter()
            .all(|source| matches!(source, DescriptorSourceOrigin::Provider(_)))
        {
            self.provider_permission(references, at, &descriptor, access, concerns)?;
            return Ok(Some((referent, access, ExternalReferent::Provider)));
        }
        let native = |source: &DescriptorSourceOrigin| {
            matches!(
                source,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress { .. })
            )
        };
        let bounds = |source: &DescriptorSourceOrigin| {
            matches!(source,
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { projection, .. })
                if projection.is_native_enclosing_storage())
        };
        Ok((origins.iter().any(native)
            && origins
                .iter()
                .all(|source| native(source) || bounds(source)))
        .then_some((referent, access, ExternalReferent::Native)))
    }

    fn provider_permission(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        descriptor: &DescriptorLocation,
        access: StructuralAccess,
        concerns: Construct,
    ) -> Checked<LoanRegion> {
        if !matches!(
            terminal_semantics::borrowed_loan_source(
                self.module,
                self.lowered,
                references,
                at,
                descriptor,
                std::iter::empty(),
            )
            .map_err(|detail| self.unsupported(concerns, detail))?,
            terminal_semantics::BorrowedLoanSource::Provider
        ) {
            return Err(self.unsupported(concerns, "provider payload has no exact permission"));
        }
        Ok(LoanRegion::Provider(access))
    }

    pub(super) fn reference_parent(
        &self,
        raw: &super::Lineage,
        concerns: Construct,
    ) -> Checked<
        Option<(
            StructuralAccess,
            semantic_vocabulary::StructuralTypeId,
            DescriptorLocation,
        )>,
    > {
        let Some(crossing) = raw
            .segments
            .iter()
            .rposition(|step| *step == terminal_check_tables::bindings::Segment::Referent)
        else {
            return Ok(None);
        };
        let descriptor = super::Lineage {
            root: raw.root,
            segments: raw.segments[..crossing].to_vec(),
        };
        let super::Shape::Typed(row) = self.shape(&descriptor, concerns)? else {
            return Err(self.foreign(concerns, "a reborrow has no parent reference descriptor"));
        };
        let terminal_psi::StructuralTypeShape::Reference {
            access: parent,
            referent,
        } = self.declaration(row, concerns)?.shape
        else {
            return Err(self.foreign(concerns, "a reborrow crosses another value constructor"));
        };
        let descriptor = descriptor.descriptor_location().ok_or_else(|| {
            self.unsupported(
                concerns,
                "reference parent has no exact static descriptor path",
            )
        })?;
        Ok(Some((parent, referent, descriptor)))
    }

    /// The access a root's storage is held with here, when it is a borrowed
    /// formal: the declared access of its structural parameter.
    pub(super) fn incoming(&self, root: semantic_vocabulary::PlaceId) -> Option<StructuralAccess> {
        terminal_semantics::structural_argument_source(self.lowered, root, 0)
            .filter(|parameter| parameter.access != StructuralAccess::Owned)
            .map(|parameter| parameter.access)
    }

    /// A permission crossing retains the descriptor's immediate resource;
    /// owning that descriptor never changes the backing into owned storage.
    fn source_lender(
        &self,
        raw: &super::Lineage,
        path: &[terminal_psi::StructuralPathSegment],
        access: ReferenceAccess,
        resource: BorrowedResource,
        concerns: Construct,
    ) -> Checked<(
        Option<Lender>,
        Option<ReferenceAccess>,
        Option<terminal_semantics::descriptor_lifetimes::DescriptorLocation>,
        bool,
    )> {
        let permitted = if let StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        } = self.root_kind(raw.root, concerns)?
        {
            access == ReferenceAccess::Shared
                && self
                    .declaration(structural_type, concerns)?
                    .shape
                    .is_shared_readable_byte_view()
        } else {
            let actual = terminal_semantics::structural_argument_source(self.lowered, raw.root, 0)
                .ok_or_else(|| {
                    self.unsupported(concerns, "loan source has no actual storage authority")
                })?;
            let requested = match access {
                ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
                ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
                ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
            };
            terminal_semantics::reference_source_projection_accessible(
                self.types.iter(),
                actual.structural_type,
                actual.multiplicity,
                actual.access,
                path,
                requested,
            )
        };
        if matches!(resource, BorrowedResource::ViewPayload) {
            let parent = if matches!(
                self.root_kind(raw.root, concerns)?,
                StructuralPlaceKind::ByteSequenceLiteral { .. }
            ) {
                StructuralAccess::SharedBorrow
            } else {
                terminal_semantics::structural_projection_authority(
                    self.lowered,
                    self.types,
                    &terminal_psi::StructuralArgument {
                        place: raw.root,
                        path: path.to_vec(),
                        access: StructuralAccess::SharedBorrow,
                    },
                )
                .ok_or_else(|| {
                    self.unsupported(
                        concerns,
                        "view payload loan has no retained source permission",
                    )
                })?
            };
            return Ok((
                None,
                reference_access(parent),
                Some(raw.descriptor_location().ok_or_else(|| {
                    self.unsupported(
                        concerns,
                        "view payload loan has no exact authorizing descriptor",
                    )
                })?),
                permitted,
            ));
        }
        let element = terminal_semantics::descriptor_lifetimes::view_element_descriptor_prefix(
            self.types,
            self.root_type(raw.root, concerns)?,
            &raw.segments,
        )
        .map_err(|reason| self.unsupported(concerns, reason))?;
        if let Some(crossing) = element {
            let descriptor = super::Lineage {
                root: raw.root,
                segments: raw.segments[..crossing].to_vec(),
            };
            let parent = if matches!(
                self.root_kind(raw.root, concerns)?,
                StructuralPlaceKind::ByteSequenceLiteral { .. }
            ) {
                StructuralAccess::SharedBorrow
            } else {
                terminal_semantics::structural_projection_authority(
                    self.lowered,
                    self.types,
                    &terminal_psi::StructuralArgument {
                        place: raw.root,
                        path: path[..crossing].to_vec(),
                        access: StructuralAccess::SharedBorrow,
                    },
                )
                .ok_or_else(|| {
                    self.unsupported(concerns, "view element has no source permission")
                })?
            };
            return Ok((
                None,
                reference_access(parent),
                Some(descriptor.descriptor_location().ok_or_else(|| {
                    self.unsupported(concerns, "view element has no exact authorizing descriptor")
                })?),
                permitted,
            ));
        }
        if let Some((parent, _, descriptor)) = self.reference_parent(raw, concerns)? {
            return Ok((None, reference_access(parent), Some(descriptor), permitted));
        }
        if let Some(parent) = self.incoming(raw.root) {
            if matches!(
                self.root_kind(raw.root, concerns)?,
                StructuralPlaceKind::BlockParameter { .. }
            ) {
                return Ok((
                    None,
                    reference_access(parent),
                    Some(
                        terminal_semantics::descriptor_lifetimes::DescriptorLocation::whole(
                            raw.root,
                        ),
                    ),
                    permitted,
                ));
            }
            return Ok((
                Some(Lender::Incoming),
                reference_access(parent),
                None,
                permitted,
            ));
        }
        match self.root_kind(raw.root, concerns)? {
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::OperationResult { .. } => {
                Ok((Some(Lender::Owner), None, None, permitted))
            }
            StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } if access == ReferenceAccess::Shared
                && self
                    .declaration(structural_type, concerns)?
                    .shape
                    .is_shared_readable_byte_view() =>
            {
                Ok((Some(Lender::Owner), None, None, permitted))
            }
            _ => Err(self.unsupported(concerns, "loan source has no supported owning resource")),
        }
    }

    /// The loans one call forms: one per borrowed structural argument, in
    /// argument order, each claiming its `Loan` row created at `before`.
    /// `call` is the invocation site and callee when the construct is a
    /// call; anything else may not lend.
    #[allow(clippy::too_many_arguments)]
    fn lent(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        module: &terminal_psi::TerminalModule,
        tables: &MachineTables,
        (concerns, before): (Construct, ProgramPoint),
        arguments: &[terminal_psi::StructuralArgument],
        call: Option<(InvocationId, crate::call_contracts::Inputs<'_>)>,
        retained: Vec<terminal_semantics::RetainedCallLoan>,
        claimed: &mut LoanOccurrences,
        formed: &mut Vec<Formed>,
    ) -> Checked<()> {
        if arguments
            .iter()
            .all(|argument| argument.access == StructuralAccess::Owned)
        {
            if !retained.is_empty() {
                return Err(self.foreign(concerns, "retained result has no actual input loan"));
            }
            return Ok(());
        }
        let Some((invocation, inputs)) = call else {
            return Err(self.unsupported(concerns, "a loan to something not a call"));
        };
        let row = tables
            .invocations
            .get(invocation)
            .expect("indexed invocation row");
        let actual = crate::call_contracts::invocation_with_inputs(
            module,
            self.lowered,
            tables,
            invocation,
            row,
            inputs,
        )?;
        if actual.inputs.structural_arguments != arguments {
            return Err(self.foreign(concerns, "loan arguments differ from their canonical call"));
        }
        let formals = actual.contract.structural_parameters;
        // The structural lane's places, in argument order.
        let places: Vec<_> = row
            .actuals
            .iter()
            .enumerate()
            .filter_map(|(position, actual)| match actual {
                Actual::Place(place) => Some((position, *place)),
                Actual::Value(_) => None,
            })
            .collect();
        if places.len() != arguments.len() || formals.len() != arguments.len() {
            return Err(self.foreign(
                concerns,
                "an invocation row's places are not the call's structural arguments",
            ));
        }
        let mut retained = retained.into_iter().peekable();
        for (structural_position, ((argument, (position, place)), parameter)) in
            arguments.iter().zip(places).zip(formals).enumerate()
        {
            let Some(access) = reference_access(argument.access) else {
                continue;
            };
            // Terminal validation passes a borrowed argument only to a
            // formal declared with the same access.
            if parameter.access != argument.access {
                return Err(self.foreign(
                    concerns,
                    "a loan's access is not its formal's declared access",
                ));
            }
            let lent = self.argument(argument, concerns)?;
            if lineage(self.machine, &tables.places, place)? != lent {
                return Err(self.foreign(
                    concerns,
                    "an invocation row's place is not the place the call lends",
                ));
            }
            self.byte_array_presentation(argument, parameter, concerns)?;
            let resource = self.borrowed_resource(parameter);
            let (expected_lender, parent, from, permitted) =
                self.source_lender(&lent, &argument.path, access, resource, concerns)?;
            let (obligation, lender) = claimed.take(before, place, access).ok_or_else(|| {
                self.foreign(
                    concerns,
                    "a loan the call forms has no exact occurrence row",
                )
            })?;
            if expected_lender.is_some_and(|expected| expected != lender) {
                return Err(self.foreign(
                    concerns,
                    "loan lender does not match its actual source resource",
                ));
            }
            // The argument's own loan is retained only when the result keeps
            // its whole place; a narrower retained region gets its own row.
            let lifetime = retained
                .next_if(|loan| {
                    !loan.upgraded_mutability
                        && loan.position == structural_position
                        && loan.path == argument.path
                })
                .map(|loan| loan.lifetime);
            let cut = {
                let (block, before) = self.graph.locate(before)?;
                (
                    block,
                    u32::try_from(before).map_err(|_| {
                        self.foreign(concerns, "loan cut exceeds descriptor coordinates")
                    })?,
                )
            };
            formed.push(Formed {
                upgrades_shared: false,
                obligation,
                invocation: Some(invocation),
                position,
                access,
                lineage: self.borrow_backing(
                    references,
                    &lent,
                    &argument.path,
                    resource,
                    cut,
                    concerns,
                )?,
                parent,
                lender,
                selected_parents: Box::default(),
                from,
                permitted,
                at: self.loan_position(before, concerns)?,
                formed_in: cut.0,
                lifetime,
                returned_by: None,
            });
            while let Some(narrower) = retained.next_if(|loan| loan.position == structural_position)
            {
                if !narrower.path.starts_with(&argument.path) {
                    return Err(
                        self.foreign(concerns, "a retained call region lies outside its argument")
                    );
                }
                let source_access = access;
                let resource = if narrower
                    .upgraded_view_descriptor(module, self.lowered, argument)
                    .is_some()
                {
                    BorrowedResource::ViewPayload
                } else {
                    resource
                };
                let access = if narrower.upgraded_mutability {
                    ReferenceAccess::Mutable
                } else {
                    access
                };
                let region = terminal_psi::StructuralArgument {
                    place: argument.place,
                    path: narrower.path,
                    access: argument.access,
                };
                let raw = self.argument(&region, concerns)?;
                let captured = self.interned(tables, &raw, concerns)?.ok_or_else(|| {
                    self.foreign(concerns, "a retained call region has no captured place row")
                })?;
                let (expected_lender, parent, from, permitted) =
                    self.source_lender(&raw, &region.path, source_access, resource, concerns)?;
                let (obligation, lender) =
                    claimed.take(before, captured, access).ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "a retained call region has no exact occurrence row",
                        )
                    })?;
                if expected_lender.is_some_and(|expected| expected != lender) {
                    return Err(self.foreign(
                        concerns,
                        "retained call region lender does not match its actual source resource",
                    ));
                }

                formed.push(Formed {
                    upgrades_shared: narrower.upgraded_mutability,
                    obligation,
                    invocation: None,
                    position,
                    access,
                    lineage: self.borrow_backing(
                        references,
                        &raw,
                        &region.path,
                        resource,
                        cut,
                        concerns,
                    )?,
                    parent,
                    lender,
                    selected_parents: Box::default(),
                    from,
                    permitted,
                    at: self.loan_position(before, concerns)?,
                    formed_in: cut.0,
                    lifetime: Some(narrower.lifetime),
                    returned_by: Some(invocation),
                });
            }
        }
        if retained.next().is_some() {
            return Err(self.foreign(
                concerns,
                "returned reference lifetime has no borrowed argument occurrence",
            ));
        }
        Ok(())
    }

    fn loan_position(
        &self,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<terminal_semantics::descriptor_lifetimes::DescriptorPosition> {
        let (block, position) = self.graph.locate(point)?;
        let length = self
            .lowered
            .blocks
            .iter()
            .find(|row| row.id == block)
            .ok_or_else(|| self.foreign(concerns, "loan has no block"))?
            .operations
            .len();
        let position = u32::try_from(position.min(length))
            .map_err(|_| self.foreign(concerns, "loan occurrence exceeds its descriptor graph"))?;
        Ok((block, position))
    }

    #[allow(clippy::too_many_arguments)]
    fn reference_loan(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &terminal_psi::Operation,
        before: ProgramPoint,
        flow: Option<
            &std::collections::BTreeMap<
                terminal_semantics::descriptor_lifetimes::DescriptorPosition,
                terminal_semantics::descriptor_lifetimes::DescriptorFlowStep,
            >,
        >,
        predecessors: Option<&terminal_semantics::descriptor_lifetimes::FlowPredecessors<'_>>,
        cutoff: Option<&terminal_semantics::descriptor_lifetimes::DeadTailCutoff>,
        claimed: &mut LoanOccurrences,
        formed: &mut Vec<Formed>,
    ) -> Checked<()> {
        use terminal_psi::OperationKind;
        use terminal_semantics::descriptor_lifetimes::{
            DescriptorLocation, descriptor_location_lifetime, descriptor_location_lifetime_indexed,
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation.result.as_structural();
        if !matches!(
            &operation.kind,
            OperationKind::EstablishReference { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
        ) {
            return Ok(());
        }
        let result = result
            .ok_or_else(|| self.foreign(concerns, "loan formation has no descriptor result"))?;
        let at = self.loan_position(before, concerns)?;
        let upgrades_shared = matches!(operation.kind, OperationKind::UpgradeMutability { .. });
        let formation::Formation {
            captured,
            access,
            lineage,
            expected_lender,
            parent,
            from,
            permitted,
        } = self.loan_formation(references, tables, operation, result, at, concerns)?;
        let (obligation, lender) = claimed.take(before, captured, access).ok_or_else(|| {
            self.foreign(
                concerns,
                "reference formation has no exact Loan occurrence row",
            )
        })?;
        if expected_lender.is_some_and(|expected| expected != lender) {
            return Err(self.foreign(
                concerns,
                "reference lender does not match its actual source resource",
            ));
        }
        let flow = flow.ok_or_else(|| {
            self.unsupported(concerns, "persistent loan has no complete descriptor flow")
        })?;
        let lifetime = if let Some(predecessors) = predecessors {
            descriptor_location_lifetime_indexed(
                flow,
                predecessors,
                cutoff,
                at,
                &DescriptorLocation::whole(result.place),
            )
        } else {
            descriptor_location_lifetime(flow, at, &DescriptorLocation::whole(result.place))
        };
        if lifetime.live.contains(&at) && !lifetime.reborrows_previous() {
            return Err(self.unsupported(
                concerns,
                "persistent loan crosses its own formation without a fresh occurrence",
            ));
        }

        formed.push(Formed {
            upgrades_shared,
            obligation,
            invocation: None,
            position: 0,
            access,
            lineage,
            parent,
            lender,
            selected_parents: Box::default(),
            from,
            permitted,
            at,
            formed_in: at.0,
            lifetime: Some(lifetime),
            returned_by: None,
        });
        Ok(())
    }

    pub(super) fn released_reference(
        &self,
        source: semantic_vocabulary::PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
        concerns: Construct,
    ) -> Checked<super::Lineage> {
        let place = self.stored_at(source, path, concerns)?;
        let owner = terminal_semantics::structural_argument_source(self.lowered, source, 0);
        if owner
            .as_ref()
            .is_some_and(|owner| owner.access != StructuralAccess::Owned)
            || place
                .segments
                .contains(&terminal_check_tables::bindings::Segment::Referent)
        {
            return Err(self.unsupported(concerns,
                "reference release through borrowed storage needs its exact restoration and child closure"));
        }
        let root_type = self.root_type(source, concerns)?;
        if terminal_semantics::inline_descriptor_type(
            self.module.types.structural_types.iter(),
            root_type,
            path,
        )
        .is_none()
        {
            return Err(self.foreign(concerns, "reference release names no descriptor"));
        }
        // Disposition consumes the descriptor stored in this home, never its
        // backing. Literal descriptors and owned block arrivals have the same
        // custody as other owned homes; the shared source query authenticates
        // their actual producer or arrival rather than guessing from root kind.
        if !owner.is_some_and(|owner| owner.access == StructuralAccess::Owned) {
            return Err(self.unsupported(
                concerns,
                "reference release without an owned descriptor home",
            ));
        }
        Ok(place)
    }

    /// A retained loan constrains every use of its backing until its actual
    /// carriers are disposed, even after their last observation. Future-use
    /// liveness can propose a release, but cannot itself return custody.
    /// Only an authenticated transported descriptor may use an exclusive
    /// loan; a shared loan permits observation but no write through any alias.
    #[allow(clippy::too_many_arguments)]
    fn uses_retained_loan(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        loan_idx: usize,
        loan: &Formed,
        formed: &[Formed],
        post_loans: &PostRetentionLoanIndex<'_>,
        cleanup_cohorts: &CleanupCohorts,
        prepared: &mut PreparedSiteEffects,
        events: &mut Vec<(usize, u32, LoanCheckEvent)>,
    ) -> Checked<Option<(Construct, LoanConflict)>> {
        let Some(lifetime) = &loan.lifetime else {
            return Ok(None);
        };
        events.clear();
        if prepared.release_ops.len() <= lifetime.authorized.len() {
            for (release_idx, release) in prepared.release_ops.iter().enumerate() {
                if lifetime
                    .authorized
                    .get(&release.at)
                    .is_some_and(|names| names.contains(&release.descriptor))
                {
                    events.push((
                        release.block_idx,
                        release.pos,
                        LoanCheckEvent::Release { release_idx },
                    ));
                }
            }
        } else {
            for (&at, names) in &lifetime.authorized {
                if names.is_empty() {
                    continue;
                }
                let Some(block_idx) = prepared.block_index(at.0) else {
                    continue;
                };
                if let Ok(release_idx) = prepared
                    .release_ops
                    .binary_search_by_key(&(block_idx, at.1), |release| {
                        (release.block_idx, release.pos)
                    })
                {
                    let release = &prepared.release_ops[release_idx];
                    if names.contains(&release.descriptor) {
                        events.push((block_idx, at.1, LoanCheckEvent::Release { release_idx }));
                    }
                }
            }
        }
        let push_position =
            |at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
             events: &mut Vec<(usize, u32, LoanCheckEvent)>| {
                let Some(block_idx) = prepared.block_index(at.0) else {
                    return;
                };
                let op_count = self.lowered.blocks[block_idx].operations.len();
                let pos = at.1 as usize;
                if pos < op_count {
                    events.push((block_idx, at.1, LoanCheckEvent::Operation));
                } else if pos == op_count {
                    events.push((block_idx, at.1, LoanCheckEvent::Terminator));
                }
            };
        for &at in &lifetime.live {
            push_position(at, events);
        }
        for (&at, names) in &lifetime.surviving {
            if !names.is_empty() {
                push_position(at, events);
            }
        }
        for &(block_idx, edge_pos, edge, ordinal, action_idx) in &cleanup_cohorts.by_loan[loan_idx]
        {
            let term_pos = crate::position(
                self.lowered.blocks[block_idx].operations.len(),
                self.machine,
            )?;
            events.push((
                block_idx,
                term_pos,
                LoanCheckEvent::Cleanup {
                    edge_pos,
                    edge,
                    ordinal,
                    action_idx,
                },
            ));
        }
        events.sort_unstable();
        events.dedup();
        for &(block_idx, pos, event) in events.iter() {
            let block = &self.lowered.blocks[block_idx];
            let at = (block.id, pos);
            match event {
                LoanCheckEvent::Release { release_idx } => {
                    let concerns = prepared.release_ops[release_idx].concerns;
                    for &child_idx in post_loans.holding_at(at) {
                        let child = &formed[child_idx];
                        if self.may_descend(child, loan, formed, post_loans.by_obligation)? {
                            return Ok(Some((concerns, LoanConflict::ReleaseBeforeChildren)));
                        }
                    }
                }
                LoanCheckEvent::Operation => {
                    let effects = prepared.operation_effects(self, references, block_idx, pos)?;
                    let concerns = effects.concerns;
                    for (place, backing, touch) in &effects.touches {
                        if let Some(conflict) = self.prepared_conflict(
                            references, loan, formed, post_loans, place, backing, *touch, at,
                        )? {
                            return Ok(Some((concerns, conflict)));
                        }
                    }
                }
                LoanCheckEvent::Terminator => {
                    let effects = prepared.terminator_effects(self, references, block_idx, pos)?;
                    let concerns = effects.concerns;
                    for (place, backing, touch) in &effects.touches {
                        if let Some(conflict) = self.prepared_conflict(
                            references, loan, formed, post_loans, place, backing, *touch, at,
                        )? {
                            return Ok(Some((concerns, conflict)));
                        }
                    }
                }
                LoanCheckEvent::Cleanup {
                    edge_pos,
                    edge,
                    ordinal,
                    action_idx,
                } => {
                    let concerns = Construct::Edge(edge);
                    let effects = prepared.cleanup_effects(
                        self, references, block_idx, edge_pos, edge, ordinal, action_idx,
                    )?;
                    if competing_borrows(
                        loan.access,
                        &loan.lineage,
                        ReferenceAccess::Mutable,
                        &effects.cleaned,
                    )
                    .is_some()
                        && !self.returned_borrow_leaves_private_carrier(
                            loan,
                            &block.terminator,
                            (edge, ordinal),
                            effects,
                            cleanup_cohorts,
                        )
                    {
                        return Ok(Some((concerns, LoanConflict::ChangeWhileBorrowed)));
                    }
                    if let Some(accesses) = &effects.accesses {
                        for (raw, backing, access) in accesses {
                            if competing_borrows(loan.access, &loan.lineage, *access, backing)
                                .is_some()
                                && ((access.is_exclusive() && !loan.access.is_exclusive())
                                    || !self.authorized_cleanup_reference(
                                        loan,
                                        raw,
                                        edge,
                                        ordinal,
                                        formed,
                                        post_loans.by_obligation,
                                        cleanup_cohorts,
                                    )?)
                            {
                                return Ok(Some((
                                    concerns,
                                    if access.is_exclusive() {
                                        LoanConflict::ChangeWhileBorrowed
                                    } else {
                                        LoanConflict::ObserveWhileExclusive
                                    },
                                )));
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Whether one prepared storage effect at `at` conflicts with a retained
    /// loan: a read of exclusively lent storage, or a change of lent storage,
    /// not made through a descriptor the loan authorizes.
    #[allow(clippy::too_many_arguments)]
    fn prepared_conflict(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        loan: &Formed,
        formed: &[Formed],
        post_loans: &PostRetentionLoanIndex<'_>,
        place: &super::Lineage,
        backing: &LoanRegion,
        touch: Touch,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> Checked<Option<LoanConflict>> {
        let access = match touch {
            Touch::Read | Touch::AtomicChange => ReferenceAccess::Shared,
            Touch::Change | Touch::CallUpgrade | Touch::NativeWrite => ReferenceAccess::Mutable,
        };
        if competing_borrows(loan.access, &loan.lineage, access, backing).is_none() {
            return Ok(None);
        }
        if matches!(touch, Touch::Read | Touch::Change)
            && let Some((DescriptorPathSegment::Referent, before)) = place.segments.split_last()
            && let LoanRegion::Storage(touched) = backing
            && post_loans.formed_at(at).iter().any(|&idx| {
                let argument = &formed[idx];
                argument
                    .from
                    .as_ref()
                    .is_some_and(|slot| slot.root == place.root && slot.path == before)
                    && self.borrows_stored_input_through(references, argument, loan)
                    && matches!(&argument.lineage, LoanRegion::Storage(target)
                        if target.same_single_region(touched))
            })
        {
            return Ok(None);
        }
        let conflict = match touch {
            // A scalar address argument carries no reference loan. Any proven
            // overlapping live loan conflicts with this write through it.
            Touch::NativeWrite => return Ok(Some(LoanConflict::ChangeWhileBorrowed)),
            Touch::Read => LoanConflict::ObserveWhileExclusive,
            Touch::Change | Touch::CallUpgrade | Touch::AtomicChange => {
                LoanConflict::ChangeWhileBorrowed
            }
        };
        // A shared parent may be suspended by an explicitly upgraded child.
        // Only the child's live exclusive descriptor can perform that write.
        let exclusive_descendant = touch == Touch::Change && !loan.access.is_exclusive();
        Ok((!self.authorized_reference(
            references,
            loan,
            place,
            at,
            formed,
            post_loans,
            exclusive_descendant,
        )?)
        .then_some(conflict))
    }

    // Returning a value transfers its retained borrow before private cleanup. A
    // descriptor in an owned input can be disposed there while the result keeps
    // the original referent. Writes to that referent still conflict.
    fn returned_borrow_leaves_private_carrier(
        &self,
        loan: &Formed,
        terminator: &terminal_psi::Terminator,
        action: (EdgeId, u32),
        effects: &PreparedCleanupEffects,
        cohorts: &CleanupCohorts,
    ) -> bool {
        let terminal_psi::Terminator::ReturnStructural { source, .. } = terminator else {
            return false;
        };
        let (Some(carrier), LoanRegion::Storage(lent), LoanRegion::Storage(cleaned)) =
            (&loan.from, &loan.lineage, &effects.cleaned)
        else {
            return false;
        };
        let (Some(lent), Some(cleaned)) = (lent.single_place(), cleaned.single_place()) else {
            return false;
        };
        if effects.accesses.is_some()
            || loan.lender != Lender::Incoming
            || !self.lowered.structural_parameters.iter().any(|parameter| {
                parameter.place == carrier.root && parameter.access == StructuralAccess::Owned
            })
            || carrier.path.contains(&DescriptorPathSegment::Referent)
            || cleaned.root != carrier.root
            || !carrier.path.starts_with(&cleaned.segments)
            || lent.root != carrier.root
            || !lent
                .segments
                .strip_prefix(carrier.path.as_slice())
                .is_some_and(|suffix| suffix.first() == Some(&DescriptorPathSegment::Referent))
        {
            return false;
        }
        cohorts
            .by_action
            .get(&action)
            .and_then(|entries| {
                entries
                    .iter()
                    .find(|entry| entry.obligation == loan.obligation)
            })
            .is_some_and(|entry| {
                !entry.cohort.surviving.is_empty()
                    && entry
                        .cohort
                        .surviving
                        .iter()
                        .all(|name| name.root == *source)
            })
    }

    fn cleanup_cohorts(
        &self,
        formed: &[Formed],
        flow: &std::collections::BTreeMap<(semantic_vocabulary::EdgeId, u32), DescriptorFlowStep>,
        header_ends: &[BorrowedHeaderEnd],
    ) -> Checked<CleanupCohorts> {
        let mut rosters = Vec::new();
        for (block_idx, block) in self.lowered.blocks.iter().enumerate() {
            let at = (
                block.id,
                crate::position(block.operations.len(), self.machine)?,
            );
            for (edge_pos, (edge, actions)) in block.terminator.cleanup_rosters().enumerate() {
                if actions.is_empty() {
                    continue;
                }
                let mut killed = Vec::with_capacity(actions.len());
                for action in actions {
                    killed.push(
                        self.stored_at(action.place(), action.path(), Construct::Edge(edge))?
                            .descriptor_location()
                            .ok_or_else(|| {
                                self.unsupported(
                                    Construct::Edge(edge),
                                    "cleanup consumption has no exact carrier spelling",
                                )
                            })?,
                    );
                }
                rosters.push((block_idx, edge_pos, edge, at, killed));
            }
        }
        let mut by_loan = vec![Vec::new(); formed.len()];
        let mut by_action: std::collections::BTreeMap<(EdgeId, u32), Vec<CleanupEntry>> =
            std::collections::BTreeMap::new();
        for (block_idx, edge_pos, edge, at, killed) in &rosters {
            let ended = header_ends
                .binary_search_by_key(edge, |end| end.edge)
                .ok()
                .map(|position| &header_ends[position]);
            for (loan_idx, loan) in formed.iter().enumerate() {
                let Some(life) = &loan.lifetime else {
                    continue;
                };
                let mut surviving = life.surviving.get(at).cloned().unwrap_or_default();
                let mut authorized = life.authorized.get(at).cloned().unwrap_or_default();
                // Ancestor liveness already includes every surviving descendant.
                if let Some(end) = ended.filter(|end| !holds(life, &end.target)) {
                    let live = |name: &DescriptorLocation| {
                        !name.path.is_empty() || !end.places.contains(&name.root)
                    };
                    surviving.retain(live);
                    authorized.retain(live);
                }
                for (action_idx, consumed) in killed.iter().enumerate() {
                    if surviving.is_empty() && authorized.is_empty() {
                        break;
                    }
                    let ordinal = crate::position(action_idx, self.machine)?;
                    if !surviving.is_empty() {
                        by_loan[loan_idx].push((*block_idx, *edge_pos, *edge, ordinal, action_idx));
                    }
                    by_action
                        .entry((*edge, ordinal))
                        .or_default()
                        .push(CleanupEntry {
                            obligation: loan.obligation,
                            cohort: CleanupCohort {
                                surviving: surviving.clone(),
                                authorized: authorized.clone(),
                            },
                        });
                    if let Some(step) = flow.get(&(*edge, ordinal)) {
                        // A payload formation is not a carrier transfer. Both
                        // rosters follow authority derivations, with MAY union
                        // and MUST requiring every inverse source spelling.
                        surviving = step.transport_authority(&surviving, true);
                        authorized = step.transport_authority(&authorized, false);
                    }
                    surviving.retain(|name| !consumed.contains(name));
                    authorized.retain(|name| !consumed.contains(name));
                }
            }
        }
        Ok(CleanupCohorts { by_loan, by_action })
    }

    #[allow(clippy::too_many_arguments)]
    fn authorized_cleanup_reference(
        &self,
        loan: &Formed,
        raw: &super::Lineage,
        edge: semantic_vocabulary::EdgeId,
        ordinal: u32,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
        cohorts: &CleanupCohorts,
    ) -> Checked<bool> {
        let Some(crossing) = raw
            .segments
            .iter()
            .rposition(|segment| *segment == terminal_check_tables::bindings::Segment::Referent)
        else {
            return Ok(false);
        };
        let descriptor = DescriptorLocation::captured(raw.root, &raw.segments[..crossing])
            .ok_or_else(|| {
                self.unsupported(
                    Construct::Edge(edge),
                    "cleanup access has no retained descriptor identity",
                )
            })?;
        let Some(entries) = cohorts.by_action.get(&(edge, ordinal)) else {
            return Ok(false);
        };
        for entry in entries {
            if entry.cohort.surviving.is_empty() || !entry.cohort.authorized.contains(&descriptor) {
                continue;
            }
            if entry.obligation == loan.obligation {
                return Ok(true);
            }
            let candidate = self.loan_parent(
                entry.obligation,
                formed,
                by_obligation,
                Construct::Edge(edge),
            )?;
            if self.descends(candidate, loan, formed, by_obligation)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn cleanup_reference_accesses(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        edge: semantic_vocabulary::EdgeId,
        ordinal: u32,
        cleanup: &terminal_psi::OwnedCleanupInvocation,
    ) -> Checked<Vec<(super::Lineage, LoanRegion, ReferenceAccess)>> {
        let concerns = Construct::Edge(edge);
        let mut accesses = self
            .cleanup_writes
            .iter()
            .filter(|write| {
                write.edge == edge
                    && write.action_ordinal == ordinal
                    && write.content == terminal_check_tables::bindings::Content::Overwritten
            })
            .map(|write| {
                (
                    super::Lineage {
                        root: write.captured.root,
                        segments: write.captured.path.clone(),
                    },
                    LoanRegion::Storage(Backing::direct(super::Lineage {
                        root: write.backing.root,
                        segments: write.backing.path.clone(),
                    })),
                    ReferenceAccess::Mutable,
                )
            })
            .collect::<Vec<_>>();
        let root = self
            .lowered
            .structural_place_type(cleanup.subject.place)
            .ok_or_else(|| self.foreign(concerns, "cleanup subject has no type"))?;
        let inventory = terminal_semantics::descriptor_results::DescriptorSlotKind::References
            .inventory(self.types, cleanup.subject.place, cleanup.structural_type)
            .ok_or_else(|| {
                self.unsupported(concerns, "cleanup has no finite reference access inventory")
            })?;
        let (block, before) = self.graph.locate(ProgramPoint::BeforeCleanup {
            edge,
            action_ordinal: ordinal,
        })?;
        let position = (block, crate::position(before, self.machine)?);
        for leaf in inventory.slots {
            let path = descriptor_path(self.types, cleanup.structural_type, &leaf.path)
                .ok_or_else(|| self.unsupported(concerns, "cleanup reference access is untyped"))?;
            let mut actual = cleanup.subject.path.clone();
            actual.extend(path);
            actual.push(terminal_psi::StructuralPathSegment::Referent);
            if !terminal_semantics::reference_source_projection_accessible(
                self.types.iter(),
                root,
                terminal_psi::StructuralMultiplicity::Affine,
                StructuralAccess::Owned,
                &actual,
                StructuralAccess::SharedBorrow,
            ) {
                continue;
            }
            let raw = self.stored_at(cleanup.subject.place, &actual, concerns)?;
            let mut descriptor = raw.descriptor_location().ok_or_else(|| {
                self.unsupported(concerns, "cleanup read has no exact captured path")
            })?;
            if descriptor.path.pop() != Some(DescriptorPathSegment::Referent) {
                return Err(self.unsupported(concerns, "cleanup reference has no final referent"));
            }
            let owner = terminal_psi::InvocationOwner::Cleanup {
                edge,
                action_ordinal: ordinal,
            };
            let access = references
                .provider_access_at_invocation(
                    self.module,
                    self.lowered,
                    position,
                    owner,
                    &descriptor,
                )
                .map_err(|reason| self.unsupported(concerns, reason))?;
            let backing = match access {
                Some(access) => LoanRegion::Provider(access),
                None => LoanRegion::Storage(
                    self.cleanup_backing(references, &raw, edge, ordinal, concerns)?,
                ),
            };
            accesses.push((raw, backing, ReferenceAccess::Shared));
        }
        Ok(accesses)
    }

    fn authorized_reference(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        loan: &Formed,
        place: &super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        formed: &[Formed],
        post_loans: &PostRetentionLoanIndex<'_>,
        exclusive_descendant: bool,
    ) -> Checked<bool> {
        let crossing = place
            .segments
            .iter()
            .rposition(|step| *step == terminal_check_tables::bindings::Segment::Referent);
        let descriptor = if let Some(crossing) = crossing {
            super::Lineage {
                root: place.root,
                segments: place.segments[..crossing].to_vec(),
            }
        } else if let Some(crossing) =
            terminal_semantics::descriptor_lifetimes::view_element_descriptor_prefix(
                self.types,
                self.root_type(place.root, Construct::Machine)?,
                &place.segments,
            )
            .map_err(|reason| self.unsupported(Construct::Machine, reason))?
        {
            super::Lineage {
                root: place.root,
                segments: place.segments[..crossing].to_vec(),
            }
        } else if matches!(self.shape(place, Construct::Machine)?, super::Shape::View)
            || matches!(self.shape(place, Construct::Machine)?, super::Shape::Typed(ty)
                if terminal_semantics::descriptor_results::is_descriptor(self.types.iter(), ty))
        {
            place.clone()
        } else if self.incoming(place.root).is_some()
            && matches!(
                self.root_kind(place.root, Construct::Machine)?,
                StructuralPlaceKind::BlockParameter { .. }
            )
        {
            super::Lineage {
                root: place.root,
                segments: Vec::new(),
            }
        } else {
            return Ok(false);
        };
        let descriptor = descriptor.descriptor_location().ok_or_else(|| {
            self.unsupported(
                Construct::Obligation(loan.obligation),
                "reference authorization has no exact descriptor path",
            )
        })?;
        let holding = post_loans.holding_at(at);
        for &candidate_idx in holding {
            let candidate = &formed[candidate_idx];
            if exclusive_descendant && !candidate.access.is_exclusive() {
                continue;
            }
            if candidate.lifetime.as_ref().is_some_and(|life| {
                life.surviving
                    .get(&at)
                    .is_some_and(|names| !names.is_empty())
                    && life
                        .authorized
                        .get(&at)
                        .is_some_and(|names| names.contains(&descriptor))
            }) && (candidate.obligation == loan.obligation
                || self.descends(candidate, loan, formed, post_loans.by_obligation)?)
            {
                return Ok(true);
            }
        }
        let candidates = holding.iter().filter_map(|&idx| {
            let loan = &formed[idx];
            loan.lifetime.as_ref().map(|life| (loan.obligation, life))
        });
        // Most accesses have one loan authorized on every incoming edge.
        // Ask which borrow the value carries only when those edges differ.
        if !candidates.clone().any(|(_, life)| {
            life.surviving
                .get(&at)
                .is_some_and(|names| names.contains(&descriptor))
        }) {
            return Ok(false);
        }
        let Ok(terminal_semantics::BorrowedLoanSources::Selected(choice)) =
            terminal_semantics::borrowed_loan_sources(
                self.module,
                self.lowered,
                references,
                at,
                &descriptor,
                candidates,
            )
        else {
            return Ok(false);
        };
        let concerns = Construct::Obligation(loan.obligation);
        let mut relevant = false;
        for identity in choice.loans() {
            let candidate =
                self.loan_parent(identity, formed, post_loans.by_obligation, concerns)?;
            if choice.includes_incoming() && candidate.lender != Lender::Incoming {
                return Ok(false);
            }
            if !candidate.can_govern_same_use(loan) {
                continue;
            }
            if exclusive_descendant && !candidate.access.is_exclusive() {
                return Ok(false);
            }
            relevant = true;
            if candidate.obligation != loan.obligation
                && !self.descends(candidate, loan, formed, post_loans.by_obligation)?
            {
                return Ok(false);
            }
        }
        Ok(relevant)
    }

    fn successor_conflict(&self, at: Construct, conflict: LoanConflict) -> Refusal {
        let detail = match conflict {
            LoanConflict::TwiceExclusive => {
                "the successor would borrow one place as mutable more than once"
            }
            LoanConflict::ExclusiveAndShared => {
                "the successor would borrow one place as both mutable and read-only"
            }
            _ => "the successor borrow exceeds its source permission",
        };
        crate::refusal(
            RefusalReason::ConflictingLoan(conflict),
            self.machine,
            at,
            detail,
        )
    }

    /// An edge transports the original borrow, not a fresh incoming resource.
    /// Capture all actuals before binding names or cleaning the old frontier.
    fn successor_borrows(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        formed: &[Formed],
        active_loans: &ActiveLoanIndex,
    ) -> Checked<()> {
        for block in &self.lowered.blocks {
            let successors = block.terminator.successor_edges();
            let arguments = block.terminator.successor_block_arguments();
            let mut cleanup_rosters = None;
            for ((edge, target), arguments) in successors.into_iter().zip(arguments) {
                let concerns = Construct::Edge(edge);
                let target = self.block(target)?;
                if arguments.len() != target.structural_parameters.len() {
                    return Err(self.foreign(concerns, "successor borrow telescope is incomplete"));
                }
                let at = self.loan_position(ProgramPoint::Edge(edge), concerns)?;
                let mut captured = Vec::new();
                for (argument, parameter) in arguments.iter().zip(&target.structural_parameters) {
                    let Some(access) = reference_access(parameter.access) else {
                        continue;
                    };
                    let raw = self.argument(argument, concerns)?;
                    let resource = self.borrowed_resource(parameter);
                    let (_, parent, from, permitted) =
                        self.source_lender(&raw, &argument.path, access, resource, concerns)?;
                    if !permitted
                        || access.is_exclusive() && parent == Some(ReferenceAccess::Shared)
                    {
                        return Err(crate::refusal(
                            RefusalReason::Conflict,
                            self.machine,
                            concerns,
                            "successor borrow exceeds its original parent access",
                        ));
                    }
                    let backing = self.borrow_backing(
                        references,
                        &raw,
                        &argument.path,
                        resource,
                        at,
                        concerns,
                    )?;
                    if let Some(descriptor) = from {
                        // Forwarding checks every input permission; it does not
                        // select one immediate parent for a new loan.
                        terminal_semantics::borrowed_loan_sources(
                            self.module,
                            self.lowered,
                            references,
                            at,
                            &descriptor,
                            active_loans.at(at).filter_map(|idx| {
                                let loan = &formed[idx];
                                loan.lifetime.as_ref().map(|life| (loan.obligation, life))
                            }),
                        )
                        .map_err(|reason| self.unsupported(concerns, reason))?;
                    }
                    for (other_access, other) in &captured {
                        if let Some(conflict) =
                            competing_borrows(access, &backing, *other_access, other)
                        {
                            return Err(self.successor_conflict(concerns, conflict));
                        }
                    }
                    let mut pre_loans: Option<PostRetentionLoanIndex<'_>> = None;
                    for loan in formed {
                        if loan
                            .lifetime
                            .as_ref()
                            .is_some_and(|life| life.live.contains(&at))
                            && let Some(conflict) =
                                competing_borrows(loan.access, &loan.lineage, access, &backing)
                        {
                            let index = pre_loans.get_or_insert_with(|| {
                                PostRetentionLoanIndex::build(formed, active_loans.by_obligation())
                            });
                            if !self.authorized_reference(
                                references, loan, &raw, at, formed, index, false,
                            )? {
                                return Err(self.successor_conflict(concerns, conflict));
                            }
                        }
                    }
                    captured.push((access, backing));
                }
                if captured.is_empty() {
                    continue;
                }
                let rosters = cleanup_rosters.get_or_insert_with(|| {
                    let mut rosters = block.terminator.cleanup_rosters().collect::<Vec<_>>();
                    rosters.sort_unstable_by_key(|(edge, _)| *edge);
                    rosters
                });
                let position = rosters
                    .binary_search_by_key(&edge, |(edge, _)| *edge)
                    .map_err(|_| {
                        self.foreign(concerns, "successor borrow lost its cleanup edge")
                    })?;
                let actions = rosters[position].1;
                for (ordinal, action) in actions.iter().enumerate() {
                    let ordinal = crate::position(ordinal, self.machine)?;
                    let cleaned = self.stored_at(action.place(), action.path(), concerns)?;
                    let backing = LoanRegion::Storage(
                        self.cleanup_backing(references, &cleaned, edge, ordinal, concerns)?,
                    );
                    if captured.iter().any(|(access, capture)| {
                        competing_borrows(*access, capture, ReferenceAccess::Mutable, &backing)
                            .is_some()
                    }) {
                        return Err(crate::refusal(
                            RefusalReason::Conflict,
                            self.machine,
                            concerns,
                            "successor cleanup changes the backing of a captured borrow",
                        ));
                    }
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        for (_, backing, effect) in
                            self.cleanup_reference_accesses(references, edge, ordinal, cleanup)?
                        {
                            if captured.iter().any(|(access, capture)| {
                                competing_borrows(*access, capture, effect, &backing).is_some()
                            }) {
                                return Err(crate::refusal(
                                    RefusalReason::Conflict,
                                    self.machine,
                                    concerns,
                                    "successor cleanup conflicts with a captured borrow",
                                ));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn parents(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        module: &terminal_psi::TerminalModule,
        formed: &mut [Formed],
        active_loans: &ActiveLoanIndex,
    ) -> Checked<()> {
        use terminal_semantics::BorrowedLoanSources;
        let mut selections = Vec::new();
        for (position, loan) in formed.iter().enumerate() {
            let Some(descriptor) = &loan.from else {
                if loan.lender == Lender::Selected {
                    return Err(self.foreign(
                        Construct::Obligation(loan.obligation),
                        "selected loan has no reference descriptor",
                    ));
                }
                continue;
            };
            let concerns = Construct::Obligation(loan.obligation);
            let sources = terminal_semantics::borrowed_loan_sources(
                module,
                self.lowered,
                references,
                loan.at,
                descriptor,
                active_loans
                    .at(loan.at)
                    .filter(|&idx| formed[idx].obligation != loan.obligation)
                    .filter_map(|idx| {
                        let other = &formed[idx];
                        other.lifetime.as_ref().map(|life| (other.obligation, life))
                    }),
            )
            .map_err(|reason| self.unsupported(concerns, reason))?;
            let claimed = match sources {
                BorrowedLoanSources::Selected(choice) => {
                    let mut parents = choice.loans().collect::<Vec<_>>();
                    parents.sort_unstable();
                    parents.dedup();
                    self.check_selected_parents(
                        loan,
                        &parents,
                        choice.includes_incoming(),
                        formed,
                        active_loans.by_obligation(),
                    )?;
                    selections.push((position, parents));
                    Lender::Selected
                }
                other => loan_lender(
                    other
                        .single()
                        .map_err(|reason| self.unsupported(concerns, reason))?,
                ),
            };
            if loan.lender != claimed {
                return Err(self.foreign(
                    concerns,
                    &format!(
                        "reborrow names a different immediate parent occurrence: claimed {:?}, actual {:?}, descriptor {:?}, formed {:?}",
                        loan.lender, claimed, descriptor, loan.at,
                    ),
                ));
            }
            if let Lender::Loan(parent) = claimed {
                let owner =
                    self.loan_parent(parent, formed, active_loans.by_obligation(), concerns)?;
                let preserves_backing = match (&loan.lineage, &owner.lineage) {
                    (LoanRegion::Storage(child), LoanRegion::Storage(parent))
                        if owner.lender == Lender::Selected =>
                    {
                        child.projections_from(std::iter::once(parent))
                    }
                    _ => loan.lineage.respects_parent(&owner.lineage),
                };
                if !preserves_backing {
                    return Err(self.foreign(
                        concerns,
                        &format!(
                            "reborrow changes its parent's original captured referent: parent {:?}, child {:?} at {:?}, descriptor {:?}",
                            owner.lineage, loan.lineage, loan.at, loan.from,
                        ),
                    ));
                }
            }
        }
        for (position, parents) in selections {
            formed[position].selected_parents = parents.into_boxed_slice();
        }
        Ok(())
    }

    fn loan_parent<'loans>(
        &self,
        identity: ObligationId,
        formed: &'loans [Formed],
        by_obligation: &[Option<usize>],
        concerns: Construct,
    ) -> Checked<&'loans Formed> {
        by_obligation
            .get(index(identity.get()))
            .copied()
            .flatten()
            .and_then(|slot| formed.get(slot))
            .ok_or_else(|| {
                self.foreign(concerns, "loan ancestry names no actual parent occurrence")
            })
    }

    fn check_selected_parents(
        &self,
        child: &Formed,
        parents: &[ObligationId],
        includes_incoming: bool,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
    ) -> Checked<()> {
        let concerns = Construct::Obligation(child.obligation);
        let mut owners = Vec::with_capacity(parents.len());
        for &identity in parents {
            let parent = self.loan_parent(identity, formed, by_obligation, concerns)?;
            // A caller/local join is proved for the one recurring view whose
            // initial lender is this input. Its descendants can only assume a
            // relationship to that local parent while the occurrence exists.
            if includes_incoming && parent.lender != Lender::Incoming {
                return Err(
                    self.unsupported(concerns, "a returning view has a distinct initial lender")
                );
            }
            let compatible = match parent.access {
                ReferenceAccess::Shared => {
                    child.access == ReferenceAccess::Shared || child.upgrades_shared
                }
                ReferenceAccess::Mutable => true,
                ReferenceAccess::WriteOnly => child.access == ReferenceAccess::WriteOnly,
            };
            if !compatible {
                return Err(crate::refusal(
                    RefusalReason::Conflict,
                    self.machine,
                    concerns,
                    "reborrow exceeds the access of an incoming loan",
                ));
            }
            let LoanRegion::Storage(owner) = &parent.lineage else {
                return Err(self.unsupported(concerns, "selected loan has no captured storage"));
            };
            owners.push(owner);
        }
        if let LoanRegion::Storage(child) = &child.lineage
            && !owners.is_empty()
            && child.projections_from(owners.iter().copied())
        {
            return Ok(());
        }
        Err(self.foreign(
            concerns,
            "a reborrow does not preserve the storage of each incoming loan",
        ))
    }

    /// Every possible parent that overlaps the competing loan must descend
    /// from it. A parent of another possible address grants no permission.
    fn descends(
        &self,
        child: &Formed,
        parent: &Formed,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
    ) -> Checked<bool> {
        self.ancestry(
            child,
            parent,
            formed,
            by_obligation,
            formed.len(),
            false,
            &mut Vec::new(),
        )
    }

    fn may_descend(
        &self,
        child: &Formed,
        parent: &Formed,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
    ) -> Checked<bool> {
        self.ancestry(
            child,
            parent,
            formed,
            by_obligation,
            formed.len(),
            true,
            &mut Vec::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn ancestry<'loans>(
        &self,
        mut child: &'loans Formed,
        target: &Formed,
        formed: &'loans [Formed],
        by_obligation: &[Option<usize>],
        mut remaining: usize,
        any: bool,
        cache: &mut Vec<Option<Ancestry>>,
    ) -> Checked<bool> {
        let concerns = Construct::Obligation(child.obligation);
        while remaining > 0 {
            remaining -= 1;
            if let Lender::Loan(identity) = child.lender {
                if identity == target.obligation {
                    return Ok(true);
                }
                child = self.loan_parent(identity, formed, by_obligation, concerns)?;
                continue;
            }
            if child.selected_parents.is_empty() {
                return Ok(false);
            }
            let position = index(child.obligation.get());
            match cache.get(position).copied().flatten() {
                Some(Ancestry::Checked(verdict)) => return Ok(verdict),
                Some(Ancestry::Visiting) => {
                    return Err(
                        self.foreign(concerns, "loan ancestry does not reach an original lender")
                    );
                }
                None => {}
            }
            if position >= cache.len() {
                cache.resize(position + 1, None);
            }
            cache[position] = Some(Ancestry::Visiting);
            let mut decisive = None;
            let mut relevant = false;
            for &identity in child.immediate_parents() {
                let choice = self.loan_parent(identity, formed, by_obligation, concerns)?;
                if !any && !choice.can_govern_same_use(target) {
                    continue;
                }
                relevant = true;
                let related = identity == target.obligation
                    || self.ancestry(
                        choice,
                        target,
                        formed,
                        by_obligation,
                        remaining,
                        any,
                        cache,
                    )?;
                if related == any {
                    decisive = Some(any);
                    break;
                }
            }
            let verdict = decisive.unwrap_or(relevant && !any);
            cache[position] = Some(Ancestry::Checked(verdict));
            return Ok(verdict);
        }
        Err(self.foreign(concerns, "loan ancestry does not reach an original lender"))
    }

    /// Keep every possible parent alive until the selected child ends.
    /// Retaining a parent never gives its authority to another descriptor.
    fn retain_ancestors(&self, formed: &mut [Formed]) -> Checked<()> {
        let mut positions = formed
            .iter()
            .enumerate()
            .map(|(position, loan)| (loan.obligation, position))
            .collect::<Vec<_>>();
        positions.sort_unstable_by_key(|(identity, _)| *identity);
        let mut parent_indices = Vec::new();
        let mut parents = Vec::with_capacity(formed.len());
        let mut children = vec![0usize; formed.len()];
        for loan in formed.iter() {
            let start = parent_indices.len();
            for &identity in loan.immediate_parents() {
                let position = positions
                    .binary_search_by_key(&identity, |(identity, _)| *identity)
                    .map_err(|_| {
                        self.foreign(
                            Construct::Obligation(loan.obligation),
                            "loan ancestry names no actual parent occurrence",
                        )
                    })?;
                let parent = positions[position].1;
                children[parent] += 1;
                parent_indices.push(parent);
            }
            parents.push(start..parent_indices.len());
        }
        let mut pending = children
            .iter()
            .enumerate()
            .filter_map(|(position, count)| (*count == 0).then_some(position))
            .collect::<Vec<_>>();
        let mut closed = 0;
        while let Some(child) = pending.pop() {
            closed += 1;
            for &parent in &parent_indices[parents[child].clone()] {
                let (owner, descendant) = if parent < child {
                    let (before, after) = formed.split_at_mut(child);
                    (&mut before[parent], &after[0])
                } else {
                    let (before, after) = formed.split_at_mut(parent);
                    (&mut after[0], &before[child])
                };
                if let Some(lifetime) = &descendant.lifetime {
                    let retained = owner.lifetime.as_mut().ok_or_else(|| {
                        self.foreign(
                            Construct::Obligation(owner.obligation),
                            "a retained child has no retained parent occurrence",
                        )
                    })?;
                    retained.live.extend(lifetime.live.iter().copied());
                    retained.live.extend(
                        lifetime
                            .surviving
                            .iter()
                            .filter_map(|(at, names)| (!names.is_empty()).then_some(*at)),
                    );
                }
                children[parent] -= 1;
                if children[parent] == 0 {
                    pending.push(parent);
                }
            }
        }
        if closed != formed.len() {
            return Err(self.foreign(
                Construct::Machine,
                "loan ancestry does not reach an original lender",
            ));
        }
        Ok(())
    }

    /// The loans a call with no normal return carries into its transfer are
    /// exactly the obligations its edge consumes, each once, and the edge
    /// disposes of nothing else. ownership.md: "every incoming owned
    /// obligation occurs exactly once in the edge's transfer map, explicit
    /// terminal consumption, eligible automatic cleanup, or validated
    /// no-code affine discard."
    fn carried(
        &self,
        tables: &MachineTables,
        edge: semantic_vocabulary::EdgeId,
        loans: &[Formed],
    ) -> Checked<()> {
        let concerns = Construct::Edge(edge);
        let row = terminal_check_tables::row(&tables.edges, edge, self.machine, concerns)?;
        let consumed = |loan: &Formed| {
            row.dispositions.iter().any(|disposition| {
                disposition.obligation == loan.obligation && disposition.fate == Fate::Consumed
            })
        };
        if row.dispositions.len() != loans.len() || !loans.iter().all(consumed) {
            return Err(self.foreign(
                concerns,
                "a no-normal call's edge does not consume exactly the loans it carries",
            ));
        }
        Ok(())
    }

    /// An affine edge certifies final use and restoration of a borrowed block
    /// header. Retire only its local address. Owned field descriptors, copies
    /// and successor arguments continue through their own coordinates.
    fn borrow_header_ends(
        &self,
        flow: &mut BTreeMap<DescriptorPosition, DescriptorFlowStep>,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        verified: Option<&[(EdgeId, PlaceId)]>,
    ) -> Vec<BorrowedHeaderEnd> {
        let mut selected = Vec::new();
        if verified.is_some_and(|ends| ends.is_empty()) {
            return selected;
        }
        let mut address_headers: Vec<_> = self
            .lowered
            .block_structural_parameters()
            .filter(|parameter| parameter.access != StructuralAccess::Owned)
            .filter(|parameter| {
                terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage
                    .borrows_inline_storage(self.types, parameter.place, parameter.structural_type)
            })
            .map(|parameter| parameter.place)
            .collect();
        if address_headers.is_empty() {
            return selected;
        }
        address_headers.sort_unstable();
        let independently_verified;
        let verified = match verified {
            Some(ends) => ends,
            None => {
                // Direct discharge callers have no examined closure yet.
                // A missing schedule can confer no implicit retirement.
                let Ok(plan) = analyses
                    .affine(self.machine)
                    .and_then(|walks| walks.verify())
                else {
                    return selected;
                };
                if !plan.unavailable.is_empty() {
                    return selected;
                }
                independently_verified = plan.borrowed_header_ends;
                &independently_verified
            }
        };
        for step in flow.values_mut() {
            if step.may_escape {
                continue;
            }
            for edge in &mut step.successors {
                let Some(identity) = edge.edge else { continue };
                if !edge.effects.is_empty() {
                    continue;
                }
                let start = verified.partition_point(|(at, _)| *at < identity);
                let mut places = Vec::new();
                for (_, place) in verified[start..]
                    .iter()
                    .take_while(|(at, _)| *at == identity)
                    .filter(|(_, place)| address_headers.binary_search(place).is_ok())
                {
                    places.push(*place);
                }
                if !places.is_empty() {
                    edge.borrowed_header_ends = places.clone().into_boxed_slice();
                    selected.push(BorrowedHeaderEnd {
                        edge: identity,
                        target: edge.target,
                        places,
                    });
                }
            }
        }
        selected.sort_unstable_by_key(|end| end.edge);
        selected
    }

    /// Recomputes every loan from the lowered form and refuses `tables`
    /// unless its `Loan` rows are exactly those, each once. Returns them in
    /// block and operation order, each call's loans in argument order.
    fn formed(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        tables: &MachineTables,
        borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    ) -> Checked<FormedLoans> {
        let module = analyses.module();
        let sites = crate::call_contracts::MachineCalls::new(self.lowered, tables)?;
        let mut claimed = LoanOccurrences::new(tables);
        let mut formed = Vec::new();
        let returns_reference = self.lowered.result.structural().is_some_and(|result| {
            terminal_psi::structural_type_contains_reference_by(
                |id| module.structural_type(id),
                result.structural_type,
            )
        });
        let mut flow = if returns_reference
            || self.lowered.blocks.iter().any(|block| {
                block
                    .structural_parameters
                    .iter()
                    .any(|parameter| parameter.access != StructuralAccess::Owned)
            })
            || self
                .lowered
                .blocks
                .iter()
                .flat_map(|block| &block.operations)
                .any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::EstablishReference { .. }
                            | terminal_psi::OperationKind::BorrowAt { .. }
                            | terminal_psi::OperationKind::UpgradeMutability { .. }
                            | terminal_psi::OperationKind::EstablishElementView { .. }
                            | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    )
                }) {
            Some(references.flow(self.machine).map_err(|error| {
                self.unsupported(
                    error
                        .operation(module)
                        .map(Construct::Operation)
                        .unwrap_or(Construct::Machine),
                    error
                        .detail()
                        .unwrap_or("persistent loans have no complete descriptor flow"),
                )
            })?)
        } else {
            None
        };
        let header_ends = flow
            .as_mut()
            .map(|flow| self.borrow_header_ends(flow, analyses, borrow_ends))
            .unwrap_or_default();
        let flow_predecessors = flow
            .as_ref()
            .map(terminal_semantics::descriptor_lifetimes::FlowPredecessors::new);
        let tail_cutoff =
            flow.as_ref()
                .zip(flow_predecessors.as_ref())
                .map(|(flow, predecessors)| {
                    terminal_semantics::reference_ends::dead_tail_cutoff(
                        module,
                        self.lowered,
                        flow,
                        predecessors,
                    )
                });
        for block in &self.lowered.blocks {
            let mut before = ProgramPoint::BlockEntry(block.id);
            for (position, operation) in block.operations.iter().enumerate() {
                let concerns = Construct::Operation(operation.id);
                let pos_u32 = crate::position(position, self.machine)?;
                self.reference_loan(
                    references,
                    tables,
                    operation,
                    before,
                    flow.as_ref(),
                    flow_predecessors.as_ref(),
                    tail_cutoff.as_ref(),
                    &mut claimed,
                    &mut formed,
                )?;
                let arguments = operation.kind.structural_arguments();
                let site = InvocationSite::Operation(operation.id);
                let call = sites.get(site);
                let retained = if let Some(predecessors) = flow_predecessors.as_ref() {
                    terminal_semantics::reference_call_lifetimes_indexed(
                        module,
                        self.lowered,
                        operation,
                        references,
                        terminal_semantics::CallLifetimeIndex {
                            predecessors,
                            cutoff: tail_cutoff.as_ref(),
                            at: (block.id, pos_u32),
                            include_surviving: true,
                        },
                    )
                } else {
                    terminal_semantics::reference_call_lifetimes(
                        module,
                        self.lowered,
                        operation,
                        references,
                    )
                }
                .map_err(|error| graph_refusal(module, error))?;
                self.lent(
                    references,
                    module,
                    tables,
                    (concerns, before),
                    arguments,
                    call,
                    retained,
                    &mut claimed,
                    &mut formed,
                )?;
                before = ProgramPoint::AfterOperation(operation.id);
            }
            // A terminator that is a call lends as an operation does; the
            // loans of one that never returns are disposed of on its edge.
            if let Some(site) = crate::call_contracts::terminator_site(&block.terminator) {
                let (id, inputs) = sites.get(site).ok_or_else(|| {
                    self.foreign(
                        Construct::Block(block.id),
                        "terminal call lost its canonical inputs",
                    )
                })?;
                let first = formed.len();
                self.lent(
                    references,
                    module,
                    tables,
                    (Construct::Block(block.id), before),
                    inputs.structural_arguments,
                    Some((id, inputs)),
                    Vec::new(),
                    &mut claimed,
                    &mut formed,
                )?;
                self.carried(tables, block.terminator.edge(), &formed[first..])?;
            }
            let successors = block.terminator.successor_edges();
            for ((edge, target), arguments) in successors
                .into_iter()
                .zip(block.terminator.successor_block_arguments())
            {
                let concerns = Construct::Edge(edge);
                let before = ProgramPoint::Edge(edge);
                let at = self.loan_position(before, concerns)?;
                for (position, (argument, parameter)) in arguments
                    .iter()
                    .zip(&self.block(target)?.structural_parameters)
                    .enumerate()
                {
                    let Some(access) = reference_access(parameter.access) else {
                        continue;
                    };
                    let authority = terminal_semantics::structural_projection_authority(
                        self.lowered,
                        self.types,
                        argument,
                    )
                    .ok_or_else(|| {
                        self.foreign(concerns, "successor borrow has no actual parent permission")
                    })?;
                    let root = self
                        .lowered
                        .structural_place_type(argument.place)
                        .ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "successor borrow has no original storage declaration",
                            )
                        })?;
                    if authority == parameter.access
                        && terminal_semantics::projection_stays_in_inline_storage(
                            self.types.iter(),
                            root,
                            &argument.path,
                        )
                    {
                        continue;
                    }
                    let raw = self.argument(argument, concerns)?;
                    let captured = self.interned(tables, &raw, concerns)?.ok_or_else(|| {
                        self.foreign(concerns, "successor borrow has no captured place row")
                    })?;
                    let resource = self.borrowed_resource(parameter);
                    let (expected_lender, parent, from, permitted) =
                        self.source_lender(&raw, &argument.path, access, resource, concerns)?;
                    let (obligation, lender) =
                        claimed.take(before, captured, access).ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "new successor borrow has no exact Loan occurrence row",
                            )
                        })?;
                    if expected_lender.is_some_and(|expected| expected != lender) {
                        return Err(self.foreign(
                            concerns,
                            "successor lender differs from its original resource",
                        ));
                    }
                    let (flow_steps, predecessors) = flow
                        .as_ref()
                        .zip(flow_predecessors.as_ref())
                        .ok_or_else(|| {
                            self.unsupported(
                                concerns,
                                "successor loan has no complete descriptor flow",
                            )
                        })?;
                    let lifetime =
                        terminal_semantics::descriptor_lifetimes::descriptor_successor_lifetime_indexed(
                            flow_steps,
                            predecessors,
                            tail_cutoff.as_ref(),
                            at,
                            (target, 0),
                            &terminal_semantics::descriptor_lifetimes::DescriptorLocation::whole(
                                parameter.place,
                            ),
                        )
                        .ok_or_else(|| {
                            self.foreign(concerns, "successor loan has no exact selected arrival")
                        })?;
                    if lifetime.live.contains(&at) {
                        return Err(self.unsupported(
                            concerns,
                            "successor loan crosses its own formation without a fresh occurrence",
                        ));
                    }

                    formed.push(Formed {
                        upgrades_shared: false,
                        obligation,
                        invocation: None,
                        position,
                        access,
                        lineage: self.borrow_backing(
                            references,
                            &raw,
                            &argument.path,
                            resource,
                            at,
                            concerns,
                        )?,
                        parent,
                        lender,
                        selected_parents: Box::default(),
                        from,
                        permitted,
                        at,
                        formed_in: target,
                        lifetime: Some(lifetime),
                        returned_by: None,
                    });
                }
            }
        }
        if let Some(obligation) = claimed.first_unclaimed() {
            return Err(self.foreign(
                Construct::Obligation(obligation),
                "a loan row that no call or reference formation owns",
            ));
        }
        let mut disposed = vec![false; tables.obligations.len()];
        for (edge, row) in tables.edges.iter() {
            for disposition in &row.dispositions {
                let Some(loan) = formed.iter().find(|loan| {
                    loan.obligation == disposition.obligation
                        && loan.invocation.is_some()
                        && loan.lifetime.is_none()
                }) else {
                    continue;
                };
                let invocation = tables
                    .invocations
                    .get(loan.invocation.unwrap())
                    .ok_or_else(|| {
                        self.foreign(Construct::Edge(edge), "disposed loan has no invocation")
                    })?;
                let expected = match invocation.site {
                    InvocationSite::InvokeNoNormal(site)
                    | InvocationSite::ExternalCompletion(site) => site,
                    // Cleanup owns an exact edge/action invocation but returns
                    // normally. It cannot consume a duration loan as a terminal
                    // transfer; its contained references follow cleanup cohorts.
                    InvocationSite::Operation(_) | InvocationSite::Cleanup { .. } => {
                        return Err(self.foreign(
                            Construct::Edge(edge),
                            "normal call loan has an edge disposition",
                        ));
                    }
                };
                if expected != edge
                    || disposition.fate != Fate::Consumed
                    || std::mem::replace(&mut disposed[index(loan.obligation.get())], true)
                {
                    return Err(self.foreign(
                        Construct::Edge(edge),
                        "loan disposition repeats or differs from its terminal transfer",
                    ));
                }
            }
        }
        Ok(FormedLoans {
            loans: formed,
            header_ends,
            flow,
        })
    }

    /// The advertised return paths must be the paths the body actually
    /// returns. A header cannot turn a local borrow into caller-owned storage.
    fn reference_results(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        module: &terminal_psi::TerminalModule,
    ) -> Checked<()> {
        let Some(result) = self.lowered.result.structural().filter(|result| {
            terminal_psi::structural_type_contains_reference_by(
                |id| module.structural_type(id),
                result.structural_type,
            )
        }) else {
            return Ok(());
        };
        let concerns = Construct::Machine;
        let contents = references
            .result_contents(module, self.machine)
            .ok_or_else(|| {
                self.unsupported(
                    concerns,
                    "reference result has no complete actual return-source correspondence",
                )
            })?;
        let actual = terminal_semantics::reference_result_contents(
            self.types,
            &self.lowered.structural_parameters,
            result,
            &contents,
        )
        .map_err(|reason| self.unsupported(concerns, reason))?;
        if actual != result.reference_sources {
            return Err(self.foreign(
                concerns,
                "reference result origins do not match its actual returned backing",
            ));
        }
        Ok(())
    }

    /// The arrival's address loan stays in its activation-local carrier.
    /// A different loan stored through that address is reference contents in
    /// the original storage and still needs caller output correspondence.
    fn retained_in_caller_storage(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        loan: &Formed,
        name: &DescriptorLocation,
        at: (semantic_vocabulary::BlockId, u32),
        concerns: Construct,
    ) -> Checked<bool> {
        let borrowed_arrival = self.is_borrowed_arrival(name.root, concerns)?;
        if !borrowed_arrival {
            let Some(parameter) = terminal_semantics::arrival_parameter(self.lowered, name.root)
                .filter(|parameter| parameter.access != StructuralAccess::Owned)
            else {
                return Ok(false);
            };
            // A direct view lends payload storage. Its descriptor belongs
            // to this activation even when the payload belongs to a caller.
            return Ok(!name.path.is_empty()
                || !terminal_semantics::borrowed_view_payload_parameter(
                    parameter,
                    self.types.iter(),
                ));
        }
        let selected = super::Lineage {
            root: name.root,
            segments: name.path.clone(),
        };
        let backing = self.backing(references, &selected, at.0, at.1 as usize, concerns)?;
        if name.path.is_empty()
            && matches!(&loan.lineage, LoanRegion::Storage(region) if region.same_single_region(&backing))
        {
            return Ok(false);
        }
        if backing
            .single_place()
            .is_some_and(|place| *place == selected)
        {
            return Err(self.unsupported(
                concerns,
                "retained reference has no original arrival backing",
            ));
        }
        if name.path.is_empty() && backing.single_place().is_none() {
            // A list of possible addresses cannot distinguish an address
            // loan from a different loan stored through that same carrier.
            return Err(self.unsupported(
                concerns,
                "retained reference needs exact arrival-loan correspondence across its backings",
            ));
        }
        // Caller-storage retention is a MAY property: one caller-backed
        // alternative is enough to require its checked output correspondence.
        Ok(!backing.all_roots(|root| self.incoming(root).is_none()))
    }

    /// Returning a child keeps its incoming backing, but cannot leave an
    /// intermediate local parent or another child undisposed. Check each
    /// actual return against the existing occurrence/cohort judgment; names
    /// without a proved disposition remain unavailable.
    fn reference_completions(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        module: &terminal_psi::TerminalModule,
        formed: &[Formed],
        flow: Option<&BTreeMap<DescriptorPosition, DescriptorFlowStep>>,
    ) -> Checked<()> {
        use terminal_semantics::ReferenceCompletionOccurrence;
        use terminal_semantics::descriptor_lifetimes::descriptor_location;
        let result = self.lowered.result.structural().filter(|result| {
            terminal_psi::structural_type_contains_reference_by(
                |id| module.structural_type(id),
                result.structural_type,
            )
        });
        if result.is_none() && formed.iter().all(|loan| loan.lifetime.is_none()) {
            return Ok(());
        }
        for block in &self.lowered.blocks {
            let (source, cleanup_actions) = match &block.terminator {
                terminal_psi::Terminator::ReturnStructural {
                    source,
                    cleanup_actions,
                    ..
                } => (Some(*source), cleanup_actions),
                terminal_psi::Terminator::Return {
                    cleanup_actions, ..
                }
                | terminal_psi::Terminator::ReturnUnit {
                    cleanup_actions, ..
                } => (None, cleanup_actions),
                _ => continue,
            };
            let concerns = Construct::Block(block.id);
            let at = (
                block.id,
                u32::try_from(block.operations.len()).map_err(|_| {
                    self.foreign(concerns, "reference completion position overflows")
                })?,
            );
            for loan in formed {
                if let Some(names) = loan
                    .lifetime
                    .as_ref()
                    .and_then(|lifetime| lifetime.authorized.get(&at))
                {
                    for name in names {
                        if self.retained_in_caller_storage(references, loan, name, at, concerns)? {
                            return Err(self.unsupported(concerns,
                                "a reference retained in caller storage needs its checked output-loan correspondence"));
                        }
                    }
                }
            }
            let mut returned = Vec::new();
            if let Some((source, result)) = source.zip(result) {
                for mapping in &result.reference_sources {
                    let descriptor = descriptor_location(
                        self.types,
                        source,
                        result.structural_type,
                        &mapping.path,
                        None,
                    )
                    .ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "returned reference has no actual result descriptor",
                        )
                    })?;
                    // The published mapping covers the whole result. At this
                    // return only an inhabited alternative can carry a loan.
                    let inactive = descriptor.path.iter().enumerate().any(|(index, segment)| {
                        let DescriptorPathSegment::Case(case) = segment else {
                            return false;
                        };
                        let subject = DescriptorLocation {
                            root: descriptor.root,
                            path: descriptor.path[..index].to_vec(),
                        };
                        references.case_feasibility(
                            self.lowered.id, at,
                            &terminal_semantics::descriptor_results::DescriptorCasePredicate {
                                subject: subject.into(),
                                case: *case,
                            },
                        ) == terminal_semantics::descriptor_results::FlowFeasibility::ProvedImpossible
                    });
                    if inactive {
                        continue;
                    }
                    let sources = terminal_semantics::borrowed_loan_sources(
                        module,
                        self.lowered,
                        references,
                        at,
                        &descriptor,
                        formed.iter().filter_map(|loan| {
                            loan.lifetime.as_ref().map(|life| (loan.obligation, life))
                        }),
                    )
                    .and_then(terminal_semantics::BorrowedLoanSources::returned_loans)
                    .map_err(|reason| self.unsupported(concerns, reason))?;
                    returned.extend(sources);
                }
            }
            if returned.is_empty() {
                // Incoming occurrences were authenticated above. With no
                // local result loan or supported caller-storage output,
                // ordinary loan and affine cleanup own the local remainder.
                continue;
            }
            // Only a formation on a path to this return can have a descriptor
            // to dispose here. Keep ancestors that did execute even when all
            // their local names were lost before the return.
            let mut arriving = arena::IdSet::new();
            let mut pending = vec![block.id];
            while let Some(source) = pending.pop() {
                if arriving.insert(source) {
                    pending.extend_from_slice(self.graph.predecessors(source)?);
                }
            }
            let occurrences = formed
                .iter()
                .filter(|loan| arriving.contains(loan.formed_in))
                .map(|loan| {
                    let is_returned = returned.contains(&loan.obligation);
                    let disposed = if is_returned {
                        false
                    } else if let Some(lifetime) = &loan.lifetime {
                        terminal_semantics::disposed_reference_on_return(
                            self.lowered,
                            self.types,
                            lifetime,
                            loan.formed_in,
                            at,
                            cleanup_actions,
                            flow,
                        )
                    } else {
                        // Its normal call completion closes a duration-only loan.
                        loan.invocation.is_some()
                    };
                    ReferenceCompletionOccurrence {
                        identity: &loan.obligation,
                        parents: loan.immediate_parents().collect(),
                        returned: is_returned,
                        in_caller_storage: false,
                        disposed,
                    }
                })
                .collect::<Vec<_>>();
            terminal_semantics::validate_reference_result_completion(&occurrences)
                .map_err(|reason| self.unsupported(concerns, reason.description()))?;
        }
        Ok(())
    }

    /// The verdict on every `Loan` row, and each conflict found. A loan
    /// that may be formed is `Ok`; one that may not is a `Conflict`
    /// refusal, listed once in the conflicts with what it conflicts with.
    ///
    /// `analyses` are those of this machine's module.
    pub(crate) fn loans(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        tables: &MachineTables,
        borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    ) -> Checked<(Vec<(ObligationId, Checked<()>)>, Vec<ConflictingLoan>)> {
        let module = analyses.module();
        self.reference_results(references, module)?;
        let FormedLoans {
            loans: mut formed,
            header_ends,
            flow,
        } = self.formed(references, analyses, tables, borrow_ends)?;
        let addresses =
            terminal_semantics::plain_affine::borrowed_address_liveness(self.lowered, self.types)
                .map_err(|error| match error {
                terminal_semantics::plain_affine::Error::Unavailable(unavailable) => {
                    let concerns = match unavailable.site {
                        terminal_semantics::plain_affine::Site::Operation(at) => {
                            Construct::Operation(at)
                        }
                        terminal_semantics::plain_affine::Site::Edge(at) => Construct::Edge(at),
                    };
                    crate::refusal(
                        RefusalReason::Unestablished,
                        self.machine,
                        concerns,
                        unavailable.message(),
                    )
                }
                terminal_semantics::plain_affine::Error::Unconsumed { at_join, site, .. } => {
                    let concerns = match site {
                        Some(terminal_semantics::plain_affine::Site::Operation(at)) => {
                            Construct::Operation(at)
                        }
                        Some(terminal_semantics::plain_affine::Site::Edge(at)) => {
                            Construct::Edge(at)
                        }
                        None => Construct::Machine,
                    };
                    crate::refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        terminal_semantics::plain_affine::Error::unconsumed_message(at_join),
                    )
                }
                terminal_semantics::plain_affine::Error::Malformed { detail, .. } => {
                    self.foreign(Construct::Machine, detail)
                }
                terminal_semantics::plain_affine::Error::MissingActiveCase { .. } => self
                    .unsupported(
                        Construct::Machine,
                        terminal_semantics::plain_affine::Error::missing_active_case_message(),
                    ),
                terminal_semantics::plain_affine::Error::Unsupported { detail, .. } => {
                    self.unsupported(Construct::Machine, detail)
                }
            })?;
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
        self.successor_borrows(references, &formed, &active_loans)?;
        self.reference_completions(references, module, &formed, flow.as_ref())?;
        self.retain_ancestors(&mut formed)?;
        let post_loans = PostRetentionLoanIndex::build(&formed, active_loans.by_obligation());
        let mut cleanup_flow = std::collections::BTreeMap::new();
        if formed.iter().any(|loan| loan.lifetime.is_some()) {
            for block in &self.lowered.blocks {
                let position = (
                    block.id,
                    crate::position(block.operations.len(), self.machine)?,
                );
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
                                .map_err(|_| {
                                    self.unsupported(
                                        Construct::Edge(edge),
                                        "cleanup has no exact call-flow effects",
                                    )
                                })?;
                            cleanup_flow.insert((edge, ordinal), effect);
                        }
                    }
                }
            }
        }
        let cleanup_cohorts = self.cleanup_cohorts(&formed, &cleanup_flow, &header_ends)?;
        let mut prepared =
            PreparedSiteEffects::new(self, formed.iter().any(|loan| loan.lifetime.is_some()))?;
        let mut events = Vec::new();
        let mut earlier_candidates = Vec::new();
        let mut verdicts = Vec::with_capacity(formed.len());
        let mut conflicts = Vec::new();
        for (at, loan) in formed.iter().enumerate() {
            let used = self.uses_retained_loan(
                references,
                at,
                loan,
                &formed,
                &post_loans,
                &cleanup_cohorts,
                &mut prepared,
                &mut events,
            )?;
            let site = used.map_or(Construct::Obligation(loan.obligation), |(at, _)| at);
            let exclusive = loan.access.is_exclusive();
            let mut found = used.map(|(_, conflict)| (None, conflict));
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
                for &earlier_idx in &earlier_candidates {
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
                        loan.access,
                        &loan.lineage,
                        earlier.access,
                        &earlier.lineage,
                    ) {
                        if self.borrows_stored_input_through(references, loan, earlier)
                            || self.borrows_stored_input_through(references, earlier, loan)
                        {
                            continue;
                        }
                        found = Some((Some(earlier.position), conflict));
                        break;
                    }
                }
            }
            let verdict = match found {
                None => Ok(()),
                Some((with, conflict)) => {
                    conflicts.push(ConflictingLoan {
                        loan: loan.obligation,
                        invocation: loan.invocation,
                        position: loan.position,
                        with,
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

/// Whether a loan with `lifetime` is still held at `at`: while a carrier
/// still holds it (until its release, even after its last observation), and
/// wherever a later use still depends on it. A view whose origin is unknown,
/// such as one an opaque boundary returned from its input, has no carrier
/// that names the input's loan, yet the input stays borrowed until the view's
/// last use (lifetimes.md, "Returned views": the source must "remain live for
/// the result's use").
/// How one effect touches storage a retained loan may cover.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Touch {
    NativeWrite,
    /// The checked callee can upgrade the shared view supplied at this call.
    CallUpgrade,
    Read,
    Change,
    /// An atomic access changes storage that a shared loan may also observe.
    AtomicChange,
}

struct ActiveLoanIndex {
    entries: Vec<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        usize,
    )>,
    by_obligation: Vec<Option<usize>>,
}

impl ActiveLoanIndex {
    fn build(formed: &[Formed], obligation_count: usize) -> Self {
        let mut entries = Vec::new();
        let mut by_obligation = vec![None; obligation_count];
        for (idx, loan) in formed.iter().enumerate() {
            let slot = index(loan.obligation.get());
            if slot < by_obligation.len() {
                by_obligation[slot] = Some(idx);
            }
            let Some(life) = &loan.lifetime else {
                continue;
            };
            if life
                .authorized
                .values()
                .all(std::collections::BTreeSet::is_empty)
            {
                continue;
            }
            for &pos in life.authorized.keys().chain(life.surviving.keys()) {
                entries.push((pos, idx));
            }
        }
        entries.sort_unstable();
        entries.dedup();
        Self {
            entries,
            by_obligation,
        }
    }

    fn by_obligation(&self) -> &[Option<usize>] {
        &self.by_obligation
    }

    fn at(
        &self,
        pos: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> impl Iterator<Item = usize> + '_ {
        let start = self
            .entries
            .partition_point(|(entry_pos, _)| *entry_pos < pos);
        let end = self
            .entries
            .partition_point(|(entry_pos, _)| *entry_pos <= pos);
        self.entries[start..end].iter().map(|&(_, idx)| idx)
    }
}

struct PostRetentionLoanIndex<'a> {
    holding_positions: Vec<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
    holding_ranges: Vec<(usize, usize)>,
    holding_indices: Vec<usize>,
    formed_positions: Vec<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
    formed_ranges: Vec<(usize, usize)>,
    formed_indices: Vec<usize>,
    by_invocation: Vec<(InvocationId, usize)>,
    by_obligation: &'a [Option<usize>],
}

fn build_position_buckets(
    mut pairs: Vec<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        usize,
    )>,
) -> (
    Vec<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
    Vec<(usize, usize)>,
    Vec<usize>,
) {
    pairs.sort_unstable();
    pairs.dedup();
    let mut positions = Vec::new();
    let mut ranges = Vec::new();
    let mut indices = Vec::with_capacity(pairs.len());
    let mut cursor = 0;
    while cursor < pairs.len() {
        let pos = pairs[cursor].0;
        let start = indices.len();
        while cursor < pairs.len() && pairs[cursor].0 == pos {
            indices.push(pairs[cursor].1);
            cursor += 1;
        }
        positions.push(pos);
        ranges.push((start, indices.len()));
    }
    (positions, ranges, indices)
}

impl<'a> PostRetentionLoanIndex<'a> {
    fn build(formed: &[Formed], by_obligation: &'a [Option<usize>]) -> Self {
        let mut holding_pairs = Vec::new();
        let mut formed_pairs = Vec::with_capacity(formed.len());
        let mut by_invocation = Vec::new();
        for (idx, loan) in formed.iter().enumerate() {
            formed_pairs.push((loan.at, idx));
            if let Some(invocation) = loan.invocation {
                by_invocation.push((invocation, idx));
            }
            let Some(life) = &loan.lifetime else {
                continue;
            };
            for &pos in &life.live {
                holding_pairs.push((pos, idx));
            }
            for (&pos, names) in &life.surviving {
                if !names.is_empty() {
                    holding_pairs.push((pos, idx));
                }
            }
        }
        by_invocation.sort_unstable();
        let (holding_positions, holding_ranges, holding_indices) =
            build_position_buckets(holding_pairs);
        let (formed_positions, formed_ranges, formed_indices) =
            build_position_buckets(formed_pairs);
        Self {
            holding_positions,
            holding_ranges,
            holding_indices,
            formed_positions,
            formed_ranges,
            formed_indices,
            by_invocation,
            by_obligation,
        }
    }

    fn holding_at(
        &self,
        pos: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> &[usize] {
        match self.holding_positions.binary_search(&pos) {
            Ok(slot) => {
                let (start, end) = self.holding_ranges[slot];
                &self.holding_indices[start..end]
            }
            Err(_) => &[],
        }
    }

    fn formed_at(
        &self,
        pos: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> &[usize] {
        match self.formed_positions.binary_search(&pos) {
            Ok(slot) => {
                let (start, end) = self.formed_ranges[slot];
                &self.formed_indices[start..end]
            }
            Err(_) => &[],
        }
    }

    fn concurrent_earlier(&self, at: usize, loan: &Formed, out: &mut Vec<usize>) {
        out.clear();
        if let Some(invocation) = loan.invocation {
            let start = self
                .by_invocation
                .partition_point(|(inv, _)| *inv < invocation);
            for &(inv, idx) in &self.by_invocation[start..] {
                if inv != invocation || idx >= at {
                    break;
                }
                out.push(idx);
            }
        }
        for &idx in self.holding_at(loan.at) {
            if idx >= at {
                break;
            }
            out.push(idx);
        }
        if let Some(life) = &loan.lifetime {
            for &pos in &life.live {
                for &idx in self.formed_at(pos) {
                    if idx >= at {
                        break;
                    }
                    out.push(idx);
                }
            }
            for (&pos, names) in &life.surviving {
                if !names.is_empty() {
                    for &idx in self.formed_at(pos) {
                        if idx >= at {
                            break;
                        }
                        out.push(idx);
                    }
                }
            }
        }
        out.sort_unstable();
        out.dedup();
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum LoanCheckEvent {
    Release {
        release_idx: usize,
    },
    Operation,
    Terminator,
    Cleanup {
        edge_pos: usize,
        edge: EdgeId,
        ordinal: u32,
        action_idx: usize,
    },
}

struct PreparedReleaseOp {
    block_idx: usize,
    pos: u32,
    at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    concerns: Construct,
    descriptor: DescriptorLocation,
}

struct PreparedOperationEffects {
    concerns: Construct,
    touches: Vec<(super::Lineage, LoanRegion, Touch)>,
}

struct PreparedCleanupEffects {
    cleaned: LoanRegion,
    accesses: Option<Vec<(super::Lineage, LoanRegion, ReferenceAccess)>>,
}

struct PreparedSiteEffects {
    block_slot: Vec<Option<usize>>,
    block_op_offsets: Vec<usize>,
    release_ops: Vec<PreparedReleaseOp>,
    op_effects: Vec<Option<PreparedOperationEffects>>,
    term_effects: Vec<Option<PreparedOperationEffects>>,
    cleanup_effects: std::collections::BTreeMap<(EdgeId, u32), PreparedCleanupEffects>,
}

impl PreparedSiteEffects {
    fn new(storage: &super::Storage<'_>, has_retained_loans: bool) -> Checked<Self> {
        let mut max_block_slot = 0usize;
        for block in &storage.lowered.blocks {
            max_block_slot = max_block_slot.max(index(block.id.get()) + 1);
        }
        let mut block_slot = vec![None; max_block_slot];
        let mut block_op_offsets = Vec::with_capacity(storage.lowered.blocks.len());
        let mut total_ops = 0usize;
        let mut release_ops = Vec::new();
        for (block_idx, block) in storage.lowered.blocks.iter().enumerate() {
            block_slot[index(block.id.get())] = Some(block_idx);
            block_op_offsets.push(total_ops);
            total_ops += block.operations.len();
            if !has_retained_loans {
                continue;
            }
            for (position, operation) in block.operations.iter().enumerate() {
                if let terminal_psi::OperationKind::ReleaseReference { source, path } =
                    &operation.kind
                {
                    let pos = crate::position(position, storage.machine)?;
                    let concerns = Construct::Operation(operation.id);
                    let descriptor = storage
                        .released_reference(*source, path, concerns)?
                        .descriptor_location()
                        .ok_or_else(|| {
                            storage.unsupported(
                                concerns,
                                "reference release has no exact descriptor identity",
                            )
                        })?;
                    release_ops.push(PreparedReleaseOp {
                        block_idx,
                        pos,
                        at: (block.id, pos),
                        concerns,
                        descriptor,
                    });
                }
            }
        }
        Ok(Self {
            block_slot,
            block_op_offsets,
            release_ops,
            op_effects: (0..total_ops).map(|_| None).collect(),
            term_effects: (0..storage.lowered.blocks.len()).map(|_| None).collect(),
            cleanup_effects: std::collections::BTreeMap::new(),
        })
    }

    fn block_index(&self, block: semantic_vocabulary::BlockId) -> Option<usize> {
        self.block_slot.get(index(block.get())).copied().flatten()
    }

    fn operation_effects<'a>(
        &mut self,
        storage: &super::Storage<'a>,
        references: &mut super::DescriptorAnalysis<'a>,
        block_idx: usize,
        pos: u32,
    ) -> Checked<&PreparedOperationEffects> {
        let slot = self.block_op_offsets[block_idx] + pos as usize;
        if self.op_effects[slot].is_none() {
            let block = &storage.lowered.blocks[block_idx];
            let operation = &block.operations[pos as usize];
            let at = (block.id, pos);
            let concerns = Construct::Operation(operation.id);
            let atomic_change = matches!(
                operation.kind,
                terminal_psi::OperationKind::AtomicAccess { .. }
            );
            let mut touches = Vec::new();
            for effect in storage.operation_read_effects(operation)? {
                touches.push(resolve_effect(
                    storage,
                    references,
                    effect,
                    Touch::Read,
                    at,
                    concerns,
                )?);
            }
            let change_touch = if atomic_change {
                Touch::AtomicChange
            } else {
                Touch::Change
            };
            for effect in storage.operation_changes(operation)? {
                touches.push(resolve_effect(
                    storage,
                    references,
                    effect,
                    change_touch,
                    at,
                    concerns,
                )?);
            }
            self.op_effects[slot] = Some(PreparedOperationEffects { concerns, touches });
        }
        Ok(self.op_effects[slot].as_ref().expect("just initialized"))
    }

    fn terminator_effects<'a>(
        &mut self,
        storage: &super::Storage<'a>,
        references: &mut super::DescriptorAnalysis<'a>,
        block_idx: usize,
        pos: u32,
    ) -> Checked<&PreparedOperationEffects> {
        if self.term_effects[block_idx].is_none() {
            let block = &storage.lowered.blocks[block_idx];
            let at = (block.id, pos);
            let concerns = match &block.terminator {
                terminal_psi::Terminator::StructuralCase { .. } => Construct::Block(block.id),
                terminator => terminator
                    .edges()
                    .next()
                    .map_or(Construct::Block(block.id), Construct::Edge),
            };
            let (reads, changes) = storage.terminator_effects(block)?;
            let mut touches = Vec::with_capacity(reads.len() + changes.len());
            for place in reads {
                touches.push(resolve_effect(
                    storage,
                    references,
                    super::StorageEffect::Storage(place),
                    Touch::Read,
                    at,
                    concerns,
                )?);
            }
            for place in changes {
                touches.push(resolve_effect(
                    storage,
                    references,
                    super::StorageEffect::Storage(place),
                    Touch::Change,
                    at,
                    concerns,
                )?);
            }
            self.term_effects[block_idx] = Some(PreparedOperationEffects { concerns, touches });
        }
        Ok(self.term_effects[block_idx]
            .as_ref()
            .expect("just initialized"))
    }

    #[allow(clippy::too_many_arguments)]
    fn cleanup_effects<'a>(
        &mut self,
        storage: &super::Storage<'a>,
        references: &mut super::DescriptorAnalysis<'a>,
        block_idx: usize,
        edge_pos: usize,
        edge: EdgeId,
        ordinal: u32,
        action_idx: usize,
    ) -> Checked<&PreparedCleanupEffects> {
        let key = (edge, ordinal);
        Ok(match self.cleanup_effects.entry(key) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                let concerns = Construct::Edge(edge);
                let (_, actions) = storage.lowered.blocks[block_idx]
                    .terminator
                    .cleanup_rosters()
                    .nth(edge_pos)
                    .ok_or_else(|| {
                        storage.foreign(concerns, "cleanup cohort references missing roster")
                    })?;
                let action = &actions[action_idx];
                let cleaned = storage.stored_at(action.place(), action.path(), concerns)?;
                let cleaned_region = LoanRegion::Storage(
                    storage.cleanup_backing(references, &cleaned, edge, ordinal, concerns)?,
                );
                let accesses =
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        Some(
                            storage
                                .cleanup_reference_accesses(references, edge, ordinal, cleanup)?,
                        )
                    } else {
                        None
                    };
                entry.insert(PreparedCleanupEffects {
                    cleaned: cleaned_region,
                    accesses,
                })
            }
        })
    }
}

fn resolve_effect<'a>(
    storage: &super::Storage<'a>,
    references: &mut super::DescriptorAnalysis<'a>,
    effect: super::StorageEffect,
    touch: Touch,
    at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    concerns: Construct,
) -> Checked<(super::Lineage, LoanRegion, Touch)> {
    let (place, backing) = match effect {
        super::StorageEffect::NativeWrite(place, backing) => {
            return Ok((place, LoanRegion::Storage(backing), Touch::NativeWrite));
        }
        super::StorageEffect::CallWrite {
            place,
            backing,
            may_upgrade,
        } => {
            let region = match storage.provider_referent(references, &place, at, concerns)? {
                Some((_, access)) => LoanRegion::Provider(access),
                None => LoanRegion::Storage(backing),
            };
            if may_upgrade {
                // The callee may suspend the lent view for its own exclusive
                // reborrow. Independent caller loans must still be compatible.
                return Ok((place, region, Touch::CallUpgrade));
            }
            (place, region)
        }
        super::StorageEffect::Payload(place) => {
            let backing = storage.borrow_backing(
                references,
                &place,
                &[],
                BorrowedResource::ViewPayload,
                at,
                concerns,
            )?;
            (place, backing)
        }
        super::StorageEffect::Storage(place) => {
            let backing = storage.storage_loan_region(references, &place, at, concerns)?;
            (place, backing)
        }
    };
    Ok((place, backing, touch))
}

fn holds(
    lifetime: &terminal_semantics::descriptor_lifetimes::DescriptorLifetime,
    at: &terminal_semantics::descriptor_lifetimes::DescriptorPosition,
) -> bool {
    lifetime.live.contains(at)
        || lifetime
            .surviving
            .get(at)
            .is_some_and(|names| !names.is_empty())
}
