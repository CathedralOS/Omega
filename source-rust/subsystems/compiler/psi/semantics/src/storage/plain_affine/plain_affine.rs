// Ownership tracking for plain affine storage, separate from scalar contents.
//
// Values exist even without scalar fields (for example, empty sum cases), so we
// track region availability independently of scalar reaching definitions. Each
// tracked `PlaceId` gets a `Region` trie whose `base` flag gives the default
// availability for unmentioned descendants and whose sorted `children` vector
// records exceptions. `unavailable_children` and `partition_count` summarize
// each subtree so mutations and whole-value queries stay O(path depth).
//
// A walk (`walk/walk.rs`) intersects incoming block frontiers to a fixpoint
// (`State::meet`), then makes a final pass over settled frontiers to schedule
// reverse-order edge cleanup and retirements, classify stores as filling a
// vacancy vs. replacing occupied storage, enforce borrowed-storage restoration
// windows and call fences (`fences.rs`), and optionally publish or verify
// logical claim transport (`claims.rs`) in lockstep. Lowering installs the
// resulting `Plan`; the receiving checker reconstructs and verifies the exact
// same schedule from the operations without trusting the supplied actions.

// Scope boundary: this module owns storage availability, cleanup schedules,
// restoration windows, and claim transport. It does not check scalar value
// semantics or general loan aliasing; when reference backings, active sum
// cases, or call fences are needed, we query the module's descriptor analysis
// and fence tables through `MachineAffine` (`machine.rs`). Standalone `plan`
// and `verify` serve only no-code affine storage without a module.

// Submodules split the work into frontier regions (`regions/`), CFG and
// operation walking (`walk/`), logical claim tracking (`claims.rs`), call
// fences (`fences.rs`), type-permission checks (`permissions.rs`), module-aware
// caching (`machine.rs`), and fallback double-move diagnosis
// (`transferred_inputs.rs`). Unit tests live in `tests.rs`.

mod body_view;
mod transferred_inputs;
pub use transferred_inputs::{transferred_input_at, transferred_input_at_slab};

mod claims;
pub mod completion_effects;
pub(crate) use claims::SharedClaimCatalogue;
pub use claims::{ClaimLocation, ClaimsPlan, publish_callable_claims, publish_contract_claims};
mod fences;
#[path = "regions/index_relations.rs"]
mod index_relations;

pub use fences::CallFence;
pub(crate) use fences::{CallFences, ReusableCallFences};
pub use index_relations::{IndexRelation, IndexRelations, IndexSelector};

use arena::IdSet;
use body_view::{BodyView, ModuleBodies};
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment as Segment, EdgeId, OperationId, PlaceId,
    StructuralTypeId,
};
use terminal_psi::machines::body_slab::{MachineBodySpan, WaveBodySlab};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralPathSegment, StructuralStoreDisposition,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalAffineCleanupAction, TerminalMachine,
};

/// Plans cleanup and store dispositions for no-code affine storage. Use the
/// module-aware entry point for owned cleanup calls; claims and borrows stay separate.
pub fn plan(machine: &TerminalMachine, types: &[StructuralTypeDeclaration]) -> Result<Plan, Error> {
    analyze(machine, types, false, None, None, None)
}

/// Slab-backed twin of [`plan`] reading directly from `(slab, span)`.
pub fn plan_slab(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> Result<Plan, Error> {
    analyze_body(
        machine,
        BodyView::Slab { slab, span },
        types,
        false,
        None,
        None,
        None,
    )
}

/// `MachineAffine::plan` for one walk.
pub fn plan_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.plan()
}

/// Slab-backed twin of [`plan_in`] reading directly from `(slab, spans)`.
pub fn plan_in_slab(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<Plan, Error> {
    MachineAffine::new_slab(module, identity, slab, spans)?.plan()
}

/// `MachineAffine::plan_reference_ends` for one walk.
pub fn plan_reference_ends(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
    candidates: &crate::reference_ends::Candidates,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.plan_reference_ends(candidates)
}

/// Slab-backed twin of [`plan_reference_ends`] reading directly from `(slab, spans)`.
pub fn plan_reference_ends_slab(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
    candidates: &crate::reference_ends::Candidates,
) -> Result<Plan, Error> {
    MachineAffine::new_slab(module, identity, slab, spans)?.plan_reference_ends(candidates)
}

/// Reconstructs and verifies the canonical cleanup schedule without trusting the
/// supplied actions, checking root/path/type identity, maximality, and order.
pub fn verify(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
) -> Result<Plan, Error> {
    let body = BodyView::Blocks(&machine.blocks);
    verify_schedule(
        machine,
        body,
        analyze_body(machine, body, types, true, None, None, None)?,
    )
}

/// Slab-backed twin of [`verify`] reading directly from `(slab, span)`.
pub fn verify_slab(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> Result<Plan, Error> {
    let body = BodyView::Slab { slab, span };
    verify_schedule(
        machine,
        body,
        analyze_body(machine, body, types, true, None, None, None)?,
    )
}

/// `MachineAffine::verify` for one walk.
pub fn verify_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.verify()
}

/// Slab-backed twin of [`verify_in`] reading directly from `(slab, spans)`.
pub fn verify_in_slab(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<Plan, Error> {
    MachineAffine::new_slab(module, identity, slab, spans)?.verify()
}

/// `MachineAffine::plan_claims` for one walk.
pub fn plan_claims_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<ClaimsPlan, Error> {
    MachineAffine::new(module, identity)?.plan_claims()
}

/// Slab-backed twin of [`plan_claims_in`] reading directly from `(slab, spans)`.
pub fn plan_claims_in_slab(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<ClaimsPlan, Error> {
    MachineAffine::new_slab(module, identity, slab, spans)?.plan_claims()
}

/// `MachineAffine::verify_claims` for one walk.
pub fn verify_claims_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<ClaimsPlan, Error> {
    MachineAffine::new(module, identity)?.verify_claims()
}

/// Slab-backed twin of [`verify_claims_in`] reading directly from `(slab, spans)`.
pub fn verify_claims_in_slab(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<ClaimsPlan, Error> {
    MachineAffine::new_slab(module, identity, slab, spans)?.verify_claims()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Site {
    Operation(OperationId),
    Edge(EdgeId),
}

#[derive(Debug, Clone)]
pub struct Unavailable {
    pub site: Site,
    pub place: PlaceId,
    pub reason: UnavailableReason,
}

/// Why storage at `Unavailable::place` cannot be used at its site.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnavailableReason {
    /// Storage was already moved or consumed.
    Use,
    /// Borrowed storage is returned, released, or cleaned up while an owned move
    /// still leaves part of it vacant.
    Unrestored,
    /// Read or scope exit observes a constructor with uninitialized omitted fields.
    Uninitialized,
    /// Site calls code whose contract could observe or expose the vacant borrowed
    /// storage (`fences`). `place` is the root holding the vacancy.
    FencedCall(CallFence),
    /// Indexed store targets a collection with a vacancy and the index is neither
    /// proved equal (restoring it) nor proved distinct (replacing another slot).
    AmbiguousIndexStore,
}

impl Unavailable {
    /// Returns the standard error message for this unavailable-storage reason.
    pub const fn message(&self) -> &'static str {
        match self.reason {
            UnavailableReason::Use => {
                "owned storage is used after its value was transferred or consumed"
            }
            UnavailableReason::Unrestored => {
                "an owned value was moved out of borrowed storage, and the place does not \
                 hold a value again where the machine returns the borrow: a replacement \
                 must be stored into the vacant place on every path that leaves the machine"
            }
            UnavailableReason::Uninitialized => {
                "an omitted field is still uninitialized at this use or scope exit"
            }
            UnavailableReason::FencedCall(fence) => fence.message(),
            UnavailableReason::AmbiguousIndexStore => {
                "an indexed store targets a collection with an open vacancy, and the index \
                 is neither proved equal to the vacant slot nor proved distinct from it"
            }
        }
    }
}

#[derive(Debug, Clone)]
pub enum Error {
    /// Ownership check found unavailable storage at a specific site.
    Unavailable(Unavailable),
    /// Store would overwrite an occupied linear value.
    LinearReplacement(OperationId),
    /// Linear value is still live at scope exit or on only some paths at a join (`ownership.md`).
    Unconsumed {
        /// Storage root that still holds the linear value.
        place: PlaceId,
        at_join: bool,
        site: Option<Site>,
    },
    /// Disposing a sum or mixed component on an edge requires an established active case.
    MissingActiveCase {
        place: PlaceId,
        path: Vec<StructuralPathSegment>,
        structural_type: StructuralTypeId,
        site: Option<Site>,
    },
    Unsupported {
        detail: &'static str,
        site: Option<Site>,
    },
    /// The program breaks a storage rule the walk decides, such as opening a
    /// content-bearing input with no law accounting for its projection.
    Violation {
        detail: &'static str,
        site: Option<Site>,
    },
    Malformed {
        detail: &'static str,
        site: Option<Site>,
    },
}

impl Error {
    fn unsupported(detail: &'static str) -> Self {
        Self::Unsupported { detail, site: None }
    }

    fn malformed(detail: &'static str) -> Self {
        Self::Malformed { detail, site: None }
    }

    /// Attaches the failing operation or edge so diagnostics map to the exact source site.
    fn at(self, at: Site) -> Self {
        match self {
            error @ (Self::Unavailable(_) | Self::LinearReplacement(_)) => error,
            Self::Unconsumed {
                place,
                at_join,
                site,
            } => Self::Unconsumed {
                place,
                at_join,
                site: site.or(Some(at)),
            },
            Self::MissingActiveCase {
                place,
                path,
                structural_type,
                site,
            } => Self::MissingActiveCase {
                place,
                path,
                structural_type,
                site: site.or(Some(at)),
            },
            Self::Unsupported { detail, site } => Self::Unsupported {
                detail,
                site: site.or(Some(at)),
            },
            Self::Violation { detail, site } => Self::Violation {
                detail,
                site: site.or(Some(at)),
            },
            Self::Malformed { detail, site } => Self::Malformed {
                detail,
                site: site.or(Some(at)),
            },
        }
    }

    pub const fn site(&self) -> Option<Site> {
        match self {
            Self::Unavailable(unavailable) => Some(unavailable.site),
            Self::LinearReplacement(operation) => Some(Site::Operation(*operation)),
            Self::Unconsumed { site, .. }
            | Self::MissingActiveCase { site, .. }
            | Self::Unsupported { site, .. }
            | Self::Violation { site, .. }
            | Self::Malformed { site, .. } => *site,
        }
    }

    pub const fn linear_replacement_message() -> &'static str {
        "whole-value replacement cannot implicitly discard a linear value"
    }

    pub const fn missing_active_case_message() -> &'static str {
        "component disposition needs an established active case"
    }

    /// Returns the standard error message for an unconsumed linear value.
    pub const fn unconsumed_message(at_join: bool) -> &'static str {
        if at_join {
            "a linear value is still held on one path that reaches this join but not on \
             another: every path that meets here must have passed on or ended the same \
             linear values"
        } else {
            "a linear value is still held when this path leaves its storage, and nothing \
             consumes it: every path must pass it on, return it or end it by its declared \
             disposition, and neither `_ =` nor leaving scope can discard it"
        }
    }
}

#[derive(Debug, Default)]
pub struct Plan {
    pub affine_roots: IdSet<PlaceId>,
    /// Roots whose cleanup comes from the ownership walk (including released descriptors).
    pub scheduled_roots: IdSet<PlaceId>,
    /// Owned copyable roots with trivial cleanup that can retire their binding.
    pub copyable_owned_roots: IdSet<PlaceId>,
    pub cleanup: Vec<(EdgeId, Vec<TerminalAffineCleanupAction>)>,
    /// Per-store disposition (filling a vacancy vs. replacing occupied storage), sorted by op ID.
    pub stores: Vec<(OperationId, StructuralStoreDisposition)>,
    pub unavailable: Vec<Unavailable>,
    pub reference_ends: Vec<ReferenceEnd>,
    /// Fully restored borrowed block headers ending on each edge (loan checker still checks them).
    pub borrowed_header_ends: Vec<(EdgeId, PlaceId)>,
    pub claims: Option<ClaimsPlan>,
    /// Sorted IDs of other machines whose blocks the descriptor graph read (empty if unused).
    pub graphed_machines: Vec<semantic_vocabulary::MachineId>,
}

#[derive(Debug)]
pub struct ReferenceEnd {
    pub at: crate::descriptor_lifetimes::DescriptorPosition,
    pub source: StructuralArgument,
    pub structural_type: StructuralTypeId,
}

/// `base` gives the default state for children not in the trie. Partially moved
/// ancestors stay unavailable whole while intact siblings remain readable. Child
/// counts keep mutations O(path depth).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Value,
    Initializing,
    Components,
    /// Whole-referent extraction opened a restoration window on an owned home.
    /// Distinct from an untouched `EstablishStructuralLocal` vacancy so retiring,
    /// returning, or joining before restoration fails closed.
    WindowVacant,
}

pub(crate) const DOMAIN_RESTORATION_CONTENT_PROJECTION: u8 = 1 << 0;
pub(crate) const DOMAIN_RESTORATION_ACCESS_POLICY: u8 = 1 << 1;
pub(crate) const DOMAIN_RESTORATION_INCOMPLETE_CLOSURE: u8 = 1 << 2;

/// Compact 1-byte summary of the qualification, content-projection, and
/// access-policy obligations an owned home owes on whole-referent extraction
/// and restoration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(super) struct WholeRestorationContract(u8);

impl WholeRestorationContract {
    pub(super) const PLAIN: Self = Self(0);
    pub(super) const HAS_WHOLE_QUALIFICATIONS: u8 = 1 << 0;
    pub(super) const HAS_PROJECTED_QUALIFICATIONS: u8 = 1 << 1;
    pub(super) const HAS_ADDITIONAL_QUALIFICATIONS: u8 = 1 << 2;
    pub(super) const HAS_ESTABLISHED_QUALIFICATIONS: u8 = 1 << 3;
    pub(super) const HAS_CONTENT_PROJECTION: u8 = 1 << 4;
    pub(super) const HAS_ACCESS_POLICY_RULES: u8 = 1 << 5;
    pub(super) const HAS_INCOMPLETE_DOMAIN_CLOSURE: u8 = 1 << 6;
    pub(super) const IS_BYTE_LITERAL: u8 = 1 << 7;

    #[inline]
    pub(super) fn mark(&mut self, bits: u8) {
        self.0 |= bits;
    }

    #[inline]
    pub(super) fn record_domain_flags(&mut self, domain_flags: u8) {
        if (domain_flags & DOMAIN_RESTORATION_CONTENT_PROJECTION) != 0 {
            self.0 |= Self::HAS_CONTENT_PROJECTION;
        }
        if (domain_flags & DOMAIN_RESTORATION_ACCESS_POLICY) != 0 {
            self.0 |= Self::HAS_ACCESS_POLICY_RULES;
        }
        if (domain_flags & DOMAIN_RESTORATION_INCOMPLETE_CLOSURE) != 0 {
            self.0 |= Self::HAS_INCOMPLETE_DOMAIN_CLOSURE;
        }
    }

    #[inline]
    pub(super) const fn needs_qualification_replay(self) -> bool {
        self.0 != 0
    }

    #[inline]
    pub(super) const fn has_content_projection(self) -> bool {
        (self.0 & Self::HAS_CONTENT_PROJECTION) != 0
    }

    #[inline]
    pub(super) const fn has_incomplete_domain_closure(self) -> bool {
        (self.0 & Self::HAS_INCOMPLETE_DOMAIN_CLOSURE) != 0
    }

    #[inline]
    pub(super) const fn is_byte_literal(self) -> bool {
        (self.0 & Self::IS_BYTE_LITERAL) != 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AffineSegment {
    Static(Segment),
    RuntimeIndex(semantic_vocabulary::ValueId),
    /// Read-only query over a half-open interval of fixed-array elements.
    Window {
        start: u64,
        end: u64,
    },
}

impl AffineSegment {
    fn index_selector(self) -> Option<IndexSelector> {
        match self {
            Self::Static(Segment::FixedIndex(index)) => Some(IndexSelector::Fixed(index)),
            Self::RuntimeIndex(value) => Some(IndexSelector::Runtime(value)),
            Self::Static(_) | Self::Window { .. } => None,
        }
    }

    fn may_select_window(self, start: u64, end: u64) -> bool {
        match self.index_selector() {
            Some(IndexSelector::Fixed(index)) => (start..end).contains(&index),
            Some(IndexSelector::Runtime(_)) => start < end,
            None => false,
        }
    }

    fn as_static(self) -> Option<Segment> {
        match self {
            Self::Static(segment) => Some(segment),
            Self::RuntimeIndex(_) | Self::Window { .. } => None,
        }
    }
}

/// Appends `field` (if present) to `path` on `root`, validating that the type declares it.
fn field_path<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<semantic_vocabulary::StructuralFieldId>,
) -> Result<Vec<StructuralPathSegment>, Error> {
    let mut selected = path.to_vec();
    if let Some(field) = field {
        let member = crate::projected_field_declaration(types, root, path, field)
            .ok_or_else(|| Error::malformed("field is not declared on its exact carrier"))?;
        selected.push(StructuralPathSegment::Field(member.identity));
    }
    Ok(selected)
}

fn static_path(path: &[Segment]) -> Vec<AffineSegment> {
    path.iter().copied().map(AffineSegment::Static).collect()
}

fn to_static_path_into(path: &[AffineSegment], output: &mut Vec<Segment>) -> bool {
    output.clear();
    output.reserve(path.len());
    for segment in path {
        let Some(static_segment) = segment.as_static() else {
            return false;
        };
        output.push(static_segment);
    }
    true
}

fn static_index_relation(left: IndexSelector, right: IndexSelector) -> IndexRelation {
    if left == right {
        IndexRelation::Equal
    } else if matches!(
        (left, right),
        (IndexSelector::Fixed(_), IndexSelector::Fixed(_))
    ) {
        IndexRelation::NotEqual
    } else {
        IndexRelation::Unknown
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StoreTarget {
    Occupied,
    Vacant,
    AmbiguousIndex,
    Partial,
}

/// Tracks whether restrictions apply to the whole wrapper or specific nested fields.
#[derive(Clone, Debug, Default)]
enum Decomposition {
    #[default]
    Plain,
    /// Sorted unique canonical paths of qualified fields.
    QualifiedFields(std::sync::Arc<Vec<Vec<Segment>>>),
    QualifiedRoot,
}

// Qualifications below a reference stay on its backing; decomposition splits only owned fields.

#[derive(Debug, Clone)]
struct Root {
    lexical_cleanup: bool,
    structural_type: StructuralTypeId,
    owned: bool,
    /// Tracked in availability walks (even for copyable reference-bearing types).
    affine: bool,
    multiplicity: terminal_psi::StructuralMultiplicity,
    /// Qualification, content-projection, and access-policy contract replayed
    /// when a whole-referent window extracts or restores this owned root.
    whole_restoration: WholeRestorationContract,
    /// Tracks whether decomposition can end a wrapper or must keep qualifications/claims.
    decomposition: Decomposition,
    parameter: bool,
    /// True for machine or block headers lent with `@mutable`.
    exclusive: bool,
    /// Last site where this root recorded an unavailable-read diagnostic in the current pass.
    last_unavailable: Option<Site>,
}

/// How a reference stops naming its backing: handed on to a call or
/// transfer, which needs the referent complete, or ended in this activation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ReferenceExit {
    Handed,
    Ended,
}

#[derive(Clone, Copy)]
enum FrontierPass<'a> {
    FindJoins,
    CheckJoins(&'a EnteringTable),
    CheckStraightLine,
}

struct Residence {
    /// Block whose parameter establishes this home after predecessor cleanup.
    bound_by: Option<semantic_vocabulary::BlockId>,
    path: Vec<Segment>,
    /// Sorted unique descriptor positions where this residence is live.
    live: Vec<crate::descriptor_lifetimes::DescriptorPosition>,
}

impl Residence {
    /// Entry positions describe the state after the block parameters are bound.
    /// Only a residence carried across the edge pins its predecessor home.
    fn carried_into(&self, target: semantic_vocabulary::BlockId) -> bool {
        self.bound_by != Some(target) && self.live.binary_search(&(target, 0)).is_ok()
    }
}

struct Components<'a> {
    common: &'a [terminal_psi::StructuralFieldDeclaration],
    case: Option<&'a terminal_psi::StructuralCaseDeclaration>,
}

type BackingPath = (PlaceId, Vec<StructuralPathSegment>);

enum WindowBacking {
    Exact(BackingPath),
    /// All active origins point to a placed extent outside this frame.
    Resident(Option<resident::Location>),
    Alternatives(Vec<BackingPath>),
}

struct Analysis<'a> {
    placed_transfers: bool,
    resolving_formations: Vec<OperationId>,
    module: Option<&'a terminal_psi::TerminalModule>,
    /// Call fences for `module`; `None` iff `module` is `None`.
    fences: Option<&'a fences::CallFences<'a>>,
    types: &'a [StructuralTypeDeclaration],
    type_index: &'a crate::descriptor_lifetimes::StructuralTypeIndex<'a>,
    dispositions: permissions::DispositionTable<'a>,
    regions: RegionPool,
    roots: Vec<Option<Root>>,
    borrowed_roots: Vec<usize>,
    lent_window_roots: Vec<usize>,
    borrowed_headers: Vec<PlaceId>,
    borrowed_roots_bits: Vec<u64>,
    lent_window_roots_bits: Vec<u64>,
    borrowed_headers_bits: Vec<u64>,
    plan: Plan,
    verify_stores: bool,
    references: Option<crate::descriptor_results::DescriptorAnalysis<'a>>,
    body: Option<&'a TerminalMachine>,
    body_view: BodyView<'a>,
    module_bodies: ModuleBodies<'a>,
    /// Keeps captured homes allocated for live descriptors; `WorkState::regions` tracks availability.
    /// Flat table of `(raw_place, Residence)` sorted by `raw_place`.
    residences: Vec<(usize, Residence)>,
    position: Option<crate::descriptor_lifetimes::DescriptorPosition>,
    successor: Option<(usize, EdgeId)>,
    reference_candidates: Option<&'a crate::reference_ends::Candidates>,
    claim_flow: Option<claims::Flow<'a, 'a>>,
    index_relations: Option<IndexRelations>,
    assembly_disposed_parameters: IdSet<PlaceId>,
    must_effect_out: Vec<bool>,
    scratch_selectors: Vec<semantic_vocabulary::ValueId>,
    edge_explicit_retirements: ::arena::EpochMarks,
    assembly_disposed_scratch: Vec<PlaceId>,
}

#[path = "walk/access.rs"]
mod analysis_access;
#[path = "walk/flow.rs"]
mod analysis_flow;
#[path = "walk/operations.rs"]
mod analysis_operations;
#[path = "walk/erased.rs"]
mod erased;
#[path = "walk/liveness.rs"]
mod liveness;
mod machine;
mod permissions;
#[path = "regions/placed.rs"]
mod placed;
mod region_arena;
#[path = "regions/regions.rs"]
mod regions;
#[path = "regions/resident.rs"]
mod resident;
#[path = "walk/restoration.rs"]
mod restoration;
#[path = "walk/walk.rs"]
mod walk;

#[cfg(test)]
use liveness::live_entries;
pub(crate) use liveness::runtime_array_region;
pub use liveness::{
    BorrowedAddressLiveness, borrowed_address_liveness, borrowed_address_liveness_slab,
};
use liveness::{LiveBits, index, populate_live_entries, populate_reference_backing_uses};
pub use machine::MachineAffine;
pub(crate) use machine::TypePermissions;
use machine::verify_schedule;
pub use permissions::declared_multiplicity;
#[cfg(test)]
use permissions::prepare_disposition;
pub(crate) use permissions::{
    SharedDispositions, required_parameter_multiplicity, required_result_multiplicity,
    validate_carried_permissions,
};
use permissions::{analyze, analyze_body, prepare_disposition_sparse, validate_type_permissions};
use region_arena::{
    ArrivalHeader, ArrivalPool, EnteringTable, PLAIN_AFFINE_POOL, PlainAffineArena, RegionHandle,
    RegionPool, WorkState,
};
use regions::{
    affine_path_tip, canonical_affine_inline_region, classify_store, owned_qualification_region,
    vacant_region_with,
};
use walk::Walked;
#[cfg(test)]
use walk::{validate_successor, walk};

pub(crate) fn purge_thread_local_scratch() {
    region_arena::purge_thread_local_scratch();
}

#[cfg(test)]
mod tests;
