//! Ownership of plain affine storage, independently of its scalar contents.
//!
//! A value exists even when it has no scalar leaf (an empty case, for example).
//! Moves therefore change an exact region's availability, while scalar reaching
//! definitions remain a separate analysis. The producer uses the resulting
//! edge schedule; a checker reconstructs it from the same unsealed operations.

mod transferred_inputs;
pub use transferred_inputs::transferred_input_at;

mod claims;
pub use claims::{ClaimLocation, ClaimsPlan, publish_callable_claims, publish_contract_claims};
mod fences;
#[path = "regions/index_relations.rs"]
mod index_relations;

pub use fences::CallFence;
pub(crate) use fences::{CallFences, ReusableCallFences};
pub use index_relations::{IndexRelation, IndexRelations, IndexSelector};

use arena::IdSet;
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment as Segment, EdgeId, OperationId, PlaceId,
    StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralPathSegment, StructuralStoreDisposition,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalAffineCleanupAction, TerminalMachine,
};

/// Plans only no-code affine storage, including each receiving region's store
/// disposition. The producer installs these dispositions before verification.
/// Selected owned consumers require the module-aware entry point. Conserved
/// claims and borrowed extraction retain their independent contracts.
pub fn plan(machine: &TerminalMachine, types: &[StructuralTypeDeclaration]) -> Result<Plan, Error> {
    analyze(machine, types, false, None, None, None)
}

/// `MachineAffine::plan` for one walk.
pub fn plan_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.plan()
}

/// `MachineAffine::plan_reference_ends` for one walk.
pub fn plan_reference_ends(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
    candidates: &crate::reference_ends::Candidates,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.plan_reference_ends(candidates)
}

/// Reconstructs the canonical schedule without trusting the supplied actions.
/// The producer's actual output bounds residual enumeration before allocation.
/// Exact equality then checks root/path/type identity, maximality and order.
pub fn verify(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
) -> Result<Plan, Error> {
    verify_schedule(machine, analyze(machine, types, true, None, None, None)?)
}

/// `MachineAffine::verify` for one walk.
pub fn verify_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<Plan, Error> {
    MachineAffine::new(module, identity)?.verify()
}

/// `MachineAffine::plan_claims` for one walk.
pub fn plan_claims_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<ClaimsPlan, Error> {
    MachineAffine::new(module, identity)?.plan_claims()
}

/// `MachineAffine::verify_claims` for one walk.
pub fn verify_claims_in(
    module: &terminal_psi::TerminalModule,
    identity: semantic_vocabulary::MachineId,
) -> Result<ClaimsPlan, Error> {
    MachineAffine::new(module, identity)?.verify_claims()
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

/// Why the storage at `Unavailable::place` cannot be used at its site.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnavailableReason {
    /// The site observes storage whose value was transferred or consumed.
    Use,
    /// The site returns custody of a borrowed region while an owned move
    /// still leaves part of it vacant. This includes descriptor release and
    /// cleanup as well as normal handback of incoming storage.
    Unrestored,
    /// A read or scope exit observes a constructor with omitted fields still vacant.
    Uninitialized,
    /// The site calls code whose contract does not rule out observing or
    /// exposing the incomplete owner while an owned move leaves borrowed
    /// storage vacant (`fences`). `place` is the storage holding the vacancy.
    FencedCall(CallFence),
    /// The site stores into an indexed element while another element of the
    /// same collection is vacant, and the two indices are neither proved equal
    /// (to restore the vacancy) nor proved distinct (to replace another slot).
    AmbiguousIndexStore,
}

impl Unavailable {
    /// The ownership walk knows why the storage is unavailable at its site;
    /// every consumer reports that reason.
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
    /// A supported ownership check found unavailable storage at an exact site.
    Unavailable(Unavailable),
    /// A store would discard an occupied linear value.
    LinearReplacement(OperationId),
    /// A linear value is still live where a normal edge ends its storage, or
    /// is live on only some of the paths that meet at a join. ownership.md:
    /// "Every normal path accounts for each live linear obligation by
    /// transfer or an authorized terminal disposition", and "At an actual
    /// reconvergence, predecessor paths must agree on the live ownership
    /// frontier". This is the program's error, never a limit of the check.
    Unconsumed {
        /// The storage root that still holds the linear value.
        place: PlaceId,
        at_join: bool,
        site: Option<Site>,
    },
    /// Disposing a sum or mixed component on an edge requires an active case,
    /// which lowering can establish by branching on that sum first.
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

    /// Preserve the actual operation/edge that failed, so the stage boundary
    /// can use its existing source correspondence rather than blaming a whole
    /// machine or guessing a neighboring source construct.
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
            | Self::Malformed { site, .. } => *site,
        }
    }

    pub const fn linear_replacement_message() -> &'static str {
        "whole-value replacement cannot implicitly discard a linear value"
    }

    pub const fn missing_active_case_message() -> &'static str {
        "component disposition needs an established active case"
    }

    /// What every consumer reports for an unconsumed linear value.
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
    /// Homes whose cleanup is reconstructed from the ownership walk. This
    /// includes copyable descriptors whose explicit release vacates the root.
    pub scheduled_roots: IdSet<PlaceId>,
    /// Owned copyable storage with trivial cleanup may retire its binding.
    /// It owns no affine contents to discard.
    pub copyable_owned_roots: IdSet<PlaceId>,
    pub cleanup: Vec<(EdgeId, Vec<TerminalAffineCleanupAction>)>,
    /// Exact receiving regions determine whether a store fills a vacancy or
    /// replaces intact discardable contents. Sorted by operation identity.
    pub stores: Vec<(OperationId, StructuralStoreDisposition)>,
    pub unavailable: Vec<Unavailable>,
    pub reference_ends: Vec<ReferenceEnd>,
    /// Fully restored borrowed names that the settled ownership walk ends
    /// on this edge. The loan checker still accounts for their resources.
    pub borrowed_header_ends: Vec<(EdgeId, PlaceId)>,
    pub claims: Option<ClaimsPlan>,
    /// The other machines whose blocks the walk read: the members of the
    /// descriptor graph built from this machine
    /// (`terminal_borrowed_storage_graph_from`), sorted. Empty when the walk
    /// needed no graph. Of any other machine the walk reads only its
    /// parameters, result and contract (a call's callee, an owned cleanup's
    /// target), never its blocks.
    pub graphed_machines: Vec<semantic_vocabulary::MachineId>,
}

#[derive(Debug)]
pub struct ReferenceEnd {
    pub at: crate::descriptor_lifetimes::DescriptorPosition,
    pub source: StructuralArgument,
    pub structural_type: StructuralTypeId,
}

/// `base` describes children not overridden in the trie. A partially moved
/// ancestor stays unavailable whole while disjoint established siblings remain
/// readable. Stored child counts make each mutation proportional to path depth,
/// rather than scanning every earlier move on every later observation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Value,
    Initializing,
    Components,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AffineSegment {
    Static(Segment),
    RuntimeIndex(semantic_vocabulary::ValueId),
}

impl AffineSegment {
    fn index_selector(self) -> Option<IndexSelector> {
        match self {
            Self::Static(Segment::FixedIndex(index)) => Some(IndexSelector::Fixed(index)),
            Self::RuntimeIndex(value) => Some(IndexSelector::Runtime(value)),
            Self::Static(_) => None,
        }
    }

    fn as_static(self) -> Option<Segment> {
        match self {
            Self::Static(segment) => Some(segment),
            Self::RuntimeIndex(_) => None,
        }
    }
}

/// A case selects its payload roster. Only the complete member path names
/// the storage observed, transferred or replenished by a field operation.
fn field_path(
    types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<semantic_vocabulary::StructuralFieldId>,
) -> Result<Vec<StructuralPathSegment>, Error> {
    let mut selected = path.to_vec();
    if let Some(field) = field {
        let member = crate::projected_field_declaration(types.iter(), root, path, field)
            .ok_or_else(|| Error::malformed("field is not declared on its exact carrier"))?;
        selected.push(StructuralPathSegment::Field(member.identity));
    }
    Ok(selected)
}

fn static_path(path: &[Segment]) -> Vec<AffineSegment> {
    path.iter().copied().map(AffineSegment::Static).collect()
}

fn to_static_path(path: &[AffineSegment]) -> Option<Vec<Segment>> {
    path.iter().map(|segment| segment.as_static()).collect()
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

#[derive(Debug, Clone, PartialEq, Eq)]
struct Region {
    mode: Mode,
    partition_count: usize,
    base: bool,
    whole: bool,
    unavailable_children: usize,
    children: Vec<(AffineSegment, Region)>,
}

/// Whole-value restrictions stay with their wrapper. Nested restrictions stay
/// with the exact fields they qualify when a containing record is opened.
#[derive(Clone, Debug, Default)]
enum Decomposition {
    #[default]
    Plain,
    QualifiedFields(std::sync::Arc<std::collections::BTreeSet<Vec<Segment>>>),
    QualifiedRoot,
}

/// A qualification below a reference belongs to its backing. A consuming
/// pattern partitions only the wrapper's owned components. The ordinary
/// loan and handback checks still apply to its reference fields.

#[derive(Debug, Clone)]
struct Root {
    structural_type: StructuralTypeId,
    owned: bool,
    /// A reference-bearing home participates in the availability walk even
    /// when it holds an unrestricted value. Its contract still determines
    /// which disposal the home owes.
    affine: bool,
    multiplicity: terminal_psi::StructuralMultiplicity,
    /// The root's own contract is nonlinear, unqualified and claim-free.
    /// This is a static storage restriction, never authority to use a loan.
    whole_restoration: bool,
    /// Decomposition may end a linear wrapper, but cannot settle qualifications
    /// or independent content custody attached to its storage.
    decomposition: Decomposition,
    parameter: bool,
    /// A machine or block header lent with `@mutable`. A block's incoming edges
    /// authenticate the requested access; renaming storage grants none.
    exclusive: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct State {
    regions: Vec<Option<Region>>,
    // Establishment order of the currently allocated owned homes. Normal-edge
    // disposal walks this frontier, not every root ever produced by the body.
    active: Vec<PlaceId>,
    claims: claims::ClaimsState,
    residents: resident::Contents,
}

#[derive(Clone, Copy)]
enum FrontierPass<'a> {
    FindJoins,
    CheckJoins(&'a [Option<State>]),
    CheckStraightLine,
}

struct Arrival {
    edge: EdgeId,
    /// `None` for an edge that leaves the machine.
    target: Option<semantic_vocabulary::BlockId>,
    outgoing: State,
    actions: Vec<TerminalAffineCleanupAction>,
    borrowed_header_ends: Vec<PlaceId>,
}

struct Residence {
    path: Vec<Segment>,
    live: std::collections::BTreeSet<crate::descriptor_lifetimes::DescriptorPosition>,
}

struct Components<'a> {
    common: &'a [terminal_psi::StructuralFieldDeclaration],
    case: Option<&'a terminal_psi::StructuralCaseDeclaration>,
}

type BackingPath = (PlaceId, Vec<StructuralPathSegment>);

enum WindowBacking {
    Exact(BackingPath),
    /// Every active origin addresses a placed extent outside this frame.
    Resident(Option<resident::Location>),
    Alternatives(Vec<BackingPath>),
}

struct Analysis<'a> {
    placed_transfers: bool,
    resolving_formations: Vec<OperationId>,
    module: Option<&'a terminal_psi::TerminalModule>,
    /// The call fences of `module`; `None` exactly when `module` is.
    fences: Option<&'a fences::CallFences<'a>>,
    types: &'a [StructuralTypeDeclaration],
    dispositions: Vec<Option<bool>>,
    roots: Vec<Option<Root>>,
    borrowed_headers: Vec<PlaceId>,
    unavailable: Vec<Unavailable>,
    unavailable_roots: Vec<Option<Site>>,
    stores: Vec<(OperationId, StructuralStoreDisposition)>,
    verify_stores: bool,
    references: Option<crate::descriptor_results::DescriptorAnalysis<'a>>,
    body: Option<&'a TerminalMachine>,
    /// Residence demand comes from actual descriptor dispositions. It only
    /// keeps captured homes allocated; `State::regions` remains the single
    /// owner of exact initialization and restoration availability.
    residences: Vec<Vec<Residence>>,
    position: Option<crate::descriptor_lifetimes::DescriptorPosition>,
    successor: Option<(usize, EdgeId)>,
    reference_candidates: Option<&'a crate::reference_ends::Candidates>,
    reference_ends: Vec<ReferenceEnd>,
    claim_flow: Option<claims::Flow<'a>>,
    index_relations: Option<IndexRelations>,
    assembly_disposed_parameters: IdSet<PlaceId>,
    must_effect_out: Vec<bool>,
}

#[path = "walk/access.rs"]
mod analysis_access;
#[path = "walk/flow.rs"]
mod analysis_flow;
#[path = "walk/operations.rs"]
mod analysis_operations;
#[path = "walk/liveness.rs"]
mod liveness;
mod machine;
mod permissions;
#[path = "regions/placed.rs"]
mod placed;
#[path = "regions/regions.rs"]
mod regions;
#[path = "regions/resident.rs"]
mod resident;
#[path = "walk/walk.rs"]
mod walk;

pub(crate) use liveness::runtime_array_region;
pub use liveness::{BorrowedAddressLiveness, borrowed_address_liveness};
use liveness::{index, live_entries, reference_backing_uses};
pub use machine::MachineAffine;
pub(crate) use machine::TypePermissions;
use machine::verify_schedule;
pub use permissions::declared_multiplicity;
use permissions::{analyze, prepare_disposition, validate_type_permissions};
pub(crate) use permissions::{
    required_parameter_multiplicity, required_result_multiplicity, validate_carried_permissions,
};
use regions::{
    affine_path_tip, canonical_affine_inline_region, classify_store, lookup_structural_type,
    owned_qualification_region, vacant_region_with,
};
#[cfg(test)]
use walk::validate_successor;
use walk::{Walked, walk};

#[cfg(test)]
mod tests;
