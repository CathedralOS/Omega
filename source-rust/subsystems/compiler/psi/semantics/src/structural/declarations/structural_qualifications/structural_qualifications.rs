// Structural qualification checking shared by source lowering, the lowered-form
// checker, and artifact ingress. A structural value's domains are part of its
// declared type, just as a scalar's are (`scalar_qualifications`), so a domain
// named on a record parameter, result, or field is a contract the lowered form
// must keep rather than a label checked only at surface level.
//
// Every root place declares its whole-value domains and the projected domains
// of fields beneath it (`StructuralPathQualification`). A non-root place carries
// the memberships its root declares beneath its path. Each typed transfer (call
// argument, call result, successor argument, normal return, copy/move, field
// initializer or store) must deliver the exact memberships its destination
// declares (`wiki/spec/language/domains.md`). Membership changes only at an
// explicit `StructuralQualificationChange` cast (which names the issuer route
// of every added routed domain, and routes predicate-bearing additions through
// a block whose invariant proves them) or at provisioning that adds only free
// domains.
//
// Validation runs in three layers: per-machine transfer/cast/conservation
// checks (`validate_machine`), whole-value routed replacement checks
// (`validate_routed_replacements`), and interprocedural operation-permission
// checks (`operation_permissions::validate`).

// Scope boundary: scalar-only domain qualifications live in
// `scalar_qualifications`. `validate_shape` checks transfers, domain theories,
// and issuer routes; primitive byte-predicate truth is judged separately at
// cast edges via `byte_change_judgments` (and required to hold at ingress in
// `validate`).

use application_identity::type_identity::TypeIdentityPackageOwnerVisitor;
use application_identity::type_identity::TypeIdentityVisitError;
use application_identity::type_identity::visit_static_argument_package_owners;
use application_identity::type_identity::visit_type_identity_package_owners;
use application_identity::type_identity::vocabulary::OwnerForm;

use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, ContentPlaceVersion, EdgeId, IntegerType, MachineId,
    OperationId, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralCaseId,
    StructuralDomainId, StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    Operation, OperationKind, StructuralArgument, StructuralDomainDeclaration,
    StructuralEstablishmentRoute, StructuralPathQualification, StructuralPathSegment,
    StructuralQualificationChange, StructuralTypeDeclaration, StructuralTypeShape,
    TargetMachineCallable, TerminalMachine, TerminalModule, Terminator,
};

use crate::descriptors::row_source::{
    BorrowedStorageClosure, BorrowedStorageWaveCursor, DescriptorRowSource,
};
use crate::domain_issuance::{
    DeniedEstablishment, boundary_provider_authorizes_introduction, excludes_machine,
    issuer_route_authorizes,
};

/// The one rule a lowered structural value breaks, and in which machine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructuralQualificationError {
    pub machine: Option<MachineId>,
    pub detail: &'static str,
    pub violation: Option<QualificationViolation>,
}

/// The originating operation or cast that lacks permission to establish or use a domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QualificationViolation {
    Establishment(DeniedEstablishment),
    /// A cast that would introduce content-bearing qualification no
    /// conservation law of its machine transfers. Every content-bearing
    /// domain is authority, so only an admitted provider or an installed
    /// entry parameter can introduce its content.
    FreshContent(DeniedEstablishment),
    Conservation {
        machine: MachineId,
        obligation: semantic_vocabulary::ObligationId,
    },
    Operation {
        machine: MachineId,
        operation: OperationId,
    },
    Block {
        machine: MachineId,
        block: BlockId,
    },
}

type Judged<T> = Result<T, StructuralQualificationError>;

fn malformed<T>(machine: Option<MachineId>, detail: &'static str) -> Judged<T> {
    Err(StructuralQualificationError {
        violation: None,
        machine,
        detail,
    })
}

/// The memberships of one place: its whole-value domains and the domains of
/// the places beneath it, each list sorted and free of repeats.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Memberships {
    pub whole: Vec<StructuralDomainId>, // Sorted, deduplicated whole-value domains.
    pub projected: Vec<StructuralPathQualification>, // Sorted, deduplicated subpath domains.
}

impl Memberships {
    fn of(whole: &[StructuralDomainId], projected: &[StructuralPathQualification]) -> Self {
        let mut result = Self {
            whole: whole.to_vec(),
            projected: projected.to_vec(),
        };
        if result.whole.len() > 1 && !result.whole.windows(2).all(|pair| pair[0] < pair[1]) {
            if !result.whole.is_sorted() {
                result.whole.sort_unstable();
            }
            result.whole.dedup();
        }
        if result.projected.len() > 1 && !result.projected.windows(2).all(|pair| pair[0] < pair[1])
        {
            if !result.projected.is_sorted() {
                result.projected.sort_unstable();
            }
            result.projected.dedup();
        }
        result
    }

    fn is_empty(&self) -> bool {
        self.whole.is_empty() && self.projected.is_empty()
    }

    /// The memberships of the place `path` beneath this one: the rows whose
    /// path is exactly `path` become whole-value domains, the rows beneath it
    /// keep the rest of their path.
    pub fn beneath(&self, path: &[StructuralPathSegment]) -> Self {
        let Some(rows) = self.rows_with_prefix(path) else {
            let (whole, projected) =
                StructuralPathQualification::select(&self.whole, &self.projected, path);
            return Self { whole, projected };
        };
        let exact = rows.partition_point(|row| row.path.len() == path.len());
        Self {
            whole: rows[..exact].iter().map(|row| row.domain).collect(),
            projected: rows[exact..]
                .iter()
                .map(|row| StructuralPathQualification {
                    path: (&row.path[path.len()..]).into(),
                    domain: row.domain,
                })
                .collect(),
        }
    }

    /// `beneath(path).whole`, without building the rows beneath `path`.
    fn whole_at(&self, path: &[StructuralPathSegment]) -> Vec<StructuralDomainId> {
        if path.is_empty() {
            return self.whole.clone();
        }
        if let Some(rows) = self.rows_with_prefix(path) {
            return rows
                .iter()
                .take_while(|row| row.path.len() == path.len())
                .map(|row| row.domain)
                .collect();
        }
        let mut domains: Vec<_> = self
            .projected
            .iter()
            .filter(|row| {
                row.path.len() == path.len()
                    && StructuralPathQualification::selected_suffix(&row.path, path).is_some()
            })
            .map(|row| row.domain)
            .collect();
        domains.sort_unstable();
        domains.dedup();
        domains
    }

    /// The rows whose path starts with `path`, in order. An indexed step also
    /// selects `AllElements` rows, which sort apart from the exact ones, so
    /// such a path has no single range and returns `None`. So does the empty
    /// path, whose whole-value domains are not rows.
    fn rows_with_prefix(
        &self,
        path: &[StructuralPathSegment],
    ) -> Option<&[StructuralPathQualification]> {
        if path.is_empty()
            || path.iter().any(|step| {
                matches!(
                    step,
                    StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::RuntimeIndex { .. }
                )
            })
        {
            return None;
        }
        // Lexicographic order keeps every extension of `path` right after it.
        let start = self
            .projected
            .partition_point(|row| row.path.as_ref() < path);
        let rows = &self.projected[start..];
        Some(&rows[..rows.partition_point(|row| row.path.starts_with(path))])
    }
}

/// Recognize boundary requirements already expressed by the input types.
/// This establishes no actual membership: the structural-call judgment must
/// still require each actual to deliver its formal's exact domains. Normalize
/// each formal once, then compare complete domain identities at exact paths.
pub fn formal_domains_cover_requirements(
    formals: &[terminal_psi::StructuralParameterDeclaration],
    requirements: &[terminal_psi::StructuralDomainRequirement],
) -> bool {
    if requirements.is_empty() {
        return true;
    }
    let memberships = formals
        .iter()
        .map(|formal| Memberships::of(&formal.qualifications, &formal.projected_qualifications))
        .collect::<Vec<_>>();
    requirements.iter().all(|requirement| {
        let Ok(position) = usize::try_from(requirement.argument_index) else {
            return false;
        };
        let Some(formal) = formals.get(position) else {
            return false;
        };
        if formal.position != requirement.argument_index {
            return false;
        }
        let declared = &memberships[position];
        if requirement.path.is_empty() {
            sorted_index_by_u64_id(&declared.whole, requirement.domain.get(), |id| id.get())
                .is_some()
        } else {
            contains_projected_membership(
                &declared.projected,
                &requirement.path,
                requirement.domain,
            )
        }
    })
}

pub(super) fn sorted_index_by_u64_id<T>(
    sorted: &[T],
    target: u64,
    key: impl Fn(&T) -> u64,
) -> Option<usize> {
    let first = key(sorted.first()?);
    if target <= first {
        return (target == first).then_some(0);
    }
    let last_index = sorted.len() - 1;
    let last = key(&sorted[last_index]);
    if target >= last {
        return (target == last).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = target
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(slot)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(slot);
    }
    if let Some(offset) = target
        .checked_sub(first)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(offset)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(offset);
    }
    sorted[1..last_index]
        .binary_search_by_key(&target, key)
        .ok()
        .map(|slot| 1 + slot)
}

fn contains_projected_membership(
    projected: &[StructuralPathQualification],
    path: &[StructuralPathSegment],
    domain: StructuralDomainId,
) -> bool {
    let cmp = |membership: &StructuralPathQualification| {
        membership
            .path
            .as_ref()
            .cmp(path)
            .then_with(|| membership.domain.cmp(&domain))
    };
    let Some(first) = projected.first() else {
        return false;
    };
    match cmp(first) {
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => {}
    }
    let last_index = projected.len() - 1;
    match cmp(&projected[last_index]) {
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return false;
    }
    projected[1..last_index].binary_search_by(cmp).is_ok()
}

fn find_change_index(changes: MachineChanges<'_>, target: (EdgeId, u32)) -> Option<usize> {
    let mut low = 0usize;
    let mut high = changes.len();
    while low < high {
        let mid = low + (high - low) / 2;
        let row = &changes[mid];
        if (row.edge, row.argument_ordinal) < target {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    changes
        .get(low)
        .is_some_and(|row| (row.edge, row.argument_ordinal) == target)
        .then_some(low)
}

struct Declared<'a> {
    machine: &'a TerminalMachine,
    partition_casts: std::cell::OnceCell<
        Result<
            crate::content_transformations::partition::Casts,
            crate::content_transformations::ConservationRefusal,
        >,
    >,
    /// Every root place that declares memberships, by place identity.
    declared: Vec<(PlaceId, StructuralTypeId, Memberships)>,
    /// Sorted unique non-`Owned` block parameters that pass `arrival_parameter` validation.
    borrowed_block_params: Vec<PlaceId>,
    /// Sorted roots with a projected membership through `AllElements`, found
    /// once on the first query.
    wildcard_roots: std::cell::OnceCell<std::sync::Arc<[PlaceId]>>,
}

impl<'a> Declared<'a> {
    fn new(machine: &'a TerminalMachine) -> Judged<Self> {
        let mut declared = Vec::new();
        for parameter in &machine.structural_parameters {
            declared.push((
                parameter.place,
                parameter.structural_type,
                Memberships::of(
                    &parameter.qualifications,
                    &parameter.projected_qualifications,
                ),
            ));
        }
        let mut borrowed_candidates = Vec::new();
        for block in &machine.blocks {
            let can_be_borrowed_arrival = block.id != machine.entry;
            for (parameter_index, parameter) in block.structural_parameters.iter().enumerate() {
                declared.push((
                    parameter.place,
                    parameter.structural_type,
                    Memberships::of(
                        &parameter.qualifications,
                        &parameter.projected_qualifications,
                    ),
                ));
                if can_be_borrowed_arrival
                    && parameter.access != terminal_psi::StructuralAccess::Owned
                    && usize::try_from(parameter.position).ok() == Some(parameter_index)
                {
                    borrowed_candidates.push((parameter.place, block.id, parameter.position));
                }
            }
        }
        if let Some(result) = machine.result.structural() {
            declared.push((
                result.place,
                result.structural_type,
                Memberships::of(&result.qualifications, &result.projected_qualifications),
            ));
        }
        for operation in machine.operations() {
            if let Some(result) = operation.result.structural() {
                declared.push((
                    result.place,
                    result.structural_type,
                    Memberships::of(&result.qualifications, &result.projected_qualifications),
                ));
            }
        }
        if declared.len() > 1 && !declared.is_sorted_by_key(|(place, _, _)| *place) {
            declared.sort_unstable_by_key(|(place, _, _)| *place);
        }
        if declared.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return malformed(
                Some(machine.id),
                "a structural place declares its memberships twice",
            );
        }
        let borrowed_block_params = if borrowed_candidates.is_empty() {
            Vec::new()
        } else {
            // `declared` already proved each parameter place is unique across
            // machine and block parameters; match `arrival_parameter`'s exact
            // uniqueness checks on `machine.blocks` and `machine.structural_places`.
            let mut candidate_blocks: Vec<(BlockId, u8)> = borrowed_candidates
                .iter()
                .map(|(_, block, _)| (*block, 0u8))
                .collect();
            candidate_blocks.sort_unstable_by_key(|(block, _)| *block);
            candidate_blocks.dedup_by_key(|(block, _)| *block);
            for block in &machine.blocks {
                if let Some(block_index) =
                    sorted_index_by_u64_id(&candidate_blocks, block.id.get(), |(id, _)| id.get())
                {
                    candidate_blocks[block_index].1 =
                        candidate_blocks[block_index].1.saturating_add(1);
                }
            }
            borrowed_candidates.sort_unstable_by_key(|(place, _, _)| *place);
            let mut place_counts = vec![0u8; borrowed_candidates.len()];
            let mut place_kind_matches = vec![false; borrowed_candidates.len()];
            for row in &machine.structural_places {
                if let Some(candidate_index) =
                    sorted_index_by_u64_id(&borrowed_candidates, row.id.get(), |(place, _, _)| {
                        place.get()
                    })
                {
                    place_counts[candidate_index] = place_counts[candidate_index].saturating_add(1);
                    let (_, expected_block, expected_position) =
                        borrowed_candidates[candidate_index];
                    if matches!(
                        row.kind,
                        semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                            block,
                            position,
                        } if block == expected_block && position == expected_position
                    ) {
                        place_kind_matches[candidate_index] = true;
                    }
                }
            }
            borrowed_candidates
                .iter()
                .enumerate()
                .filter_map(|(candidate_index, &(place, block, _))| {
                    let block_unique =
                        sorted_index_by_u64_id(&candidate_blocks, block.get(), |(id, _)| id.get())
                            .is_some_and(|block_pos| candidate_blocks[block_pos].1 == 1);
                    (block_unique
                        && place_counts[candidate_index] == 1
                        && place_kind_matches[candidate_index])
                        .then_some(place)
                })
                .collect()
        };
        // Additional physical roots (literal and trivial homes) have no
        // declaration memberships. Merge sorted actual rows once, without
        // repeated whole-machine place lookup or sparse-ID allocation.
        let mut extra = machine
            .structural_places
            .iter()
            .filter_map(|row| row.kind.produced_structural_type().map(|ty| (row.id, ty)))
            .collect::<Vec<_>>();
        if extra.len() > 1 && !extra.is_sorted_by_key(|(place, _)| *place) {
            extra.sort_unstable_by_key(|(place, _)| *place);
        }
        if extra.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return malformed(
                Some(machine.id),
                "a physical structural root is declared twice",
            );
        }
        let merged = if extra.is_empty() {
            declared
        } else {
            let mut merged = Vec::with_capacity(declared.len() + extra.len());
            let mut existing = declared.into_iter().peekable();
            let mut extra = extra.into_iter().peekable();
            while existing.peek().is_some() || extra.peek().is_some() {
                match (existing.peek(), extra.peek()) {
                    (Some((left, _, _)), Some((right, _))) if left == right => {
                        let row = existing.next().expect("declared row");
                        let physical = extra.next().expect("physical row");
                        if row.1 != physical.1 {
                            return malformed(
                                Some(machine.id),
                                "a physical root has a different declared carrier",
                            );
                        }
                        merged.push(row);
                    }
                    (Some((left, _, _)), Some((right, _))) if left < right => {
                        merged.push(existing.next().expect("declared row"));
                    }
                    (Some(_), None) => merged.push(existing.next().expect("declared row")),
                    _ => {
                        let (place, ty) = extra.next().expect("physical row");
                        merged.push((place, ty, Memberships::default()));
                    }
                }
            }
            merged
        };
        Ok(Self {
            partition_casts: std::cell::OnceCell::new(),
            machine,
            declared: merged,
            borrowed_block_params,
            wildcard_roots: std::cell::OnceCell::new(),
        })
    }

    /// Whether `place` declares a projected membership through `AllElements`.
    fn has_wildcard_membership(&self, place: PlaceId) -> bool {
        let roots = self.wildcard_roots.get_or_init(|| {
            self.declared
                .iter()
                .filter(|(_, _, memberships)| {
                    memberships
                        .projected
                        .iter()
                        .any(|row| row.path.contains(&StructuralPathSegment::AllElements))
                })
                .map(|(root, _, _)| *root)
                .collect()
        });
        sorted_index_by_u64_id(roots, place.get(), |root| root.get()).is_some()
    }

    /// Whether `place` is a valid non-`Owned` block parameter matching `arrival_parameter`.
    fn is_borrowed_block_parameter(&self, place: PlaceId) -> bool {
        !self.borrowed_block_params.is_empty()
            && sorted_index_by_u64_id(&self.borrowed_block_params, place.get(), |id| id.get())
                .is_some()
    }

    /// What `place` declares. A root no declaration covers (a literal, an
    /// attachment, a trivial local) holds no membership.
    fn root(&self, place: PlaceId) -> Memberships {
        self.row(place).map(|row| row.2.clone()).unwrap_or_default()
    }

    fn row(&self, place: PlaceId) -> Option<&(PlaceId, StructuralTypeId, Memberships)> {
        sorted_index_by_u64_id(&self.declared, place.get(), |(id, _, _)| id.get())
            .map(|index| &self.declared[index])
    }

    fn at(&self, place: PlaceId, path: &[StructuralPathSegment]) -> Memberships {
        self.row(place)
            .map(|row| {
                if row.2.is_empty() {
                    Memberships::default()
                } else if path.is_empty() {
                    row.2.clone()
                } else {
                    row.2.beneath(path)
                }
            })
            .unwrap_or_default()
    }

    fn argument(&self, argument: &StructuralArgument) -> Memberships {
        self.at(argument.place, &argument.path)
    }

    fn machine(&self) -> Option<MachineId> {
        Some(self.machine.id)
    }
}

/// One declaration-owned clause at one actual storage occurrence. This is a
/// reconstructed query result, not additional terminal evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefaultRequirement {
    pub root: PlaceId,
    pub path: Vec<StructuralPathSegment>,
    pub carrier: StructuralTypeId,
    origin: DefaultClause,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DefaultClause {
    Type(usize),
    Domain(StructuralDomainId),
}

impl DefaultRequirement {
    /// Compare declaration-owned clauses independently of their source alias.
    /// Consumers must separately compare resolved actual storage.
    pub fn same_clause(&self, other: &Self) -> bool {
        self.carrier == other.carrier && self.origin == other.origin
    }

    /// The named domain whose predicate this clause owes, or `None` when the
    /// clause belongs to the data type's own default `requires`.
    pub fn domain(&self) -> Option<StructuralDomainId> {
        match self.origin {
            DefaultClause::Domain(domain) => Some(domain),
            DefaultClause::Type(_) => None,
        }
    }

    /// The canonical position inside the carrier data type's `requires` list,
    /// or `None` when the clause belongs to a named domain.
    pub fn type_clause_index(&self) -> Option<usize> {
        match self.origin {
            DefaultClause::Type(position) => Some(position),
            DefaultClause::Domain(_) => None,
        }
    }
}

/// Existing storage one operation changes, as each possible lender holds it.
enum Changed<'path> {
    /// Every value that contains `path` beneath `root` changes with it.
    Containing {
        /// The write selects a member below the final path. A write with an
        /// unknown or whole extent cannot preserve content at that path.
        changes_member: bool,
        root: PlaceId,
        path: Vec<StructuralPathSegment>,
    },
    /// The value at `path` beneath `root` is replaced through a display that
    /// may show fewer domains than its lender declares.
    Replaced {
        displayed_root: PlaceId,
        displayed_path: &'path [StructuralPathSegment],
        root: PlaceId,
        path: Vec<StructuralPathSegment>,
        call_argument: Option<usize>,
    },
}

#[derive(Clone, Copy)]
enum WindowWrite<'a> {
    Store(&'a [StructuralPathSegment]),
    ExclusiveCall(StructuralTypeId),
}

/// Preserve the first failed judgment and skip later checks on the same operation.
fn check_storage_uses(
    kind: &OperationKind,
    mut check: impl FnMut(
        terminal_psi::StructuralStorageUse<'_>,
        Option<access_vocabulary::AccessOperation>,
    ) -> Judged<()>,
) -> Judged<()> {
    let mut result = Ok(());
    kind.visit_storage_uses_with_arguments(
        |_| true,
        |storage, effect| {
            if result.is_ok() {
                result = check(storage, effect);
            }
        },
    );
    result
}

/// Construction owes its clauses immediately. Writes and exclusive calls
/// can instead open a restoration window on existing storage.
pub fn operation_writes_default_storage(kind: &OperationKind) -> bool {
    let mut writes = false;
    kind.visit_storage_uses_with_arguments(
        |_| true,
        |_, effect| writes |= writes_default_storage(effect),
    );
    writes
        || kind.structural_arguments().iter().any(|argument| {
            matches!(
                argument.access,
                terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            )
        })
}

fn writes_default_storage(effect: Option<access_vocabulary::AccessOperation>) -> bool {
    effect.is_some_and(|effect| {
        matches!(
            effect,
            access_vocabulary::AccessOperation::Write
                | access_vocabulary::AccessOperation::Atomic(_)
        ) && effect.reads_and_writes().1
    })
}

/// Module-wide precomputed reachability of type defaults across every
/// declared structural type. Computing this once per module lets per-machine
/// `DefaultRequirements` share the slice instead of rescanning all types.
pub struct PreparedTypeDefaults {
    type_defaults: std::sync::Arc<[bool]>,
}

impl PreparedTypeDefaults {
    pub fn new(types: &[StructuralTypeDeclaration]) -> Result<Self, &'static str> {
        Ok(Self {
            type_defaults: std::sync::Arc::from(compute_type_defaults(types)?),
        })
    }

    pub(crate) fn as_slice(&self) -> &[bool] {
        &self.type_defaults
    }
}

/// The default clauses of actual declared storage. Additional entry facts and
/// the result placeholder are not storage declarations. Named memberships only
/// select what must be proved; they never supply predicate truth.
pub struct DefaultRequirements<'a> {
    types: &'a [StructuralTypeDeclaration],
    type_index: Option<&'a crate::descriptor_lifetimes::StructuralTypeIndex<'a>>,
    domains: &'a [StructuralDomainDeclaration],
    machine: &'a TerminalMachine,
    declared: Declared<'a>,
    type_defaults: std::borrow::Cow<'a, [bool]>, // Indexed by `types` ordinal; borrows `PreparedTypeDefaults` when shared across machines.
}

#[derive(Clone, Copy)]
enum TypeLookup<'a> {
    Slice(&'a [StructuralTypeDeclaration]),
    Indexed(&'a crate::descriptor_lifetimes::StructuralTypeIndex<'a>),
}

impl<'a> crate::StructuralDeclarations<'a> for TypeLookup<'a> {
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Slice(types) => types.iter().find_declaration(id),
            Self::Indexed(index) => (*index).find_declaration(id),
        }
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        match self {
            Self::Slice(types) => types.iter().any_with_id(id, predicate),
            Self::Indexed(index) => (*index).any_with_id(id, predicate),
        }
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Slice(types) => types.iter().unique(id),
            Self::Indexed(index) => (*index).unique(id),
        }
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Slice(types) => types.iter().representation_view(view, stored),
            Self::Indexed(index) => (*index).representation_view(view, stored),
        }
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Slice(types) => types.iter().inline_carrier(field),
            Self::Indexed(index) => (*index).inline_carrier(field),
        }
    }

    fn leaf_declaration(
        &self,
        field_type: &terminal_psi::StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Slice(types) => types.iter().leaf_declaration(field_type),
            Self::Indexed(index) => (*index).leaf_declaration(field_type),
        }
    }
}

#[derive(Clone, Copy)]
enum DefaultDemand {
    Snapshot,
    Restoration,
    PartialWrite,
}

mod access_policies;
mod caller_matching;
mod default_bindings;
mod default_operations;
mod default_requirements;
mod machine_validation;
// Access rules follow the value and its live storage. Check every possible
// backing and carry each exact argument relationship through its callers.
#[path = "operation_permissions/operation_permissions.rs"]
mod operation_permissions;

use access_policies::validate_access_policies;
pub use access_policies::{
    same_access_policy, validate_access_policy, validate_scalar_access_policy,
};
pub use caller_matching::caller_matches_machine;
use caller_matching::{MachineCallerDescription, read_machine_caller_declaration};
pub use default_bindings::default_domain_clause_with_index;
use default_bindings::{
    Rerooted, displayed, domain, field_segments, judged_elsewhere, require_exact,
    validate_declared, zero_active_path, zero_admits, zero_defaults_supported,
};
pub(crate) use default_bindings::{compute_type_defaults, default_domain_clause};
use default_requirements::{call_restored_domains, call_restored_domains_at};
pub(crate) use machine_validation::{MachineChanges, MachineChangesIndex};
use machine_validation::{byte_change_judgment, validate_machine};

fn with_owned_wave_cursor<'m, R>(
    module: &'m TerminalModule,
    run: impl FnOnce(&mut BorrowedStorageWaveCursor<'_, 'm>) -> R,
) -> R {
    match crate::ModuleAnalyses::new(module) {
        Ok(mut analyses) => run(&mut BorrowedStorageWaveCursor::evicting(&mut analyses)),
        Err(error) => run(&mut BorrowedStorageWaveCursor::malformed(module, error)),
    }
}

/// Check the exact membership transfers, domain theories and issuer routes.
/// Byte predicate truth is a separate establishment judgment at each cast edge.
pub fn validate_shape(module: &TerminalModule) -> Judged<()> {
    let bodies = module
        .machines
        .iter()
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    validate_shape_for_bodies(module, &bodies)
}

/// Check the complete vocabulary and prove returned memberships for the exact
/// checked bodies. Artifact ingress uses every module body through validate_shape.
pub fn validate_shape_for_bodies(module: &TerminalModule, bodies: &[MachineId]) -> Judged<()> {
    validate_access_policies(module)?;
    with_owned_wave_cursor(module, |rows| {
        let row_source = rows.as_row_source();
        let facts =
            crate::membership_facts::analyze_bodies_from(&row_source, bodies).map_err(|error| {
                StructuralQualificationError {
                    violation: None,
                    machine: error.machine(),
                    detail: error.detail,
                }
            })?;
        drop(row_source);
        validate_shape_from_facts(rows, &facts, &[], &[], &[])
    })
}

/// Inputs for validating generic structural shape, routed replacements, and
/// operation permissions from precomputed body memberships.
pub struct GenericShapeValidationRequest<'a, 'm> {
    pub memberships: &'a crate::membership_facts::BodyMemberships<'m>,
    pub analyses: Option<&'a crate::ModuleAnalyses<'m>>,
    pub static_parameters: &'a [terminal_psi::static_reach::StaticReachParameter],
    pub source_witnesses: &'a [terminal_psi::ClosedConformanceApplication],
    pub private_helpers: &'a [MachineId],
    pub review_members: &'a [(semantic_vocabulary::BoundaryMachineId, MachineId)],
    /// When `Some(mask)` matches `module.machines.len()`, skips per-machine
    /// validation for machines whose CFG and non-scalar operations are
    /// unchanged since Pass 1.
    pub changed_non_scalar: Option<&'a [bool]>,
}

impl<'a, 'm> GenericShapeValidationRequest<'a, 'm> {
    pub fn new(memberships: &'a crate::membership_facts::BodyMemberships<'m>) -> Self {
        Self {
            memberships,
            analyses: None,
            static_parameters: &[],
            source_witnesses: &[],
            private_helpers: &[],
            review_members: &[],
            changed_non_scalar: None,
        }
    }
}

enum MembershipFactsInput<'a, 'm> {
    Borrowed(&'a crate::membership_facts::MembershipFacts),
    Owned(crate::membership_facts::BodyMemberships<'m>),
}

impl MembershipFactsInput<'_, '_> {
    fn facts(&self) -> &crate::membership_facts::MembershipFacts {
        match self {
            Self::Borrowed(facts) => facts,
            Self::Owned(memberships) => memberships.facts(),
        }
    }
}

/// Validates generic structural shape, routed replacements, and operation
/// permissions from precomputed body memberships, collecting every independent
/// per-machine and operation-permission refusal.
fn unchanged_non_scalar_skip(module: &TerminalModule, changed_non_scalar: Option<&[bool]>) -> bool {
    changed_non_scalar.is_some_and(|mask| {
        mask.len() == module.machines.len() && mask.iter().all(|&changed| !changed)
    })
}

pub fn validate_generic_shape(
    request: GenericShapeValidationRequest<'_, '_>,
) -> Result<(), Vec<StructuralQualificationError>> {
    let module = request.memberships.module();
    if unchanged_non_scalar_skip(module, request.changed_non_scalar) {
        return Ok(());
    }
    if let Err(error) = validate_access_policies(module) {
        return Err(vec![error]);
    }
    let memberships = MembershipFactsInput::Borrowed(request.memberships.facts());
    match request.analyses {
        Some(analyses) => validate_shape_from_facts_all(
            &mut BorrowedStorageWaveCursor::shared(analyses),
            memberships,
            request.static_parameters,
            request.source_witnesses,
            request.private_helpers,
            request.review_members,
            request.changed_non_scalar,
        ),
        None => with_owned_wave_cursor(module, |rows| {
            validate_shape_from_facts_all(
                rows,
                memberships,
                request.static_parameters,
                request.source_witnesses,
                request.private_helpers,
                request.review_members,
                request.changed_non_scalar,
            )
        }),
    }
}

/// Like [`validate_generic_shape`], taking ownership of `memberships` so its
/// scalar membership tables are dropped immediately after per-machine
/// declaration checks — before routed-replacement and operation-permission
/// passes allocate borrowed-storage descriptor rows.
#[allow(clippy::too_many_arguments)]
pub fn validate_generic_shape_consuming<'m>(
    memberships: crate::membership_facts::BodyMemberships<'m>,
    analyses: Option<&mut crate::ModuleAnalyses<'m>>,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
    review_members: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    changed_non_scalar: Option<&[bool]>,
) -> Result<(), Vec<StructuralQualificationError>> {
    let module = memberships.module();
    if unchanged_non_scalar_skip(module, changed_non_scalar) {
        return Ok(());
    }
    if let Err(error) = validate_access_policies(module) {
        return Err(vec![error]);
    }
    let memberships = MembershipFactsInput::Owned(memberships);
    match analyses {
        Some(analyses) => validate_shape_from_facts_all(
            &mut BorrowedStorageWaveCursor::evicting(analyses),
            memberships,
            static_parameters,
            source_witnesses,
            private_helpers,
            review_members,
            changed_non_scalar,
        ),
        None => with_owned_wave_cursor(module, |rows| {
            validate_shape_from_facts_all(
                rows,
                memberships,
                static_parameters,
                source_witnesses,
                private_helpers,
                review_members,
                changed_non_scalar,
            )
        }),
    }
}

fn validate_shape_from_facts(
    rows: &mut BorrowedStorageWaveCursor<'_, '_>,
    facts: &crate::membership_facts::MembershipFacts,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
) -> Judged<()> {
    validate_shape_from_facts_all(
        rows,
        MembershipFactsInput::Borrowed(facts),
        static_parameters,
        source_witnesses,
        private_helpers,
        &[],
        None,
    )
    .map_err(|mut errors| errors.remove(0))
}

#[allow(clippy::too_many_arguments)]
fn validate_shape_from_facts_all<'m>(
    rows: &mut BorrowedStorageWaveCursor<'_, 'm>,
    memberships: MembershipFactsInput<'_, 'm>,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
    review_members: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    changed_non_scalar: Option<&[bool]>,
) -> Result<(), Vec<StructuralQualificationError>> {
    let module = rows.module();
    let mut errors = Vec::new();
    #[cfg(test)]
    let declaration_start = std::time::Instant::now();
    let change_source = rows.analyses().map_err(|_| {
        machine_validation::MachineChangesIndex::new(&module.types.structural_qualification_changes)
    });
    // All machines see the same immutable type contracts. A failed preparation
    // cannot establish the empty-return exception for any of them.
    let inhabitation = std::sync::OnceLock::new();
    let mut permissions = operation_permissions::PermissionRoots::new(module);
    let routed_domains =
        RoutedDomains::new(&module.types.structural_domains).map_err(|error| vec![error])?;
    let mut routed_declared: Vec<(usize, Declared<'_>)> = Vec::new();
    let mut restoration_slots: Vec<usize> = Vec::new();
    // Only an exact mask can justify skipping a machine.
    let changed_non_scalar = changed_non_scalar.filter(|mask| mask.len() == module.machines.len());
    let mut any_changed_routed = changed_non_scalar.is_none();
    let mut any_changed_restoration = changed_non_scalar.is_none();
    let mut any_changed_permission = changed_non_scalar.is_none();
    let should_validate = |slot: usize| !matches!(changed_non_scalar, Some(mask) if !mask[slot]);
    // Each machine's declarations are checked on their own. Workers return one
    // row per machine, and the loop below merges the rows in module order, so
    // roots and refusals do not depend on which worker finished first.
    let checked_machines = {
        let facts = memberships.facts();
        let row_source = rows.as_row_source();
        let check = |slot: usize| {
            let machine = &module.machines[slot];
            let places = Declared::new(machine)?;
            let root = permissions.select(&places);
            let refused = if should_validate(slot) {
                let changes = match &change_source {
                    Ok(analyses) => analyses.qualification_changes(machine.id),
                    Err(index) => index
                        .for_machine(&module.types.structural_qualification_changes, machine.id),
                };
                validate_machine(&row_source, &places, changes, facts, &inhabitation, None).err()
            } else {
                None
            };
            let restoration = machine_has_qualified_whole_referent_window(machine);
            let routed = (!routed_domains.is_empty()
                && machine_mentions_routed(machine, &routed_domains))
            .then_some(places);
            Ok((root, refused, routed, restoration))
        };
        let collect = |changed| {
            crate::ordered_work::map_in_order(
                (0..module.machines.len())
                    .filter(|&slot| should_validate(slot) == changed)
                    .collect(),
                || (),
                |(), slot| (slot, check(slot)),
            )
        };
        let mut checked = collect(true);
        // A changed root needs the complete caller closure. Preserve declaration
        // order in that case, including malformed inventories.
        if changed_non_scalar.is_some()
            && checked.iter().any(|(_, result)| match result {
                Ok((root, _, routed, restoration)) => {
                    root.is_some() || routed.is_some() || *restoration
                }
                Err(_) => true,
            })
        {
            checked.extend(collect(false));
            checked.sort_unstable_by_key(|(slot, _)| *slot);
        }
        checked
    };
    for (slot, checked) in checked_machines {
        let (root, refused, routed, restoration) = match checked {
            Ok(checked) => checked,
            Err(error) => {
                // Permission discovery skips bodyless declarations and
                // stops at its first malformed inventory. Transfer checking
                // still reports every machine's error.
                let error: StructuralQualificationError = error;
                errors.push(error.clone());
                if module.machines[slot].blocks.is_empty() {
                    permissions.record(Ok(None));
                } else {
                    permissions.record(Err(error));
                }
                continue;
            }
        };
        any_changed_permission |= should_validate(slot) && root.is_some();
        errors.extend(refused);
        permissions.record(Ok(root));
        if let Some(places) = routed {
            any_changed_routed |= should_validate(slot);
            routed_declared.push((slot, places));
        }
        if restoration {
            any_changed_restoration |= should_validate(slot);
            restoration_slots.push(slot);
        }
    }
    #[cfg(test)]
    operation_permissions::qualification_benchmark::DECLARATION_NS.store(
        declaration_start.elapsed().as_nanos() as usize,
        std::sync::atomic::Ordering::Relaxed,
    );
    // `facts` is unused downstream of per-machine declaration checks; drop
    // owned `BodyMemberships` now before routed/permission descriptor closures
    // allocate rows.
    drop(memberships);
    // Routed replacements, whole-referent restorations, operation permissions,
    // and downstream write-frame checks share one `BorrowedStorage` row family
    // bounded by `WARM_DESCRIPTOR_ROW_BYTES` instead of wiping all rows between passes.
    let routed_result = if any_changed_routed {
        validate_routed_replacements_with_declared(rows, &routed_domains, routed_declared)
    } else {
        Ok(())
    };
    let restoration_result = if any_changed_restoration {
        validate_whole_referent_restorations(rows, &restoration_slots)
    } else {
        Ok(())
    };
    let permission_result = if any_changed_permission {
        operation_permissions::validate_all(
            permissions,
            rows,
            static_parameters,
            source_witnesses,
            private_helpers,
            review_members,
        )
    } else {
        Ok(())
    };
    if let Err(error) = routed_result {
        errors.push(error);
    }
    if let Err(error) = restoration_result {
        errors.push(error);
    }
    if let Err(mut permission_errors) = permission_result {
        errors.append(&mut permission_errors);
    }
    if let Err(error) = validate_change_owners(module) {
        errors.push(error);
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn validate_change_owners(module: &TerminalModule) -> Judged<()> {
    if module
        .types
        .structural_qualification_changes
        .iter()
        .any(|change| module.machine(change.machine).is_none())
    {
        return malformed(
            None,
            "a structural qualification change names an absent machine",
        );
    }
    Ok(())
}

/// Judge primitive byte casts from their actual arguments, reusing the
/// checker's prepared descriptor and storage history. False is reported as
/// unestablished; artifact ingress requires every result to be true.
#[cfg(test)]
pub fn byte_qualification_change_judgments_in(
    module: &TerminalModule,
    machine: &TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
) -> Judged<Vec<(EdgeId, bool)>> {
    let changes_index = MachineChangesIndex::new(&module.types.structural_qualification_changes);
    let changes =
        changes_index.for_machine(&module.types.structural_qualification_changes, machine.id);
    byte_change_judgments(
        &DescriptorRowSource::new(module),
        machine,
        analysis,
        changes,
    )
}

/// Judge byte-domain changes using the same module's shared change and type
/// indices. Each machine still checks its own declarations and successors.
pub fn byte_qualification_change_judgments_with_analyses(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
) -> Judged<Vec<(EdgeId, bool)>> {
    byte_change_judgments(
        &DescriptorRowSource::of(analyses),
        machine,
        analysis,
        analyses.qualification_changes(machine.id),
    )
}

fn byte_change_judgments(
    rows: &DescriptorRowSource<'_, '_>,
    machine: &TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    changes: MachineChanges<'_>,
) -> Judged<Vec<(EdgeId, bool)>> {
    let module = rows.module();
    let places = Declared::new(machine)?;
    if (1..changes.len()).any(|change_index| {
        changes[change_index - 1].edge == changes[change_index].edge
            && changes[change_index - 1].argument_ordinal == changes[change_index].argument_ordinal
    }) {
        return malformed(
            Some(machine.id),
            "byte qualification change repeats an exact successor argument",
        );
    }
    let mut used = vec![false; changes.len()];
    let mut judgments = Vec::new();
    // Even a machine without casts must validate its declarations and
    // successors. Only a matching transfer needs the module-wide type index.
    for block in &machine.blocks {
        let position =
            u32::try_from(block.operations.len()).map_err(|_| StructuralQualificationError {
                violation: None,
                machine: Some(machine.id),
                detail: "byte qualification cut exceeds descriptor coordinates",
            })?;
        for (edge, target, arguments) in block.terminator.successor_edge_transfers() {
            let target = machine.block(&target).ok_or(StructuralQualificationError {
                violation: None,
                machine: Some(machine.id),
                detail: "byte qualification successor names an absent block",
            })?;
            for (ordinal, source) in arguments.iter().enumerate() {
                let ordinal = u32::try_from(ordinal).map_err(|_| StructuralQualificationError {
                    violation: None,
                    machine: Some(machine.id),
                    detail: "byte qualification argument ordinal overflow",
                })?;
                let Some(change_idx) = find_change_index(changes, (edge, ordinal)) else {
                    continue;
                };
                let change = &changes[change_idx];
                let parameter = target
                    .structural_parameters
                    .get(ordinal as usize)
                    .filter(|parameter| parameter.place == change.destination)
                    .ok_or(StructuralQualificationError {
                        violation: None,
                        machine: Some(machine.id),
                        detail: "byte qualification change names another destination",
                    })?;
                used[change_idx] = true;
                if let Some(established) = byte_change_judgment(
                    module,
                    rows.type_index(),
                    &places,
                    change,
                    source,
                    &Memberships::of(
                        &parameter.qualifications,
                        &parameter.projected_qualifications,
                    ),
                    (block.id, position),
                    Some(&mut *analysis),
                )? {
                    judgments.push((edge, established));
                }
            }
        }
    }
    if used.iter().any(|&seen| !seen) {
        return malformed(
            Some(machine.id),
            "byte qualification change names no successor argument",
        );
    }
    Ok(judgments)
}

/// The complete structural membership judgment required at artifact ingress.
///
/// Its membership, cast and access-rule checks read their
/// descriptor closures from one bundle built for this call.
pub fn validate(module: &TerminalModule) -> Judged<()> {
    validate_access_policies(module)?;
    with_owned_wave_cursor(module, validate_from)
}

/// `validate`, reading descriptor rows from the module's shared analyses.
pub fn validate_in(analyses: &crate::ModuleAnalyses<'_>) -> Judged<()> {
    validate_access_policies(analyses.module())?;
    validate_from(&mut BorrowedStorageWaveCursor::shared(analyses))
}

fn validate_from(rows: &mut BorrowedStorageWaveCursor<'_, '_>) -> Judged<()> {
    let module = rows.module();
    let mut permissions = operation_permissions::PermissionRoots::new(module);
    let routed_domains = RoutedDomains::new(&module.types.structural_domains)?;
    let mut routed_declared: Vec<(usize, Declared<'_>)> = Vec::new();
    let mut restoration_slots: Vec<usize> = Vec::new();
    {
        let row_source = rows.as_row_source();
        let facts = crate::membership_facts::analyze_from(&row_source).map_err(|error| {
            StructuralQualificationError {
                violation: None,
                machine: error.machine(),
                detail: error.detail,
            }
        })?;
        // Prepare one shared closure for actual cast roots. An unsupported body
        // remains absent and cannot add evidence; it must not erase independent
        // supported rows. Modules without casts need no descriptor preparation.
        let graph = if module.types.structural_qualification_changes.is_empty() {
            crate::module_analyses::DescriptorRows::Owned(Vec::new())
        } else {
            row_source.successful_rows(
                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                module
                    .types
                    .structural_qualification_changes
                    .iter()
                    .map(|change| change.machine),
            )
        };
        let mut analysis = if module.types.structural_qualification_changes.is_empty() {
            crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &graph,
            )
        } else if let Ok(analyses) = row_source.analyses() {
            analyses.analysis(
                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                &graph,
            )
        } else {
            crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &graph,
            )
        };
        let changes_index = machine_validation::MachineChangesIndex::new(
            &module.types.structural_qualification_changes,
        );
        let inhabitation = std::sync::OnceLock::new();
        for (slot, machine) in module.machines.iter().enumerate() {
            let places = Declared::new(machine)?;
            permissions.record(Ok(permissions.select(&places)));
            if validate_machine(
                &row_source,
                &places,
                changes_index
                    .for_machine(&module.types.structural_qualification_changes, machine.id),
                &facts,
                &inhabitation,
                Some(&mut analysis),
            )?
            .iter()
            .any(|(_, established)| !established)
            {
                return malformed(
                    Some(machine.id),
                    "a byte transfer's source does not establish its primitive byte-domain qualifications",
                );
            }
            if !routed_domains.is_empty() && machine_mentions_routed(machine, &routed_domains) {
                routed_declared.push((slot, places));
            }
            if machine_has_qualified_whole_referent_window(machine) {
                restoration_slots.push(slot);
            }
        }
    }
    validate_routed_replacements_with_declared(rows, &routed_domains, routed_declared)?;
    validate_whole_referent_restorations(rows, &restoration_slots)?;
    operation_permissions::validate(permissions, rows, &[], &[], &[])?;
    validate_change_owners(module)
}

/// The module's routed domains and the domains each declaration requires.
/// Every replaced or lent place asks what its domains require, so the
/// requirement walk runs once per declaration instead of once per write.
/// All tables are empty when no domain declares establishment routes.
struct RoutedDomains<'m> {
    domains: &'m [StructuralDomainDeclaration],
    routed: std::sync::Arc<[bool]>, // By domain position: declares routes, or requires a domain that does.
    closure_ends: std::sync::Arc<[usize]>, // By domain position: where its row in `closure_ids` ends.
    closure_ids: std::sync::Arc<[StructuralDomainId]>, // Includes the declaring domain itself.
}

impl<'m> RoutedDomains<'m> {
    fn new(domains: &'m [StructuralDomainDeclaration]) -> Judged<Self> {
        if !domains
            .iter()
            .any(|domain| domain.establishment_routes.is_some())
        {
            return Ok(Self {
                domains,
                routed: std::sync::Arc::default(),
                closure_ends: std::sync::Arc::default(),
                closure_ids: std::sync::Arc::default(),
            });
        }
        if !domains.windows(2).all(|pair| pair[0].id < pair[1].id) {
            return malformed(None, "routed domains require distinct ordered declarations");
        }
        let closures = crate::ordered_work::map_in_order(
            domains.iter().collect(),
            || (),
            |(), domain| domain.required_domain_closure(domains),
        );
        let mut routed = Vec::with_capacity(domains.len());
        let mut closure_ends = Vec::with_capacity(domains.len());
        let mut closure_ids = Vec::new();
        for (domain, closure) in domains.iter().zip(closures) {
            match closure {
                Some(required) => {
                    routed.push(
                        required
                            .iter()
                            .any(|row| row.establishment_routes.is_some()),
                    );
                    closure_ids.extend(required.iter().map(|row| row.id));
                }
                // An opaque declaration exposes only its own membership.
                None if domain.required_memberships.is_none() => {
                    routed.push(domain.establishment_routes.is_some());
                    closure_ids.push(domain.id);
                }
                None => return malformed(None, "a routed domain has incomplete requirements"),
            }
            closure_ends.push(closure_ids.len());
        }
        Ok(Self {
            domains,
            routed: routed.into(),
            closure_ends: closure_ends.into(),
            closure_ids: closure_ids.into(),
        })
    }

    fn is_empty(&self) -> bool {
        self.routed.is_empty()
    }

    fn is_routed(&self, id: StructuralDomainId) -> bool {
        self.position(id)
            .is_some_and(|position| self.routed[position])
    }

    fn any_routed(
        &self,
        whole: &[StructuralDomainId],
        projected: &[terminal_psi::StructuralPathQualification],
    ) -> bool {
        whole.iter().any(|id| self.is_routed(*id))
            || projected.iter().any(|row| self.is_routed(row.domain))
    }

    fn position(&self, id: StructuralDomainId) -> Option<usize> {
        sorted_index_by_u64_id(self.domains, id.get(), |row| row.id.get())
    }

    /// The domains `id` requires, itself included. Empty for an ID
    /// with no declaration.
    fn closure(&self, id: StructuralDomainId) -> &[StructuralDomainId] {
        let Some(position) = self.position(id) else {
            return &[];
        };
        let start = match position.checked_sub(1) {
            Some(previous) => self.closure_ends[previous],
            None => 0,
        };
        &self.closure_ids[start..self.closure_ends[position]]
    }

    fn establishment_routes(
        &self,
        id: StructuralDomainId,
    ) -> Option<&'m [terminal_psi::StructuralEstablishmentRoute]> {
        self.domains[self.position(id)?]
            .establishment_routes
            .as_deref()
    }
}

fn machine_mentions_routed(machine: &TerminalMachine, routed: &RoutedDomains<'_>) -> bool {
    machine.structural_parameters.iter().any(|parameter| {
        routed.any_routed(
            &parameter.qualifications,
            &parameter.projected_qualifications,
        )
    }) || machine.block_structural_parameters().any(|parameter| {
        routed.any_routed(
            &parameter.qualifications,
            &parameter.projected_qualifications,
        )
    }) || machine.result.structural().is_some_and(|result| {
        routed.any_routed(&result.qualifications, &result.projected_qualifications)
    }) || machine.operations().any(|operation| {
        operation.result.structural().is_some_and(|result| {
            routed.any_routed(&result.qualifications, &result.projected_qualifications)
        })
    })
}

#[cfg(test)]
fn validate_routed_replacements(rows: &mut DescriptorRowSource<'_, '_>) -> Judged<()> {
    let module = rows.module();
    let routed_domains = RoutedDomains::new(&module.types.structural_domains)?;
    if routed_domains.is_empty() {
        return Ok(());
    }
    let mut prebuilt = Vec::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if machine_mentions_routed(machine, &routed_domains) {
            prebuilt.push((slot, Declared::new(machine)?));
        }
    }
    with_owned_wave_cursor(module, |cursor| {
        validate_routed_replacements_with_declared(cursor, &routed_domains, prebuilt)
    })
}

/// Reject whole-value replacements and weakened exclusive mutable loans that
/// drop a routed domain without restoring it or running inside an authorized
/// issuer route (`wiki/spec/language/domains.md#mutable-views`).
///
/// Field mutations inside an existing issued value keep the value's issuance
/// and are judged by `operation_permissions::validate` against `allow_writers`.
fn validate_routed_replacements_with_declared<'a>(
    rows: &mut BorrowedStorageWaveCursor<'_, 'a>,
    routed_domains: &RoutedDomains<'_>,
    prebuilt: Vec<(usize, Declared<'a>)>,
) -> Judged<()> {
    let module = rows.module();
    let domains = &module.types.structural_domains;
    if routed_domains.is_empty() || prebuilt.is_empty() {
        return Ok(());
    }
    const ROUTED_WAVE_MACHINES: usize = 256;
    let mut slot_to_index = vec![None; module.machines.len()];
    let mut routed_slots = Vec::with_capacity(prebuilt.len());
    let mut pending_declared: Vec<Option<(usize, Declared<'a>)>> =
        Vec::with_capacity(prebuilt.len());
    for (order_index, (slot, declared)) in prebuilt.into_iter().enumerate() {
        if slot < slot_to_index.len() {
            slot_to_index[slot] = Some(order_index);
            routed_slots.push(slot);
        }
        pending_declared.push(Some((slot, declared)));
    }
    let waves =
        crate::borrowed_storage::bottom_up_slot_waves(module, &routed_slots, ROUTED_WAVE_MACHINES);
    let multi_wave = waves.len() > 1;
    let mut earliest_error: Option<(usize, StructuralQualificationError)> = None;
    for wave_slots in waves {
        let type_index = rows.type_index();
        let mut wave_items: Vec<(usize, &TerminalMachine, DefaultRequirements<'_>)> =
            Vec::with_capacity(wave_slots.len());
        for &slot in &wave_slots {
            let Some(order_index) = slot_to_index[slot] else {
                continue;
            };
            let Some((machine_slot, declared)) = pending_declared[order_index].take() else {
                continue;
            };
            let machine = &module.machines[machine_slot];
            match DefaultRequirements::with_type_index_and_declared(
                type_index, domains, machine, declared,
            ) {
                Ok(required) => wave_items.push((order_index, machine, required)),
                Err(error) => {
                    earliest_error = Some(match earliest_error {
                        Some(previous) if previous.0 <= order_index => previous,
                        Some(_) | None => (order_index, error),
                    });
                }
            }
        }
        if !multi_wave && let Some((_, error)) = earliest_error {
            return Err(error);
        }
        let wave_roots: Vec<MachineId> = wave_items
            .iter()
            .filter(|(_, _, required)| required.needs_borrowed_storage())
            .map(|(_, machine, _)| machine.id)
            .collect();
        let analyses = rows
            .analyses()
            .map_err(|error| StructuralQualificationError {
                violation: None,
                machine: Some(error.machine()),
                detail: "a routed replacement has no complete borrowed-storage graph",
            })?;
        let graph = analyses
            .descriptor_closure_for_wave(
                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                wave_roots,
                &[],
            )
            .map_err(|error| StructuralQualificationError {
                violation: None,
                machine: Some(error.machine()),
                detail: "a routed replacement has no complete borrowed-storage graph",
            })?;
        // Every machine in the wave is checked; the first refusal in module order is reported.
        let results = crate::ordered_work::map_in_order(
            wave_items,
            || {
                analyses.analysis(
                    crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                    &graph,
                )
            },
            |references, (order_index, machine, required)| {
                let checked = check_machine_routed_replacements(
                    module,
                    machine,
                    &required,
                    routed_domains,
                    references,
                );
                references.release_storage_snapshots();
                (order_index, checked)
            },
        );
        for (order_index, outcome) in results {
            if let Err(error) = outcome {
                earliest_error = Some(match earliest_error {
                    Some(previous) if previous.0 <= order_index => previous,
                    Some(_) | None => (order_index, error),
                });
            }
        }
        drop(graph);
        if multi_wave
            && rows.analyses().is_ok_and(|analyses| {
                analyses.resident_descriptor_bytes()
                    > crate::module_analyses::WARM_DESCRIPTOR_ROW_BYTES
            })
        {
            rows.evict_descriptor_rows();
        }
    }
    if let Some((_, error)) = earliest_error {
        return Err(error);
    }
    Ok(())
}

fn check_machine_routed_replacements(
    module: &TerminalModule,
    machine: &TerminalMachine,
    required: &DefaultRequirements<'_>,
    routed_domains: &RoutedDomains<'_>,
    references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
) -> Judged<()> {
    for block in &machine.blocks {
        for (position, operation) in block.operations.iter().enumerate() {
            let position = u32::try_from(position).map_err(|_| StructuralQualificationError {
                violation: None,
                machine: Some(machine.id),
                detail: "a routed replacement position exceeds the descriptor graph",
            })?;
            if required
                .unauthorized_routed_replacement(
                    module,
                    routed_domains,
                    operation,
                    (block.id, position),
                    references,
                )?
                .is_some()
            {
                return Err(StructuralQualificationError {
                    machine: Some(machine.id),
                    detail: "this operation replaces or lends storage carrying a routed domain without restoring it or belonging to the domain's establishment routes",
                    violation: Some(QualificationViolation::Operation {
                        machine: machine.id,
                        operation: operation.id,
                    }),
                });
            }
        }
    }
    Ok(())
}

struct WholePlaceQualifications {
    whole: Box<[StructuralDomainId]>,
    projected: Box<[StructuralPathQualification]>,
    additional_whole: Box<[StructuralDomainId]>,
    additional_projected: Box<[StructuralPathQualification]>,
    established_whole: Box<[StructuralDomainId]>,
}

impl WholePlaceQualifications {
    fn empty() -> Self {
        Self {
            whole: Box::default(),
            projected: Box::default(),
            additional_whole: Box::default(),
            additional_projected: Box::default(),
            established_whole: Box::default(),
        }
    }

    fn is_empty(&self) -> bool {
        self.whole.is_empty()
            && self.projected.is_empty()
            && self.additional_whole.is_empty()
            && self.additional_projected.is_empty()
            && self.established_whole.is_empty()
    }

    fn all_whole(&self) -> impl Iterator<Item = StructuralDomainId> + '_ {
        self.whole
            .iter()
            .copied()
            .chain(self.additional_whole.iter().copied())
            .chain(self.established_whole.iter().copied())
    }

    fn all_projected(&self) -> impl Iterator<Item = &StructuralPathQualification> + '_ {
        self.projected
            .iter()
            .chain(self.additional_projected.iter())
    }

    fn beneath(&self, path: &[StructuralPathSegment]) -> Self {
        if path.is_empty() {
            return Self {
                whole: self.whole.clone(),
                projected: self.projected.clone(),
                additional_whole: self.additional_whole.clone(),
                additional_projected: self.additional_projected.clone(),
                established_whole: self.established_whole.clone(),
            };
        }
        let sort_domains = |mut list: Vec<StructuralDomainId>| -> Box<[StructuralDomainId]> {
            if list.len() > 1 {
                list.sort_unstable();
                list.dedup();
            }
            list.into_boxed_slice()
        };
        let sort_projected =
            |mut list: Vec<StructuralPathQualification>| -> Box<[StructuralPathQualification]> {
                if list.len() > 1 {
                    list.sort_unstable();
                    list.dedup();
                }
                list.into_boxed_slice()
            };
        let (whole, projected) =
            StructuralPathQualification::select(&self.whole, &self.projected, path);
        let (additional_whole, additional_projected) = StructuralPathQualification::select(
            &self.additional_whole,
            &self.additional_projected,
            path,
        );
        let (established_whole, _) =
            StructuralPathQualification::select(&self.established_whole, &[], path);
        Self {
            whole: sort_domains(whole),
            projected: sort_projected(projected),
            additional_whole: sort_domains(additional_whole),
            additional_projected: sort_projected(additional_projected),
            established_whole: sort_domains(established_whole),
        }
    }
}

fn machine_has_qualified_whole_referent_window(machine: &TerminalMachine) -> bool {
    if machine.blocks.is_empty() {
        return false;
    }
    let has_whole_referent_op = machine.operations().any(|operation| {
        if let OperationKind::StoreStructuralField { path, field, .. }
        | OperationKind::MoveStructuralField { path, field, .. } = &operation.kind
        {
            path.contains(&StructuralPathSegment::Referent)
                && !crate::structural_window_selects_child(path, *field)
        } else {
            false
        }
    });
    if !has_whole_referent_op {
        return false;
    }
    machine
        .structural_parameters
        .iter()
        .chain(machine.block_structural_parameters())
        .any(|parameter| {
            !parameter.qualifications.is_empty()
                || !parameter.projected_qualifications.is_empty()
                || !parameter.additional_input_qualifications.is_empty()
        })
        || machine.operations().any(|operation| {
            operation.result.structural().is_some_and(|result| {
                !result.qualifications.is_empty()
                    || !result.projected_qualifications.is_empty()
                    || !result.additional_input_qualifications.is_empty()
                    || !result.qualification_establishments.is_empty()
            })
        })
}

fn build_whole_place_qualifications(
    machine: &TerminalMachine,
) -> Vec<(PlaceId, StructuralTypeId, bool, WholePlaceQualifications)> {
    let split_additional = |additional: &[StructuralPathQualification]| {
        let mut whole = Vec::new();
        let mut projected = Vec::new();
        for qualification in additional {
            if qualification.path.is_empty() {
                whole.push(qualification.domain);
            } else {
                projected.push(qualification.clone());
            }
        }
        if whole.len() > 1 {
            whole.sort_unstable();
            whole.dedup();
        }
        if projected.len() > 1 {
            projected.sort_unstable();
            projected.dedup();
        }
        (whole.into_boxed_slice(), projected.into_boxed_slice())
    };
    let normalize = |whole: &[StructuralDomainId], projected: &[StructuralPathQualification]| {
        let memberships = Memberships::of(whole, projected);
        (
            memberships.whole.into_boxed_slice(),
            memberships.projected.into_boxed_slice(),
        )
    };
    let mut rows = Vec::new();
    for parameter in machine
        .structural_parameters
        .iter()
        .chain(machine.block_structural_parameters())
    {
        let (whole, projected) = normalize(
            &parameter.qualifications,
            &parameter.projected_qualifications,
        );
        let (additional_whole, additional_projected) =
            split_additional(&parameter.additional_input_qualifications);
        rows.push((
            parameter.place,
            parameter.structural_type,
            parameter.access == terminal_psi::StructuralAccess::Owned,
            WholePlaceQualifications {
                whole,
                projected,
                additional_whole,
                additional_projected,
                established_whole: Box::default(),
            },
        ));
    }
    for operation in machine.operations() {
        if let Some(result) = operation.result.structural() {
            let (whole, projected) =
                normalize(&result.qualifications, &result.projected_qualifications);
            let (additional_whole, additional_projected) =
                split_additional(&result.additional_input_qualifications);
            let mut established: Vec<StructuralDomainId> = result
                .qualification_establishments
                .iter()
                .map(|establishment| establishment.domain)
                .collect();
            if established.len() > 1 {
                established.sort_unstable();
                established.dedup();
            }
            rows.push((
                result.place,
                result.structural_type,
                true,
                WholePlaceQualifications {
                    whole,
                    projected,
                    additional_whole,
                    additional_projected,
                    established_whole: established.into_boxed_slice(),
                },
            ));
        }
    }
    if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.0) {
        rows.sort_unstable_by_key(|row| row.0);
    }
    rows
}

fn restoration_domain_implies(
    module: &TerminalModule,
    machine_id: MachineId,
    supplied_domain: StructuralDomainId,
    required_domain: StructuralDomainId,
) -> Judged<bool> {
    if supplied_domain == required_domain {
        return Ok(true);
    }
    let Some(declaration) = domain(module, supplied_domain) else {
        return malformed(
            Some(machine_id),
            "whole-referent restoration names an absent domain",
        );
    };
    if declaration.has_no_required_memberships() {
        return Ok(false);
    }
    let Some(closure) = declaration.required_domain_closure(&module.types.structural_domains)
    else {
        return malformed(
            Some(machine_id),
            "whole-referent restoration domain has incomplete prerequisites",
        );
    };
    Ok(closure
        .into_iter()
        .any(|member| member.id == required_domain))
}

fn restoration_domain_has_content_projection(
    module: &TerminalModule,
    machine_id: MachineId,
    domain_id: StructuralDomainId,
) -> Judged<bool> {
    let Some(declaration) = domain(module, domain_id) else {
        return malformed(
            Some(machine_id),
            "whole-referent restoration names an absent domain",
        );
    };
    if declaration.has_no_required_memberships() {
        return Ok(declaration.content_projection.is_some());
    }
    let Some(closure) = declaration.required_domain_closure(&module.types.structural_domains)
    else {
        return malformed(
            Some(machine_id),
            "whole-referent restoration domain has incomplete prerequisites",
        );
    };
    Ok(closure
        .into_iter()
        .any(|member| member.content_projection.is_some()))
}

fn restoration_domain_is_plain_predicate_only(
    module: &TerminalModule,
    machine_id: MachineId,
    domain_id: StructuralDomainId,
) -> Judged<bool> {
    let Some(declaration) = domain(module, domain_id) else {
        return malformed(
            Some(machine_id),
            "whole-referent restoration names an absent domain",
        );
    };
    let is_plain = |member: &StructuralDomainDeclaration| {
        member.content_projection.is_none()
            && member.establishment_routes.is_none()
            && !member
                .access_policy
                .as_ref()
                .is_some_and(|plan| plan.has_operation_rules())
    };
    if declaration.has_no_required_memberships() {
        return Ok(is_plain(declaration));
    }
    let Some(closure) = declaration.required_domain_closure(&module.types.structural_domains)
    else {
        return malformed(
            Some(machine_id),
            "whole-referent restoration domain has incomplete prerequisites",
        );
    };
    Ok(closure.into_iter().all(is_plain))
}

fn validate_whole_referent_restorations(
    rows: &mut BorrowedStorageWaveCursor<'_, '_>,
    restoration_slots: &[usize],
) -> Judged<()> {
    if restoration_slots.is_empty() {
        return Ok(());
    }
    let module = rows.module();
    let wave_roots: Vec<MachineId> = restoration_slots
        .iter()
        .map(|&slot| module.machines[slot].id)
        .collect();
    let analyses = rows
        .analyses()
        .map_err(|error| StructuralQualificationError {
            violation: None,
            machine: Some(error.machine()),
            detail: "whole-referent restoration has no complete borrowed-storage graph",
        })?;
    let graph = analyses
        .descriptor_closure_for_wave(
            crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
            wave_roots,
            &[],
        )
        .map_err(|error| StructuralQualificationError {
            violation: None,
            machine: Some(error.machine()),
            detail: "whole-referent restoration has no complete borrowed-storage graph",
        })?;
    let mut references = analyses.analysis(
        crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
        &graph,
    );
    for &slot in restoration_slots {
        let machine = &module.machines[slot];
        check_machine_whole_referent_restorations(module, machine, &mut references)?;
        references.release_storage_snapshots();
    }
    Ok(())
}

fn check_machine_whole_referent_restorations(
    module: &TerminalModule,
    machine: &TerminalMachine,
    references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
) -> Judged<()> {
    use crate::descriptor_results::DescriptorCallOrigin;
    let table = build_whole_place_qualifications(machine);
    let lookup = |place: PlaceId| {
        sorted_index_by_u64_id(&table, place.get(), |row| row.0.get()).map(|slot| &table[slot])
    };
    let whole_satisfies = |supplied: &WholePlaceQualifications, required: StructuralDomainId| {
        for candidate in supplied.all_whole() {
            if restoration_domain_implies(module, machine.id, candidate, required)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    let projected_satisfies = |supplied: &WholePlaceQualifications,
                               required_path: &[StructuralPathSegment],
                               required: StructuralDomainId| {
        if required_path.is_empty() {
            return whole_satisfies(supplied, required);
        }
        for row in supplied.all_projected() {
            let covers = row.path.as_ref() == required_path
                || StructuralPathQualification::selected_suffix(&row.path, required_path)
                    == Some(&[]);
            if covers && restoration_domain_implies(module, machine.id, row.domain, required)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    let machine_erases_from_reference = |domain_id: StructuralDomainId| {
        module
            .types
            .structural_qualification_changes
            .iter()
            .filter(|change| change.machine == machine.id)
            .any(|change| {
                let source_has = lookup(change.source).is_some_and(|row| {
                    row.3.projected.iter().any(|qual| {
                        qual.path.as_ref() == [StructuralPathSegment::Referent]
                            && qual.domain == domain_id
                    })
                });
                let dest_has = lookup(change.destination).is_some_and(|row| {
                    row.3.projected.iter().any(|qual| {
                        qual.path.as_ref() == [StructuralPathSegment::Referent]
                            && qual.domain == domain_id
                    })
                });
                source_has && !dest_has
            })
    };
    let op_violation = |operation_id: OperationId, detail: &'static str| {
        Err(StructuralQualificationError {
            machine: Some(machine.id),
            detail,
            violation: Some(QualificationViolation::Operation {
                machine: machine.id,
                operation: operation_id,
            }),
        })
    };

    for block in &machine.blocks {
        for (position, operation) in block.operations.iter().enumerate() {
            let position = u32::try_from(position).map_err(|_| StructuralQualificationError {
                violation: None,
                machine: Some(machine.id),
                detail: "whole-referent restoration position exceeds the descriptor graph",
            })?;
            if let OperationKind::MoveStructuralField {
                source,
                path,
                field,
            } = &operation.kind
                && path.contains(&StructuralPathSegment::Referent)
                && !crate::structural_window_selects_child(path, *field)
            {
                let Some((_, source_type, _, _)) = lookup(*source) else {
                    continue;
                };
                let Some(location) =
                    references
                        .type_index()
                        .descriptor_location(*source, *source_type, path, None)
                else {
                    continue;
                };
                let Ok(Some(origins)) =
                    references.observed_storage_family(machine, (block.id, position), &location)
                else {
                    continue;
                };
                let extracted_quals = operation
                    .result
                    .structural()
                    .and_then(|result| lookup(result.place))
                    .map(|row| &row.3);
                for origin in origins {
                    let DescriptorCallOrigin::Argument {
                        source: home,
                        projection,
                    } = origin
                    else {
                        continue;
                    };
                    let Some((_, _, owned, home_quals)) = lookup(home) else {
                        continue;
                    };
                    if !*owned || home_quals.is_empty() {
                        continue;
                    }
                    let Some(backing_path) = projection.captured_storage_path() else {
                        continue;
                    };
                    let required = home_quals.beneath(&backing_path);
                    let empty_quals = WholePlaceQualifications::empty();
                    let supplied = extracted_quals.unwrap_or(&empty_quals);
                    for domain_id in required.all_whole() {
                        if restoration_domain_has_content_projection(module, machine.id, domain_id)?
                            && !whole_satisfies(supplied, domain_id)?
                        {
                            return op_violation(
                                operation.id,
                                "whole-referent extraction cannot drop a conserved content projection",
                            );
                        }
                    }
                    for row in required.all_projected() {
                        if restoration_domain_has_content_projection(
                            module, machine.id, row.domain,
                        )? && !projected_satisfies(supplied, &row.path, row.domain)?
                        {
                            return op_violation(
                                operation.id,
                                "whole-referent extraction cannot drop a conserved content projection",
                            );
                        }
                    }
                }
            } else if let OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                value,
                ..
            } = &operation.kind
                && path.contains(&StructuralPathSegment::Referent)
                && !crate::structural_window_selects_child(path, *field)
            {
                let Some((_, destination_type, _, _)) = lookup(*destination) else {
                    continue;
                };
                let Some(location) = references.type_index().descriptor_location(
                    *destination,
                    *destination_type,
                    path,
                    None,
                ) else {
                    continue;
                };
                let Ok(Some(origins)) =
                    references.observed_storage_family(machine, (block.id, position), &location)
                else {
                    continue;
                };
                let delivered = lookup(value.place)
                    .map(|row| row.3.beneath(&value.path))
                    .unwrap_or_else(WholePlaceQualifications::empty);
                for origin in origins {
                    let DescriptorCallOrigin::Argument {
                        source: home,
                        projection,
                    } = origin
                    else {
                        continue;
                    };
                    let Some((_, _, owned, home_quals)) = lookup(home) else {
                        continue;
                    };
                    if !*owned || home_quals.is_empty() {
                        continue;
                    }
                    let Some(backing_path) = projection.captured_storage_path() else {
                        continue;
                    };
                    let required = home_quals.beneath(&backing_path);
                    for &domain_id in &required.whole {
                        if whole_satisfies(&delivered, domain_id)? {
                            continue;
                        }
                        if backing_path.is_empty()
                            && restoration_domain_is_plain_predicate_only(
                                module, machine.id, domain_id,
                            )?
                            && machine_erases_from_reference(domain_id)
                        {
                            continue;
                        }
                        let detail = if restoration_domain_has_content_projection(
                            module, machine.id, domain_id,
                        )? {
                            "whole-referent restoration does not re-establish the owned home's conserved content projection"
                        } else {
                            "whole-referent restoration does not re-establish the owned home's required domain qualification"
                        };
                        return op_violation(operation.id, detail);
                    }
                    for &domain_id in &required.established_whole {
                        if whole_satisfies(&delivered, domain_id)? {
                            continue;
                        }
                        let detail = if restoration_domain_has_content_projection(
                            module, machine.id, domain_id,
                        )? {
                            "whole-referent restoration does not re-establish the owned home's conserved content projection"
                        } else {
                            "whole-referent restoration does not re-establish the owned home's qualification establishment"
                        };
                        return op_violation(operation.id, detail);
                    }
                    for &domain_id in &required.additional_whole {
                        if whole_satisfies(&delivered, domain_id)? {
                            continue;
                        }
                        let detail = if restoration_domain_has_content_projection(
                            module, machine.id, domain_id,
                        )? {
                            "whole-referent restoration does not re-establish the owned home's conserved content projection"
                        } else {
                            "whole-referent restoration does not re-establish the owned home's additional input qualification"
                        };
                        return op_violation(operation.id, detail);
                    }
                    for row in &required.projected {
                        if projected_satisfies(&delivered, &row.path, row.domain)? {
                            continue;
                        }
                        let detail = if restoration_domain_has_content_projection(
                            module, machine.id, row.domain,
                        )? {
                            "whole-referent restoration does not re-establish the owned home's conserved content projection"
                        } else {
                            "whole-referent restoration does not re-establish the owned home's projected qualification"
                        };
                        return op_violation(operation.id, detail);
                    }
                    for row in &required.additional_projected {
                        if projected_satisfies(&delivered, &row.path, row.domain)? {
                            continue;
                        }
                        let detail = if restoration_domain_has_content_projection(
                            module, machine.id, row.domain,
                        )? {
                            "whole-referent restoration does not re-establish the owned home's conserved content projection"
                        } else {
                            "whole-referent restoration does not re-establish the owned home's additional input qualification"
                        };
                        return op_violation(operation.id, detail);
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod default_requirement_tests;

#[test]
fn localized_declarations_expand_for_routed_and_permission_roots() {
    use default_requirement_tests::{domain, machine, types};
    let mut changed = machine();
    let mut untouched = machine();
    untouched.id = MachineId::new(2).unwrap();
    // A duplicate acts as a sentinel for whether the unchanged inventory ran.
    let duplicate = untouched.structural_parameters[0].clone();
    untouched.contract.structural_parameters.push(duplicate);
    let mut module = TerminalModule::for_entry(changed.id);
    module.types.structural_types = types(8);
    let mut routed = domain(changed.structural_parameters[0].structural_type);
    routed.establishment_routes = Some(Vec::new());
    let qualification = routed.id;
    module.types.structural_domains.push(routed);
    module.machines.push(changed.clone());
    module.machines.push(untouched);
    let check = |module: &TerminalModule, mask: &[bool]| {
        with_owned_wave_cursor(module, |rows| {
            validate_shape_from_facts_all(
                rows,
                MembershipFactsInput::Borrowed(&crate::membership_facts::MembershipFacts::default()),
                &[],
                &[],
                &[],
                &[],
                Some(mask),
            )
        })
    };
    let mask = &[true, false];
    assert_eq!(check(&module, mask), Ok(()));
    assert!(check(&module, &[true]).is_err());
    changed.contract.structural_parameters[0].qualifications = vec![qualification].into();
    module.machines[0] = changed.clone();
    let expanded = check(&module, mask).unwrap_err();
    assert!(
        expanded
            .iter()
            .any(|error| error.machine == Some(module.machines[1].id))
    );
    // An unknown domain must be treated as governed on a concrete body.
    changed.contract.structural_parameters[0].qualifications =
        vec![StructuralDomainId::new(99).unwrap()].into();
    changed.blocks.push(terminal_psi::Block {
        id: changed.entry,
        parameters: Default::default(),
        erased_scalar_formals: Default::default(),
        erased_proof_formals: Default::default(),
        structural_parameters: Default::default(),
        assembly_exit: None,
        operations: Default::default(),
        terminator: terminal_psi::Terminator::Jump {
            edge: EdgeId::new(1).unwrap(),
            target: changed.entry,
            arguments: Default::default(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: Default::default(),
            cleanup_actions: Default::default(),
        },
    });
    module.machines[0] = changed;
    let governed = check(&module, mask).unwrap_err();
    assert!(
        governed
            .iter()
            .any(|error| error.machine == Some(module.machines[1].id))
    );
}
