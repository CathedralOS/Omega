// We define Stage 05's machine `Signature`, operational ceilings, borrowed-formal metadata, ranking clauses, and read-only `Signatures` lookup view.

use super::{
    Ceiling, ContentEquation, CrashCeiling, DomainInstance, Expression, Regions, ValueType,
};
use arena::IdTable;
use semantic_vocabulary::{
    BoundaryMachineId, CrashCause, MachineId, PlaceId, Proposition, TargetMachineCallable, ValueId,
};
use terminal_psi::CrashRouteBucket;

/// Private machines infer omitted `may` ceilings. Public interfaces default omitted
/// ceilings to false; an explicit false stays explicit.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OperationalCeilings {
    pub suspension: Option<bool>,
    pub blocking: Option<bool>,
    pub must_suspend: bool,
    pub must_block: bool,
    pub must_crash: bool,
}

impl OperationalCeilings {
    pub(crate) fn published(self, contributes: [bool; 2]) -> [bool; 2] {
        [
            self.suspension.unwrap_or(contributes[0]),
            self.blocking.unwrap_or(contributes[1]),
        ]
    }
}

/// Written domain-membership promise, separate from the subject's declared type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeMembership {
    pub subject: RuntimeMembershipSubject,
    pub domain: DomainInstance,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RuntimeMembershipSubject {
    Scalar(semantic_vocabulary::ScalarTerm),
    Structural {
        root: semantic_vocabulary::PlaceId,
        path: std::sync::Arc<[semantic_vocabulary::CanonicalStructuralPathSegment]>,
        version: semantic_vocabulary::ContentPlaceVersion,
        carrier: semantic_vocabulary::StructuralTypeId,
    },
}

/// Yields all guard predicates across `routes` (unconditional routes have none).
pub(crate) fn route_predicates(routes: &[CrashRouteBucket]) -> impl Iterator<Item = &Proposition> {
    routes
        .iter()
        .flat_map(|bucket| &bucket.alternatives)
        .filter_map(|guard| match guard {
            terminal_psi::CrashRouteGuard::Predicate(term) => Some(term.proposition()),
            terminal_psi::CrashRouteGuard::Truth => None,
        })
}

/// Published machine signature used by lowering and callers.
#[derive(Debug, Clone, PartialEq)]
pub struct Signature {
    /// Independent suspension and worker-blocking bounds.
    pub operational: OperationalCeilings,
    /// Formal types in parameter order. Lowering numbers scalar formals first: the `k`-th
    /// scalar formal (0-based, skipping records) gets value ID `k + 1` for clause references.
    /// Record formals are root places and have no value ID.
    pub parameters: std::sync::Arc<[ValueType]>,
    /// Strictly increasing indices of `[erased]` formals in `parameters`.
    /// Per `wiki/spec/proofs/contracts.md`, erased formals exist only for checking and
    /// clauses, contributing no runtime storage, reads, or cleanup. `formal_values` assigns
    /// their IDs after the result pseudo-value; calls pass a term without evaluating it.
    pub erased: std::sync::Arc<[usize]>,
    /// Strictly increasing `@T` / `@mutable T` formals; `parameters` holds each referent type.
    /// Borrowed formals are always structural places referring to the caller's original
    /// storage, never copied snapshots (`wiki/spec/language/ownership.md`).
    pub borrowed: std::sync::Arc<[Borrowed]>,
    /// Return type (`None` for Unit). Scalar results get the value ID right after scalar
    /// formals (used by `ensures` for `result`); record results use the result place.
    pub result: Option<ValueType>,
    /// Domain facts callers must supply for these inputs without altering their declared types.
    pub membership_requires: std::sync::Arc<[RuntimeMembership]>,
    /// Domain facts promised about the normal result, separate from its declared type.
    pub membership_ensures: std::sync::Arc<[RuntimeMembership]>,
    /// Progress-profile subjects authored as `requires x in Profile`. They
    /// condition the termination promise and are not entry preconditions
    /// (termination.md, "Opaque progress profiles").
    pub termination_premises: std::sync::Arc<[RuntimeMembership]>,
    /// Normal-return equations whose source domains still need module projection IDs.
    pub content_ensures: std::sync::Arc<[ContentEquation]>,
    /// Entry `requires` clauses in Terminal Psi canonical order (matching `CallRequirement`).
    /// Record formal projections (e.g. `p.first`) name the `k`-th record formal as place
    /// `k + 1` and refer to its entry contents.
    pub requires: std::sync::Arc<[Proposition]>,
    /// Normal-return `ensures` clauses over formals and `result`, in source order.
    pub ensures: std::sync::Arc<[Proposition]>,
    pub crashes: CrashCeiling,
    /// Declared or inferred service-reach ceiling.
    pub reaches: Ceiling,
    /// Declared or inferred synchronous-invocation (`invokes`) ceiling.
    pub invokes: Ceiling,
    pub termination: Termination,
    /// Private decreasing measure for the body; public signatures cannot override or expose it.
    pub ranking: Option<Ranking>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Ranking {
    pub measures: std::sync::Arc<[Expression]>,
    /// `IncreasingTo` compares each fixed bound at both ends of a recursive call.
    pub fixed_bounds: std::sync::Arc<[Expression]>,
    pub range: Option<std::sync::Arc<RankRange>>,
}

impl Ranking {
    pub fn without_range(measures: Vec<Expression>) -> Self {
        Self {
            measures: std::sync::Arc::from(measures),
            fixed_bounds: std::sync::Arc::from([]),
            range: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct RankRange {
    pub lower: Expression,
    pub upper: Expression,
    pub upper_inclusive: bool,
}

/// Read-only view across machine and boundary signatures. Looking up a boundary
/// signature does not create a body or select a provider.
#[derive(Clone, Copy)]
pub(crate) struct Signatures<'a> {
    pub theorems: &'a [terminal_psi::TheoremParameter],
    pub machines: &'a IdTable<MachineId, Signature>,
    pub declarations:
        &'a IdTable<semantic_vocabulary::ContractId, crate::read::DeclarationContract>,
    pub declaration_aliases:
        Option<&'a IdTable<semantic_vocabulary::ContractId, semantic_vocabulary::ContractId>>,
    pub binder_crash_relaxations: Option<&'a IdTable<MachineId, [bool; 2]>>,
    pub boundaries: &'a crate::declare::boundaries::BoundaryNamespace,
}

impl<'a> Signatures<'a> {
    /// Filters crash routes on a specialized callback: drops a binder-dependent cause
    /// when the specialized body cannot reach it.
    pub fn relax_crash_routes(
        self,
        machine: MachineId,
        routes: &[CrashRouteBucket],
        reached_cause: impl Fn(CrashCause) -> bool,
    ) -> Vec<CrashRouteBucket> {
        if routes.is_empty() || self.binder_crash_relaxations.is_none() {
            return routes.to_vec();
        }
        self.retained_crash_routes(machine, routes, reached_cause)
            .cloned()
            .collect()
    }

    /// Outcome propagation reads only the cause of each retained route.
    /// Lowering and final publication also need the owned guards.
    pub(super) fn retained_crash_routes(
        self,
        machine: MachineId,
        routes: &[CrashRouteBucket],
        reached_cause: impl Fn(CrashCause) -> bool,
    ) -> impl Iterator<Item = &CrashRouteBucket> {
        let [relax_trap, relax_abort] = self
            .binder_crash_relaxations
            .and_then(|table| table.get(machine))
            .copied()
            .unwrap_or_default();
        routes.iter().filter(move |bucket| {
            let relaxed = match bucket.cause {
                CrashCause::Trap => relax_trap,
                CrashCause::Abort => relax_abort,
            };
            !relaxed || reached_cause(bucket.cause)
        })
    }

    pub fn canonical_contract(
        self,
        required: Option<semantic_vocabulary::ContractId>,
        caller: MachineId,
    ) -> terminal_check_tables::Checked<Option<semantic_vocabulary::ContractId>> {
        match (required, self.declaration_aliases) {
            (None, _) => Ok(None),
            (Some(required), None) => Ok(Some(required)),
            (Some(required), Some(aliases)) => terminal_check_tables::row(
                aliases,
                required,
                caller,
                terminal_check_tables::Construct::Machine,
            )
            .copied()
            .map(Some),
        }
    }

    pub fn invocation(
        self,
        callable: TargetMachineCallable,
        required: Option<semantic_vocabulary::ContractId>,
        caller: MachineId,
    ) -> terminal_check_tables::Checked<&'a Signature> {
        match required {
            None => self.get(callable, caller),
            Some(required) => terminal_check_tables::row(
                self.declarations,
                required,
                caller,
                terminal_check_tables::Construct::Machine,
            )
            .map(|contract| &contract.signature),
        }
    }

    /// Returns the declared completion kind of a boundary requirement.
    pub fn completion(
        self,
        boundary: BoundaryMachineId,
        caller: MachineId,
    ) -> terminal_check_tables::Checked<semantic_vocabulary::BoundaryCompletion> {
        self.boundaries
            .completion(boundary)
            .ok_or_else(|| terminal_check_tables::Refusal {
                reason: terminal_check_tables::RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(
                    caller,
                    terminal_check_tables::Construct::Machine,
                ),
                source_span: None,
                detail: Box::from("boundary has no retained completion contract"),
                obligation: None,
            })
    }

    pub fn get(
        self,
        callable: TargetMachineCallable,
        caller: MachineId,
    ) -> terminal_check_tables::Checked<&'a Signature> {
        match callable {
            TargetMachineCallable::Machine(machine) => terminal_check_tables::row(
                self.machines,
                machine,
                caller,
                terminal_check_tables::Construct::Machine,
            ),
            TargetMachineCallable::Boundary(boundary) => self
                .boundaries
                .signature(boundary)
                .ok_or_else(|| terminal_check_tables::Refusal {
                    reason: terminal_check_tables::RefusalReason::ForeignIdentity,
                    site: terminal_check_tables::RefusalSite::Machine(
                        caller,
                        terminal_check_tables::Construct::Machine,
                    ),
                    source_span: None,
                    detail: Box::from("boundary has no exact retained signature"),
                    obligation: None,
                }),
        }
    }
}

/// Distinguishes slice references (borrowing array backing) from value references
/// (borrowing a stored value, even if it contains a descriptor).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BorrowedReferent {
    Value,
    Slice,
}

/// Metadata for one formal passed by reference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Borrowed {
    /// Scalar observations of a shared proof-only reference, in declaration order.
    /// The primitive referent itself has no field selector.
    pub proof_fields: std::sync::Arc<
        [(
            Option<semantic_vocabulary::StructuralFieldId>,
            semantic_vocabulary::ScalarType,
        )],
    >,
    /// Index of this formal in `Signature::parameters`.
    pub position: usize,
    /// `Shared` (`@T`) or `Mutable` (`@mutable T`); the reader refuses `@write T`.
    pub access: language_core::ReferenceAccess,
    /// Written referent kind before slice references become descriptor types.
    pub referent: BorrowedReferent,
    /// Outer loan region, kept separate from regions inside the referent.
    pub regions: Regions,
    /// Rendered type name for scalar referents (Terminal Psi interns primitive place
    /// types like `Statement::Declare`); `None` for records, which use `RecordType`.
    pub home: Option<std::sync::Arc<str>>,
}

/// Termination declaration from the machine header (`wiki/spec/language/termination.md`):
/// bare `terminates` promises termination; `terminates by` supplies a proof measure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Termination {
    /// No clause: private acyclic bodies derive `Terminates`; productive cycles need no rank.
    Silent,
    /// Header promises termination without naming a ranking measure.
    Promised,
}

impl Signature {
    /// Placeholder row before reading a signature (`read::machine::reserve_row`).
    pub(crate) fn unread() -> Self {
        Self {
            operational: Default::default(),
            parameters: std::sync::Arc::from([]),
            erased: std::sync::Arc::from([]),
            borrowed: std::sync::Arc::from([]),
            result: None,
            membership_requires: std::sync::Arc::from([]),
            membership_ensures: std::sync::Arc::from([]),
            termination_premises: std::sync::Arc::from([]),
            content_ensures: std::sync::Arc::from([]),
            requires: std::sync::Arc::from([]),
            ensures: std::sync::Arc::from([]),
            crashes: CrashCeiling::Inferred,
            reaches: Ceiling::Inferred,
            invokes: Ceiling::Inferred,
            termination: Termination::Silent,
            ranking: None,
        }
    }

    pub(crate) fn has_structural_guarantees(&self) -> bool {
        !self.membership_ensures.is_empty() || !self.content_ensures.is_empty()
    }

    /// Returns explicitly declared crash routes, or `None` when inferred.
    pub fn declared_crash_routes(&self) -> Option<&[CrashRouteBucket]> {
        match &self.crashes {
            CrashCeiling::DeclaredNone => Some(&[]),
            CrashCeiling::Authored(routes) => Some(routes),
            CrashCeiling::Inferred => None,
        }
    }

    /// Yields clauses that read formal storage: `requires`, `ensures`, and declared
    /// crash guards (which read formal storage at entry and call sites like `requires`).
    pub(crate) fn observing_clauses(&self) -> impl Iterator<Item = &Proposition> {
        self.requires
            .iter()
            .chain(self.ensures.iter())
            .chain(route_predicates(
                self.declared_crash_routes().unwrap_or(&[]),
            ))
    }

    pub fn is_erased(&self, position: usize) -> bool {
        !self.erased.is_empty() && self.erased.binary_search(&position).is_ok()
    }

    // The sorted positions form a subset of the source parameters. Reject an
    // impossible extent before using either direction of the mapping.
    fn runtime_parameter_count(&self) -> Option<usize> {
        let count = self.parameters.len();
        if self.erased.last().is_some_and(|&last| last >= count) {
            return None;
        }
        count.checked_sub(self.erased.len())
    }

    pub(crate) fn runtime_parameter_position(&self, source: usize) -> Option<usize> {
        self.parameters.get(source)?;
        if self.erased.is_empty() {
            return Some(source);
        }
        self.runtime_parameter_count()?;
        let erased_before = self.erased.binary_search(&source).err()?;
        source.checked_sub(erased_before)
    }

    #[cfg(test)]
    pub(crate) fn source_parameter_position(&self, runtime: usize) -> Option<usize> {
        if runtime >= self.runtime_parameter_count()? {
            return None;
        }
        // erased[i] - i is the number of runtime parameters before erased[i].
        // Consecutive erasures share that rank, so skip the entire equal run.
        let mut first = 0;
        let mut end = self.erased.len();
        while first < end {
            let middle = first + (end - first) / 2;
            if self.erased[middle].checked_sub(middle)? <= runtime {
                first = middle + 1;
            } else {
                end = middle;
            }
        }
        Some(runtime + first)
    }

    /// Returns borrow metadata if the formal at `position` is passed by reference.
    pub fn borrowed(&self, position: usize) -> Option<&Borrowed> {
        if self.borrowed.is_empty() {
            return None;
        }
        self.borrowed
            .binary_search_by_key(&position, |borrowed| borrowed.position)
            .ok()
            .and_then(|found| self.borrowed.get(found))
    }

    /// Returns true if the formal at `position` is a structural place (record or borrowed).
    /// The `k`-th such formal (0-based) gets place ID `k + 1` in clauses.
    pub fn is_place(&self, position: usize) -> bool {
        self.parameters.get(position).is_some_and(|ty| {
            formal_is_place(
                *ty,
                self.borrowed(position).is_some(),
                self.is_erased(position),
            )
        })
    }

    /// Returns the structural result place ID, numbered after all structural inputs.
    pub fn structural_result_place(&self) -> Option<PlaceId> {
        if !matches!(self.result, Some(ValueType::Record(..))) {
            return None;
        }
        self.runtime_parameter_count()?;
        if self
            .borrowed
            .last()
            .is_some_and(|borrow| borrow.position >= self.parameters.len())
        {
            return None;
        }
        let inputs = formal_descriptors(
            parameters_with_erasure(&self.parameters, &self.erased),
            &self.borrowed,
        )
        .filter(|formal| {
            formal_is_place(
                formal.value_type,
                formal.borrowed_width.is_some(),
                formal.erased,
            )
        })
        .count();
        PlaceId::new(u64::try_from(inputs).ok()?.checked_add(1)?)
    }

    /// Returns each formal's value ID (`None` for places). See `formal_values`.
    pub fn formal_values(&self) -> Vec<Option<ValueId>> {
        formal_reference_values(
            parameters_with_erasure(&self.parameters, &self.erased),
            &self.borrowed,
            self.result,
        )
    }
}

// Both metadata slices are ordered by source position. Walk each alongside
// the parameters rather than searching it again for every formal.
fn parameters_with_erasure(
    parameters: &[ValueType],
    erased: &[usize],
) -> impl Iterator<Item = (ValueType, bool)> + Clone {
    let mut erased = erased.iter().copied().peekable();
    parameters
        .iter()
        .copied()
        .enumerate()
        .map(move |(position, value_type)| {
            let is_erased = erased.next_if_eq(&position).is_some();
            (value_type, is_erased)
        })
}

#[derive(Clone, Copy)]
struct FormalDescriptor {
    value_type: ValueType,
    erased: bool,
    // A borrow with no proof fields still occupies a checker position.
    borrowed_width: Option<usize>,
}

fn formal_descriptors(
    parameters: impl Iterator<Item = (ValueType, bool)> + Clone,
    borrowed: &[Borrowed],
) -> impl Iterator<Item = FormalDescriptor> + Clone {
    let mut references = borrowed.iter().peekable();
    parameters
        .enumerate()
        .map(move |(position, (value_type, erased))| {
            let borrowed_width = references
                .next_if(|reference| reference.position == position)
                .map(|reference| reference.proof_fields.len());
            FormalDescriptor {
                value_type,
                erased,
                borrowed_width,
            }
        })
}

/// A shared erased reference denotes proof scalars instead of a place.
pub(crate) fn formal_is_place(value_type: ValueType, borrowed: bool, erased: bool) -> bool {
    !erased && (borrowed || matches!(value_type, ValueType::Record(..)))
}

/// The checker numbers every scalar observation of an erased reference as a
/// separate formal. A by-value aggregate proof has its own proof position
/// and occupies no position among the checker's scalar and place inputs.
pub(crate) fn formal_positions(
    parameters: &[ValueType],
    erased: &[usize],
    borrowed: &[Borrowed],
) -> impl Iterator<Item = std::ops::Range<usize>> {
    let mut next = 0;
    formal_descriptors(parameters_with_erasure(parameters, erased), borrowed).map(move |formal| {
        let width = match formal.borrowed_width {
            Some(observations) => observations.max(1),
            None if formal.erased && matches!(formal.value_type, ValueType::Record(..)) => 0,
            None => 1,
        };
        let first = next;
        next += width;
        first..next
    })
}

pub(crate) fn formal_reference_values(
    parameters: impl Iterator<Item = (ValueType, bool)> + Clone,
    borrowed: &[Borrowed],
    result: Option<ValueType>,
) -> Vec<Option<ValueId>> {
    terminal_check_tables::contracts::formal_value_columns(
        formal_descriptors(parameters, borrowed).map(|formal| {
            terminal_check_tables::contracts::FormalScalars::new(
                formal.value_type.declared().is_some(),
                formal.erased,
                formal.borrowed_width,
            )
        }),
        result.and_then(ValueType::declared).is_some(),
    )
}

/// Effect ceiling axes a machine header can bound.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Axis {
    /// `reaches`: boundary services a machine's calls may reach.
    Reach,
    /// `invokes`: synchronous callbacks/entries reachable before return. Bodyless
    /// requirements omitting this clause default to empty `Authored`, never open (`effects.md`).
    Entries,
}

impl Axis {
    pub const ALL: [Axis; 2] = [Axis::Reach, Axis::Entries];
}

impl Signature {
    pub fn ceiling(&self, axis: Axis) -> &Ceiling {
        match axis {
            Axis::Reach => &self.reaches,
            Axis::Entries => &self.invokes,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runtime_positions_skip_leading_consecutive_and_trailing_erased_formals() {
        let mut signature = Signature::unread();
        signature.parameters = std::sync::Arc::from(
            [ValueType::plain(semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )); 6],
        );
        signature.erased = std::sync::Arc::from([0, 2, 3, 5]);
        for (runtime, source) in [1, 4].into_iter().enumerate() {
            assert_eq!(signature.source_parameter_position(runtime), Some(source));
            assert_eq!(signature.runtime_parameter_position(source), Some(runtime));
        }
        assert_eq!(signature.source_parameter_position(2), None);
        assert_eq!(signature.source_parameter_position(usize::MAX), None);
        assert_eq!(signature.runtime_parameter_position(3), None);
        assert_eq!(signature.runtime_parameter_position(6), None);
    }

    #[test]
    fn parameter_positions_require_a_complete_erasure_map() {
        let mut signature = Signature::unread();
        signature.parameters = std::sync::Arc::from(
            [ValueType::plain(semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )); 4],
        );
        signature.result = Some(ValueType::record(
            semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
        ));
        for mask in 0..16 {
            signature.erased = (0..4)
                .filter(|position| mask & (1 << position) != 0)
                .collect();
            let mut runtime = 0;
            for source in 0..4 {
                if mask & (1 << source) != 0 {
                    assert_eq!(signature.runtime_parameter_position(source), None);
                } else {
                    assert_eq!(signature.runtime_parameter_position(source), Some(runtime));
                    assert_eq!(signature.source_parameter_position(runtime), Some(source));
                    runtime += 1;
                }
            }
            assert_eq!(signature.source_parameter_position(runtime), None);
        }
        signature.erased = std::sync::Arc::from([1, 4]);
        assert_eq!(signature.runtime_parameter_position(0), None);
        assert_eq!(signature.source_parameter_position(0), None);
        assert_eq!(signature.structural_result_place(), None);
    }

    #[test]
    fn formal_positions_and_values_keep_separate_proof_and_runtime_ranges() {
        use semantic_vocabulary::{ScalarType, StructuralTypeId};
        let scalar = ValueType::plain(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ));
        let record = ValueType::record(StructuralTypeId::new(1).unwrap());
        let reference = |position, width| Borrowed {
            position,
            proof_fields: std::sync::Arc::from(vec![
                (
                    None,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                );
                width
            ]),
            access: language_core::ReferenceAccess::Shared,
            referent: BorrowedReferent::Value,
            regions: Regions::NONE,
            home: None,
        };
        let mut signature = Signature::unread();
        signature.parameters =
            std::sync::Arc::from([record, scalar, record, scalar, record, scalar]);
        signature.erased = std::sync::Arc::from([0, 2, 3, 4]);
        signature.borrowed =
            std::sync::Arc::from([reference(0, 65537), reference(2, 2), reference(5, 0)]);
        signature.result = Some(scalar);
        let positions = formal_positions(
            &signature.parameters,
            &signature.erased,
            &signature.borrowed,
        );
        assert!(positions.eq([
            0..65537,
            65537..65538,
            65538..65540,
            65540..65541,
            65541..65541,
            65541..65542
        ]));
        assert_eq!(
            signature.formal_values(),
            [3, 1, 65540, 65542, 0, 0].map(ValueId::new)
        );
        signature.result = Some(record);
        assert_eq!(signature.structural_result_place(), PlaceId::new(2));
        assert_eq!(
            signature.formal_values(),
            [2, 1, 65539, 65541, 0, 0].map(ValueId::new)
        );
    }

    #[test]
    fn callers_and_published_routes_apply_the_same_binder_relaxation() {
        let mut relaxations = IdTable::default();
        let machine = relaxations.push([true, false]);
        let signatures = Signatures {
            theorems: &[],
            machines: &IdTable::default(),
            declarations: &IdTable::default(),
            declaration_aliases: None,
            binder_crash_relaxations: Some(&relaxations),
            boundaries: &crate::declare::boundaries::BoundaryNamespace::default(),
        };
        let routes = [CrashCause::Trap, CrashCause::Abort].map(|cause| CrashRouteBucket {
            cause,
            alternatives: vec![terminal_psi::CrashRouteGuard::Truth],
        });
        let mut retained = signatures.retained_crash_routes(machine, &routes, |_| false);
        assert!(std::ptr::eq(retained.next().unwrap(), &routes[1]));
        assert!(retained.next().is_none());
        assert_eq!(
            signatures.relax_crash_routes(machine, &routes, |_| false),
            routes[1..]
        );
        assert_eq!(
            signatures.relax_crash_routes(machine, &routes, |cause| cause == CrashCause::Trap),
            routes
        );
    }

    #[test]
    fn missing_boundary_signature_and_completion_report_foreign_identity() {
        let machines = IdTable::default();
        let declarations = IdTable::default();
        let boundaries = crate::declare::boundaries::BoundaryNamespace::default();
        let signatures = Signatures {
            theorems: &[],
            machines: &machines,
            declarations: &declarations,
            declaration_aliases: None,
            binder_crash_relaxations: None,
            boundaries: &boundaries,
        };
        let caller = MachineId::new(1).unwrap();
        let missing = BoundaryMachineId::new(1).unwrap();

        let completion_err = signatures.completion(missing, caller).unwrap_err();
        assert_eq!(
            completion_err.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );

        let signature_err = signatures
            .get(TargetMachineCallable::Boundary(missing), caller)
            .unwrap_err();
        assert_eq!(
            signature_err.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
    }
}
