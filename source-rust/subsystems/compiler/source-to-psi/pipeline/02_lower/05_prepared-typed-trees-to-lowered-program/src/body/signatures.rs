//! Machine signatures, operational ceilings, borrowed parameter metadata,
//! ranking clauses, and signature lookup tables for Stage 05 lowering.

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
        path: Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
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
    pub parameters: Vec<ValueType>,
    /// Strictly increasing indices of `[erased]` formals in `parameters`.
    /// Per `wiki/spec/proofs/contracts.md`, erased formals exist only for checking and
    /// clauses, contributing no runtime storage, reads, or cleanup. `formal_values` assigns
    /// their IDs after the result pseudo-value; calls pass a term without evaluating it.
    pub erased: Vec<usize>,
    /// Strictly increasing `@T` / `@mutable T` formals; `parameters` holds each referent type.
    /// Borrowed formals are always structural places referring to the caller's original
    /// storage, never copied snapshots (`wiki/spec/language/ownership.md`).
    pub borrowed: Vec<Borrowed>,
    /// Return type (`None` for Unit). Scalar results get the value ID right after scalar
    /// formals (used by `ensures` for `result`); record results use the result place.
    pub result: Option<ValueType>,
    /// Domain facts callers must supply for these inputs without altering their declared types.
    pub membership_requires: Vec<RuntimeMembership>,
    /// Domain facts promised about the normal result, separate from its declared type.
    pub membership_ensures: Vec<RuntimeMembership>,
    /// Progress-profile subjects authored as `requires x in Profile`. They
    /// condition the termination promise and are not entry preconditions
    /// (termination.md, "Opaque progress profiles").
    pub termination_premises: Vec<RuntimeMembership>,
    /// Normal-return equations whose source domains still need module projection IDs.
    pub content_ensures: Vec<ContentEquation>,
    /// Entry `requires` clauses in Terminal Psi canonical order (matching `CallRequirement`).
    /// Record formal projections (e.g. `p.first`) name the `k`-th record formal as place
    /// `k + 1` and refer to its entry contents.
    pub requires: Vec<Proposition>,
    /// Normal-return `ensures` clauses over formals and `result`, in source order.
    pub ensures: Vec<Proposition>,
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
    pub measures: Vec<Expression>,
    /// `IncreasingTo` compares each fixed bound at both ends of a recursive call.
    pub fixed_bounds: Vec<Expression>,
    pub range: Option<Box<RankRange>>,
}

impl Ranking {
    pub fn without_range(measures: Vec<Expression>) -> Self {
        Self {
            measures,
            fixed_bounds: Vec::new(),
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
        &'a IdTable<semantic_vocabulary::ContractId, crate::read::DeclarationContract<'a>>,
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
                detail: "boundary has no retained completion contract".to_owned(),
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
                    detail: "boundary has no exact retained signature".to_owned(),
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
    pub proof_fields: Vec<(
        Option<semantic_vocabulary::StructuralFieldId>,
        semantic_vocabulary::ScalarType,
    )>,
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
    pub home: Option<String>,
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
            parameters: Vec::new(),
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: None,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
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
            .chain(&self.ensures)
            .chain(route_predicates(
                self.declared_crash_routes().unwrap_or(&[]),
            ))
    }

    pub fn is_erased(&self, position: usize) -> bool {
        !self.erased.is_empty() && self.erased.binary_search(&position).is_ok()
    }

    pub(crate) fn runtime_parameter_position(&self, source: usize) -> Option<usize> {
        self.parameters.get(source)?;
        if self.erased.is_empty() {
            return Some(source);
        }
        let Err(erased_before) = self.erased.binary_search(&source) else {
            return None;
        };
        Some(source - erased_before)
    }

    pub(crate) fn source_parameter_position(&self, runtime: usize) -> Option<usize> {
        if runtime >= self.parameters.len() - self.erased.len() {
            return None;
        }
        // Each erased slot at or before the candidate shifts it one place.
        let mut source = runtime;
        for &position in &self.erased {
            if position > source {
                break;
            }
            source += 1;
        }
        Some(source)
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
pub(crate) fn formal_is_place(ty: ValueType, borrowed: bool, erased: bool) -> bool {
    !erased && (borrowed || matches!(ty, ValueType::Record(..)))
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

/// Shared numbering for formal value IDs used by the reader and lowering: the `k`-th
/// runtime value formal (scalar or rigid) gets `k + 1`, followed by a scalar result
/// pseudo-value, then erased scalar formals in position order. Matches Terminal Psi's
/// split between `TerminalMachine::parameters` and `MachineContract::erased_scalar_formals`.
/// Borrowed formals (third flag) are always places and receive `None`.
pub fn formal_values(
    formals: impl Iterator<Item = (ValueType, bool, bool)> + Clone,
    result: Option<ValueType>,
) -> Vec<Option<ValueId>> {
    terminal_check_tables::contracts::formal_value_ids(
        formals.map(|(value_type, erased, borrowed)| {
            (value_type.declared().is_some(), erased, borrowed)
        }),
        result.and_then(ValueType::declared).is_some(),
    )
}

/// Shape summary used to number inputs before reading dependent types; must match full signatures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct FormalValueShape {
    pub declared: bool,
    pub erased: bool,
    pub borrowed: bool,
}

pub(crate) fn formal_value_ids(
    formals: impl Iterator<Item = FormalValueShape> + Clone,
    result: bool,
) -> Vec<Option<ValueId>> {
    terminal_check_tables::contracts::formal_value_ids(
        formals.map(|shape| (shape.declared, shape.erased, shape.borrowed)),
        result,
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
    pub(crate) fn static_signature(&self) -> terminal_check_tables::contracts::StaticSignature {
        use terminal_check_tables::contracts::{StaticBorrowed, StaticSignature, StaticValueType};
        let carrier = |value| match value {
            ValueType::Scalar(scalar, _) => StaticValueType::Scalar(scalar),
            ValueType::Record(record, _, _) => StaticValueType::Record(record),
            ValueType::Rigid(rigid) => StaticValueType::Rigid(rigid),
        };
        let ensures = if self.ensures.is_empty() {
            Vec::new()
        } else {
            terminal_codec::contract_forms::clauses(
                self.ensures
                    .iter()
                    .filter(|clause| {
                        !matches!(
                            clause,
                            semantic_vocabulary::Proposition::ContentConservation(_)
                        )
                    })
                    .cloned()
                    .collect(),
                terminal_codec::contract_forms::RepeatedClauses::Merge,
            )
            .unwrap_or_else(|_| self.ensures.clone())
        };
        StaticSignature {
            parameters: self.parameters.iter().copied().map(carrier).collect(),
            erased: self.erased.clone(),
            borrowed: self
                .borrowed
                .iter()
                .map(|borrowed| StaticBorrowed {
                    proof_scalars: borrowed
                        .proof_fields
                        .iter()
                        .map(|&(_, scalar)| scalar)
                        .collect(),
                    position: borrowed.position,
                    access: borrowed.access,
                })
                .collect(),
            result: self.result.map(carrier),
            requires: self.requires.clone(),
            ensures,
            crashes: self.crashes.clone(),
        }
    }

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
        signature.parameters = vec![ValueType::plain(semantic_vocabulary::ScalarType::Boolean); 6];
        signature.erased = vec![0, 2, 3, 5];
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
    fn formal_positions_and_values_keep_separate_proof_and_runtime_ranges() {
        use semantic_vocabulary::{ScalarType, StructuralTypeId};
        let scalar = ValueType::plain(ScalarType::Boolean);
        let record = ValueType::record(StructuralTypeId::new(1).unwrap());
        let reference = |position, width| Borrowed {
            position,
            proof_fields: vec![(None, ScalarType::Boolean); width],
            access: language_core::ReferenceAccess::Shared,
            referent: BorrowedReferent::Value,
            regions: Regions::NONE,
            home: None,
        };
        let mut signature = Signature::unread();
        signature.parameters = vec![record, scalar, record, scalar, record, scalar];
        signature.erased = vec![0, 2, 3, 4];
        signature.borrowed = vec![reference(0, 65537), reference(2, 2), reference(5, 0)];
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
