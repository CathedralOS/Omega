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

/// A private omitted may-ceiling is inferred. Public interfaces and
/// requirements publish false when omitted; a written false stays explicit.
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

/// An authored membership promise, separate from the subject's declared type.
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

/// The guard predicates of `routes`, every cause together. An unconditional
/// route has none.
pub(crate) fn route_predicates(routes: &[CrashRouteBucket]) -> impl Iterator<Item = &Proposition> {
    routes
        .iter()
        .flat_map(|bucket| &bucket.alternatives)
        .filter_map(|guard| match guard {
            terminal_psi::CrashRouteGuard::Predicate(term) => Some(term.proposition()),
            terminal_psi::CrashRouteGuard::Truth => None,
        })
}

/// A machine's published signature as lowering and its callers need it.
#[derive(Debug, Clone, PartialEq)]
pub struct Signature {
    /// Independent suspension and worker-blocking bounds.
    pub operational: OperationalCeilings,
    /// Formal types in position order. Lowering mints the scalar formals
    /// first: the `k`-th scalar formal, counting from zero and skipping
    /// record formals, is the machine's value `k + 1`, so clause propositions
    /// name scalar formals by those identities. A record formal is a root
    /// place and has no value identity.
    pub parameters: Vec<ValueType>,
    /// The positions in `parameters` of the `[erased]` formals, strictly
    /// increasing. `wiki/spec/proofs/contracts.md`, "Explicit erased
    /// bindings": "The binding remains in checking and semantic identity but
    /// contributes no runtime field, address, read, or cleanup." An erased
    /// formal is scalar here, travels in neither runtime lane, and is a
    /// value only so that clauses can name it: `formal_values` gives it the
    /// identity after the result pseudo-value. A call supplies a term for
    /// it and evaluates nothing.
    pub erased: Vec<usize>,
    /// The formals passed by reference, `@T` or `@mutable T`, in strictly
    /// increasing position order. `parameters` holds each one's referent
    /// type. A borrowed formal is a place, never a value, whatever its
    /// referent: the root of a structural parameter whose declared access
    /// is the reference's, holding the caller's storage for the activation
    /// (`wiki/spec/language/ownership.md`, "Borrows and aliases": "Borrowed
    /// arguments continue to denote the original storage, not a caller-side
    /// snapshot chosen because the referent is small.").
    pub borrowed: Vec<Borrowed>,
    /// `None` is a Unit machine. A scalar result's pseudo-value is the value
    /// right after the scalar formals, which is how `ensures` clauses name
    /// `result`. A record result is the machine's result place.
    pub result: Option<ValueType>,
    /// Provenance a caller must supply for these exact inputs. Their declared types stay unchanged.
    pub membership_requires: Vec<RuntimeMembership>,
    /// Facts promised about the normal result, independent of its declared type.
    pub membership_ensures: Vec<RuntimeMembership>,
    /// Normal-return equations whose source domain instances still need their
    /// module's structural projection identities.
    pub content_ensures: Vec<ContentEquation>,
    /// Entry `requires` clauses over the formals, in Terminal Psi's canonical
    /// order (`MachineContract::requires` must strictly increase). A clause's
    /// position here is its position in every `CallRequirement`. A term
    /// that projects a record formal (`p.first`) is a field term whose root
    /// is that formal's place: the `k`-th record formal, counting from zero
    /// and skipping scalar formals, is the machine's place `k + 1`. It
    /// speaks of what the place holds at entry.
    pub requires: Vec<Proposition>,
    /// Normal-return guarantees over the formals and the result pseudo-value,
    /// in authored order.
    pub ensures: Vec<Proposition>,
    pub crashes: CrashCeiling,
    /// What the header says about service reach.
    pub reaches: Ceiling,
    /// What the header says about synchronous entry (`invokes`).
    pub invokes: Ceiling,
    pub termination: Termination,
    /// The body's private decreasing measure. A conforming public signature
    /// cannot replace this witness or publish it as a caller guarantee.
    pub ranking: Option<Ranking>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Ranking {
    pub measures: Vec<Expression>,
    /// IncreasingTo compares each fixed bound at both ends of a recursive transfer.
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

/// Borrow the one signature representation across the two actual declaration
/// namespaces. A boundary signature remains a contract; looking it up neither
/// creates a machine body nor selects a provider.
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
    /// Filter authored crash routes on a closed callback specialization: a
    /// cause that depends on a static callback binder is omitted when the
    /// specialized body reaches no route for that cause.
    pub fn relax_crash_routes(
        self,
        machine: MachineId,
        routes: &[CrashRouteBucket],
        reached_cause: impl Fn(CrashCause) -> bool,
    ) -> Vec<CrashRouteBucket> {
        let Some(relax) = self
            .binder_crash_relaxations
            .and_then(|table| table.get(machine))
        else {
            return routes.to_vec();
        };
        routes
            .iter()
            .filter(|bucket| {
                let axis = match bucket.cause {
                    CrashCause::Trap => 0,
                    CrashCause::Abort => 1,
                };
                !relax[axis] || reached_cause(bucket.cause)
            })
            .cloned()
            .collect()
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

    /// The declared completion of a boundary requirement.
    pub fn completion(
        self,
        boundary: BoundaryMachineId,
        caller: MachineId,
    ) -> terminal_check_tables::Checked<semantic_vocabulary::BoundaryCompletion> {
        self.boundaries.completion(boundary).ok_or_else(|| {
            crate::refuse(
                caller,
                terminal_check_tables::Construct::Machine,
                crate::Unserved::Call("boundary has no retained completion contract"),
            )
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
            TargetMachineCallable::Boundary(boundary) => {
                self.boundaries.signature(boundary).ok_or_else(|| {
                    crate::refuse(
                        caller,
                        terminal_check_tables::Construct::Machine,
                        crate::Unserved::Call("boundary has no exact retained signature"),
                    )
                })
            }
        }
    }
}

/// A slice reference can borrow array backing; a reference to a stored value
/// borrows that value itself, even when it happens to contain a descriptor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BorrowedReferent {
    Value,
    Slice,
}

/// One formal passed by reference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Borrowed {
    /// The formal's position in `Signature::parameters`.
    pub position: usize,
    /// `Shared` for `@T`, `Mutable` for `@mutable T`. `@write T` is refused by
    /// the reader.
    pub access: language_core::ReferenceAccess,
    /// The authored referent, before slice references become descriptor types.
    pub referent: BorrowedReferent,
    /// The outer loan region, kept apart from any regions inside the
    /// referent. Returning a reference must preserve this actual input.
    pub regions: Regions,
    /// For a scalar referent, the text identity of its type as the typed
    /// trees render it: Terminal Psi declares the primitive type of the
    /// formal's place with an interned text identity, as it does a scalar
    /// home's (`Statement::Declare`). `None` for a record referent, whose
    /// `RecordType` holds its own.
    pub home: Option<String>,
}

/// What the machine's header says about ending.
/// `wiki/spec/language/termination.md`: "Bare `terminates` authors the
/// promise", and `terminates by subject` supplies "a witness [that]
/// discharges that promise rather than redefining it".
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Termination {
    /// No clause. termination.md: "A private acyclic body needs no
    /// annotation and derives a local `Terminates` summary", and "A
    /// productive terminal-transfer cycle without a termination promise may
    /// run forever and owes no rank".
    Silent,
    /// The header promises termination and names no ranking.
    Promised,
}

impl Signature {
    /// What a machine's reserved row holds until its signature is read
    /// (`read::machine::reserve_row`): no formals, no result, no contract.
    pub(crate) fn unread() -> Self {
        Self {
            operational: Default::default(),
            parameters: Vec::new(),
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: None,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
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

    /// An interface cannot infer a ceiling from a body it does not own.
    /// The selected declaration must supply the published routes explicitly.
    pub fn declared_crash_routes(&self) -> Option<&[CrashRouteBucket]> {
        match &self.crashes {
            CrashCeiling::DeclaredNone => Some(&[]),
            CrashCeiling::Authored(routes) => Some(routes),
            CrashCeiling::Inferred => None,
        }
    }

    /// The clauses that observe the formals' storage: each `requires`, each
    /// `ensures` and each declared crash guard. A crash guard over a formal's
    /// storage reads that storage at entry and at each call, exactly as a
    /// `requires` does.
    pub(crate) fn observing_clauses(&self) -> impl Iterator<Item = &Proposition> {
        self.requires
            .iter()
            .chain(&self.ensures)
            .chain(route_predicates(
                self.declared_crash_routes().unwrap_or(&[]),
            ))
    }

    pub fn is_erased(&self, position: usize) -> bool {
        self.erased.binary_search(&position).is_ok()
    }

    pub(crate) fn runtime_parameter_position(&self, source: usize) -> Option<usize> {
        self.parameters.get(source)?;
        if self.is_erased(source) {
            return None;
        }
        Some(
            (0..source)
                .filter(|position| !self.is_erased(*position))
                .count(),
        )
    }

    pub(crate) fn source_parameter_position(&self, runtime: usize) -> Option<usize> {
        (0..self.parameters.len())
            .filter(|position| !self.is_erased(*position))
            .nth(runtime)
    }

    /// The reference the formal at `position` is passed by, if it is one.
    pub fn borrowed(&self, position: usize) -> Option<&Borrowed> {
        self.borrowed
            .binary_search_by_key(&position, |borrowed| borrowed.position)
            .ok()
            .and_then(|found| self.borrowed.get(found))
    }

    /// Whether the formal at `position` is a structural place: a record
    /// formal, or any borrowed formal. The `k`-th of them, counting from
    /// zero in position order, is the machine's place `k + 1`, which is how
    /// a clause names it.
    pub fn is_place(&self, position: usize) -> bool {
        self.borrowed(position).is_some()
            || matches!(self.parameters.get(position), Some(ValueType::Record(..)))
    }

    /// A structural result follows every structural input. It has no entry
    /// contents; clause naming uses this coordinate to keep result reads
    /// separate from the input observations it records.
    pub fn structural_result_place(&self) -> Option<PlaceId> {
        if !matches!(self.result, Some(ValueType::Record(..))) {
            return None;
        }
        let inputs = (0..self.parameters.len())
            .filter(|position| self.is_place(*position))
            .count();
        PlaceId::new(u64::try_from(inputs).ok()?.checked_add(1)?)
    }

    /// The value identity of each formal, by position; `None` for a record
    /// formal, which is a place. See `formal_values`.
    pub fn formal_values(&self) -> Vec<Option<ValueId>> {
        formal_values(
            self.parameters
                .iter()
                .enumerate()
                .map(|(position, value_type)| {
                    (
                        *value_type,
                        self.is_erased(position),
                        self.borrowed(position).is_some(),
                    )
                }),
            self.result,
        )
    }
}

/// The one numbering of a machine's formal values, shared by the reader
/// (which states clauses over them) and lowering (which mints them). The
/// `k`-th relevant value formal (scalar or of a rigid type) is value
/// `k + 1`; a value result's pseudo-value follows them; the erased scalar formals follow that, in
/// position order. Terminal Psi keeps the same split: runtime formals in
/// `TerminalMachine::parameters`, erased ones in
/// `MachineContract::erased_scalar_formals`. A borrowed formal (the third
/// flag) is a place whatever its referent, so it has no value identity.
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

/// Declaration shapes permit numbering inputs before their dependent carrier
/// widths are read. Full signature preparation must agree with this roster.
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

/// The two ceiling axes a header may bound.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Axis {
    /// `reaches`: the boundary services a machine's calls may reach.
    Reach,
    /// `invokes`: the callbacks and inbound entries control may arrive at
    /// before the machine returns. effects.md, "Direct synchronous
    /// invocation": a bodyless requirement that omits the clause has "No
    /// synchronous entry", so its row is `Authored` and empty, never open.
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
        let ensures = terminal_codec::contract_forms::clauses(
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
        .unwrap_or_else(|_| self.ensures.clone());
        StaticSignature {
            parameters: self.parameters.iter().copied().map(carrier).collect(),
            erased: self.erased.clone(),
            borrowed: self
                .borrowed
                .iter()
                .map(|borrowed| StaticBorrowed {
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
