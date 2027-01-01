// This module defines the closed body IR: what `read` resolves a machine's
// prepared trees into and what `lower` consumes. Every name here is already an
// identity (a slot index, a `MachineId`, a `StructuralTypeId`, or a field
// position) and every type is a `ValueType`, so lowering decides nothing from
// syntax trees and nothing from text.
//
// Values split into two disjoint namespaces: scalars and structural places
// (`RecordType`, covering both records and sums). A structural expression names
// storage — a slot is the root its local or formal holds, a member path is a
// projection of it, and a literal or call produces a fresh root. Qualification
// (`Policy` + inline sorted `DomainSet`) and erased `Regions` travel on
// `ValueType` so typing compares them strictly while lowering erases regions
// and preserves storage layout.

// Any construct the reader cannot express in these closed variants is refused
// during reading rather than approximated here; lowering trusts that every
// node in a `Body` is already semantically admitted.

pub mod content_contracts;
pub mod expressions;
pub mod inhabitation;
pub mod signatures;
pub mod statements;

pub use content_contracts::{ContentEquation, ProjectedContent};
pub use expressions::CompletedValueCapture;
pub use expressions::{
    AtomicAccess, AtomicOperation, BorrowWindow, CallTarget, CaseSelector, CollectionContract,
    DescriptorControlOperation, DesignatedOperands, Expression, ExpressionKind, MatchOperand,
    PackedIntegerOperation, ProofSupply, ResidentEstablishment, Selector, ValueIndexExpectation,
};
pub use signatures::{
    Axis, Borrowed, BorrowedReferent, OperationalCeilings, RankRange, Ranking, RuntimeMembership,
    RuntimeMembershipSubject, Signature, Signatures, Termination, formal_positions,
};
pub use statements::{ArmGuard, AssemblyGraphBlock, AssemblyGraphExit, Body, Statement, Target};

/// Call-visible outcomes in this compilation's fixed source unit.
#[derive(Debug, Clone, PartialEq)]
pub struct Outcome {
    /// Published suspension and blocking, independently bounded by the header.
    pub operational: [bool; 2],
    /// A normal return is possible under what callers may know. A local
    /// checked body can exclude it; an opaque contract cannot borrow the
    /// selected body's stronger outcome.
    pub completes_normally: bool,
    /// The published crash routes in canonical form, over the formals.
    pub crash_routes: Vec<terminal_psi::CrashRouteBucket>,
    /// The service reach a caller may rely on, strictly increasing: the
    /// written ceiling, or what the body's calls contribute.
    pub service_reach: Vec<semantic_vocabulary::ServiceId>,
    /// The synchronous entries a caller is charged, strictly increasing:
    /// the written `invokes` ceiling, or what the body's calls contribute.
    pub synchronous_entries: Vec<semantic_vocabulary::ServiceId>,
}

/// Maps source borrow access to structural access on the borrowed place.
pub fn borrowed_access(access: language_core::ReferenceAccess) -> terminal_psi::StructuralAccess {
    match access {
        language_core::ReferenceAccess::Shared => terminal_psi::StructuralAccess::SharedBorrow,
        language_core::ReferenceAccess::Mutable => terminal_psi::StructuralAccess::MutableBorrow,
        language_core::ReferenceAccess::WriteOnly => {
            terminal_psi::StructuralAccess::WriteOnlyBorrow
        }
    }
}

pub fn require_access(
    machine: MachineId,
    source: crate::SourceOrigin,
    granted: terminal_psi::StructuralAccess,
    requested: terminal_psi::StructuralAccess,
) -> terminal_check_tables::Checked<()> {
    use terminal_psi::StructuralAccess;
    let reason = match (granted, requested) {
        (
            StructuralAccess::Owned,
            StructuralAccess::Owned
            | StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow,
        )
        | (
            StructuralAccess::MutableBorrow,
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow,
        )
        | (StructuralAccess::SharedBorrow, StructuralAccess::SharedBorrow)
        | (StructuralAccess::WriteOnlyBorrow, StructuralAccess::WriteOnlyBorrow) => return Ok(()),
        (
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow,
            StructuralAccess::Owned,
        ) => {
            "this place requires owned source access, and the reference it is reached through grants borrowed access only"
        }
        (
            StructuralAccess::SharedBorrow,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
        ) => {
            "this place requires mutable source access, and the reference it is reached through grants shared access only"
        }
        (StructuralAccess::WriteOnlyBorrow, StructuralAccess::SharedBorrow) => {
            "cannot read stored contents through write-only access"
        }
        (StructuralAccess::WriteOnlyBorrow, StructuralAccess::MutableBorrow) => {
            "this place requires mutable source access, and the reference it is reached through grants write-only access only"
        }
    };
    Err(crate::reject(machine, source, reason))
}

pub fn operational_retain(
    expression: &mut Expression,
    acknowledgement: language_core::CallOperationalAcknowledgement,
    suspension_position: bool,
) {
    use terminal_psi::{CallAcknowledgement, CallOrigin};
    expression.call_context = Some(match acknowledgement.origin {
        language_core::CallOperationalAcknowledgementOrigin::CompilerSynthesized => {
            CallAcknowledgement {
                suspension_position,
                ..CallAcknowledgement::generated()
            }
        }
        language_core::CallOperationalAcknowledgementOrigin::Source => CallAcknowledgement {
            origin: CallOrigin::Authored,
            suspend_modality: acknowledgement.suspend_modality,
            block_modality: acknowledgement.block_modality,
            suspension_position,
        },
    });
}

use semantic_vocabulary::{
    MachineId, Proposition, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
pub use terminal_check_tables::contracts::{Ceiling, CrashCeiling};

/// Type of a formal, local, result, or expression: a base type (builtin scalar
/// or record ID) plus its domains.
/// `wiki/spec/terminal-psi/calls_and_outcomes.md`: "Scalar values and
/// structural places retain separate namespaces".
///
/// `wiki/spec/language/domains.md`: "Qualification never selects or changes
/// storage representation", so storage and lowering inspect only the base type.
/// Typing still distinguishes domains on every comparison (`let`, arguments,
/// field initializers, returns, join arms: "the supplied expression's static
/// type must carry exactly the domains the destination declares").
///
/// Record types also carry `Regions` (`wiki/spec/language/lifetimes.md`:
/// "Lifetime arguments are erased regions, separate from runtime generic arity,
/// layout and monomorphization. Erasure does not remove semantic lifetime
/// relations or loan obligations."). Typing compares regions while lowering
/// erases them: `@'a [u8]` and `@'b [u8]` share one lowered type row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueType {
    Scalar(ScalarType, Qualification),
    Record(StructuralTypeId, Qualification, Regions),
}

/// The regions a record type is applied at, as one interned tuple: the
/// reader keeps the table (`read::Program::region_tuples`) and only the
/// reader looks inside. `NONE` is the empty tuple, the regions of every type
/// that names no lifetime. Two types are the same type only with the same
/// tuple, so equality here is the region judgment of every typing rule that
/// compares types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Regions(pub u32);

impl Regions {
    pub const NONE: Self = Self(0);
}

/// The domains a type carries, one mechanism for every kind of domain: the
/// arithmetic policy of an integer (`u32 in Wrapping`) and the declared
/// domains (`i32 in Km`, `Seal in Issued`) are members of the same set, and
/// the same casts add and remove them.
///
/// The policy has its own field because a type carries at most one
/// (`wiki/spec/language/numeric_values.md`, "Overflow policies": "A type may
/// carry any number of value qualifications but at most one arithmetic
/// policy") and it alone chooses what a builtin operator means. A policy is
/// only ever carried by a `ScalarType::Integer`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Qualification {
    pub secrecy: semantic_vocabulary::ScalarSecrecy,
    pub policy: Option<Policy>, // At most one arithmetic overflow policy; only valid on `ScalarType::Integer`.
    pub domains: DomainSet, // Sorted inline set of declared domains, compared by exact application.
}

impl Qualification {
    /// Unqualified public base type: public secrecy, no arithmetic policy and no declared domains.
    pub const NONE: Self = Self {
        secrecy: semantic_vocabulary::ScalarSecrecy::Public,
        policy: None,
        domains: DomainSet::EMPTY,
    };

    pub const fn of_policy(policy: Policy) -> Self {
        Self {
            secrecy: semantic_vocabulary::ScalarSecrecy::Public,
            policy: Some(policy),
            domains: DomainSet::EMPTY,
        }
    }

    pub const fn with_secrecy(self, secrecy: semantic_vocabulary::ScalarSecrecy) -> Self {
        Self { secrecy, ..self }
    }

    pub fn is_none(self) -> bool {
        self == Self::NONE
    }
}

pub use terminal_check_tables::program::DomainInstance;

/// The declared domains of one type, each by its exact application, kept
/// sorted so that equal sets are equal values. The set is held inline, as
/// the declaration handle and semantic coordinate, which keeps a type `Copy` and lets
/// `Qualification::NONE` be matched as a pattern; a type naming more than
/// `DomainSet::CAPACITY` declared domains is refused by the reader.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DomainSet {
    len: u8,                                    // Active prefix length in `0..=Self::CAPACITY`.
    members: [(u32, u32, u32); Self::CAPACITY], // Sorted `(index, generation, identity)` coordinates; trailing entries are `(0, 0, 0)`.
}

/// Primitive byte domain used on a descriptor type. The reader checked the
/// declaration; lowering keeps its ID and predicate on each place and header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceByteDomain {
    pub source: DomainInstance,
    pub carrier: StructuralTypeId,
    pub predicate: semantic_vocabulary::ByteSequencePredicate,
}

impl DomainSet {
    pub const CAPACITY: usize = 4;
    pub const EMPTY: Self = Self {
        len: 0,
        members: [(0, 0, 0); Self::CAPACITY],
    };

    pub fn members(&self) -> impl Iterator<Item = DomainInstance> + '_ {
        self.members[..usize::from(self.len)]
            .iter()
            .map(|(index, generation, identity)| DomainInstance {
                declaration: symbols::SymbolHandle::from_parts(*index, *generation),
                identity: semantic_vocabulary::SemanticDomainId(*identity),
            })
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn contains(&self, domain: DomainInstance) -> bool {
        self.len != 0
            && self.members[..usize::from(self.len)]
                .binary_search(&domain.coordinates())
                .is_ok()
    }

    /// Whether every member of this set is a member of `other`.
    pub fn is_subset_of(&self, other: &Self) -> bool {
        if self.len > other.len {
            return false;
        }
        if self.len == 0 {
            return true;
        }
        self.members().all(|domain| other.contains(domain))
    }

    /// This set with `domain` added: `None` when it is already a member or
    /// the set is full.
    pub fn with(mut self, domain: DomainInstance) -> Option<Self> {
        let count = usize::from(self.len);
        if count == Self::CAPACITY {
            return None;
        }
        let key = domain.coordinates();
        let Err(position) = self.members[..count].binary_search(&key) else {
            return None;
        };
        self.members.copy_within(position..count, position + 1);
        self.members[position] = key;
        self.len += 1;
        Some(self)
    }

    /// This set with `domain` removed: `None` when it is not a member.
    pub fn without(mut self, domain: DomainInstance) -> Option<Self> {
        let count = usize::from(self.len);
        if count == 0 {
            return None;
        }
        let position = self.members[..count]
            .binary_search(&domain.coordinates())
            .ok()?;
        self.members.copy_within(position + 1..count, position);
        self.members[count - 1] = (0, 0, 0);
        self.len -= 1;
        Some(self)
    }
}

/// Arithmetic policy on a type or suffixed operator (`Exact` means no policy).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Policy {
    /// Overflow wraps modulo the integer's bit width.
    Wrapping,
    /// Overflow clamps to the integer's minimum or maximum value.
    Saturating,
    /// Acts as its own `Trap` site under the primitive's overflow predicate,
    /// returning the exact result otherwise (numeric_values.md, "Overflow policies").
    Trapping,
}

impl Policy {
    pub const fn domain(policy: Option<Self>) -> numerics::arithmetic::ArithmeticDomain {
        use numerics::arithmetic::ArithmeticDomain;
        match policy {
            None => ArithmeticDomain::Exact,
            Some(Self::Wrapping) => ArithmeticDomain::Wrapping,
            Some(Self::Saturating) => ArithmeticDomain::Saturating,
            Some(Self::Trapping) => ArithmeticDomain::Trapping,
        }
    }

    /// The policy a written arithmetic domain names; `Exact` names none.
    pub const fn of_domain(domain: numerics::arithmetic::ArithmeticDomain) -> Option<Self> {
        use numerics::arithmetic::ArithmeticDomain;
        match domain {
            ArithmeticDomain::Exact => None,
            ArithmeticDomain::Wrapping => Some(Self::Wrapping),
            ArithmeticDomain::Saturating => Some(Self::Saturating),
            ArithmeticDomain::Trapping => Some(Self::Trapping),
        }
    }
}

impl From<ScalarType> for ValueType {
    fn from(scalar_type: ScalarType) -> Self {
        Self::plain(scalar_type)
    }
}

impl ValueType {
    /// Unqualified scalar type.
    pub const fn plain(scalar_type: ScalarType) -> Self {
        Self::Scalar(scalar_type, Qualification::NONE)
    }

    /// Unqualified record type with no regions.
    pub const fn record(record: StructuralTypeId) -> Self {
        Self::Record(record, Qualification::NONE, Regions::NONE)
    }

    /// Strips regions for lowering, which compares base types and domains only.
    pub const fn erased(self) -> Self {
        match self {
            Self::Record(record, qualification, _) => {
                Self::Record(record, qualification, Regions::NONE)
            }
            other => other,
        }
    }

    /// Underlying scalar type regardless of qualification.
    pub const fn scalar(self) -> Option<ScalarType> {
        match self {
            Self::Scalar(scalar_type, _) => Some(scalar_type),
            Self::Record(..) => None,
        }
    }

    /// Domains carried by this type.
    pub const fn qualification(self) -> Qualification {
        match self {
            Self::Scalar(_, qualification) | Self::Record(_, qualification, _) => qualification,
        }
    }

    /// Replaces this type's qualification.
    pub const fn qualified(self, qualification: Qualification) -> Option<Self> {
        match self {
            Self::Scalar(scalar_type, _) => Some(Self::Scalar(scalar_type, qualification)),
            Self::Record(record, _, regions) => Some(Self::Record(record, qualification, regions)),
        }
    }

    /// How a value of this type is declared on the lowered form, when it is
    /// a scalar value there and not a structural place.
    pub const fn declared(self) -> Option<ScalarType> {
        match self {
            Self::Scalar(scalar_type, _) => Some(scalar_type),
            Self::Record(..) => None,
        }
    }
}

/// Construction must preserve all initializers together when a target can
/// assign the same physical bits to more than one field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthoredLayout {
    SeparateFields,
    Overlay,
}

/// One structural type with its fields and declared multiplicity. Plain owned
/// records remain affine even with scalar fields; contained claims stay separate.
/// A field is named by its position here and by its `StructuralFieldId`,
/// both fixed once by the reader from the field's symbol.
///
/// The two `identity` texts exist only because Terminal Psi's own type and
/// field declarations carry an interned text identity
/// (`StructuralTypeDeclaration::identity`). Lowering copies them into the
/// module's identity table and nothing in this crate or the checker compares
/// them (`check_on_lowered_form.md`, "Identity of a type on the lowered
/// form").
///
/// The shape is explicit so an array cannot become a record with numbered
/// fields. The row lowers into the corresponding existing Terminal storage
/// shape; its identity remains the type the reader actually resolved.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordType {
    /// The source declaration's multiplicity, independent of contained claims.
    pub multiplicity: terminal_psi::StructuralMultiplicity,
    pub cleanup: Option<RecordCleanup>,
    pub identity: std::sync::Arc<str>,
    /// Source owner before applying type arguments or qualifying the storage shape.
    pub declaration_identity: RecordIdentity,
    pub shape: StorageShape,
    /// The clauses of the declaration's `requires`, in authored order: the
    /// type's default domain (`wiki/spec/language/dependent_values.md`: "A
    /// data declaration's field qualifications and `requires` clauses define
    /// its default domain"). Each is a clause over `self`, in the form
    /// Terminal Psi gives a clause over storage: a field of `self` is a
    /// field term whose root is `self_place()` and whose path is the dense
    /// field and case identities from the value down to the field, and
    /// `self in S::C` is a case-membership proposition on such a path.
    /// Nothing proves or knows a clause in this form: the checker replaces
    /// every field term by the value a place holds, and every case test by
    /// whether the place is that case, before it states a goal
    /// (`terminal-psi-to-terminal-psi`).
    pub requires: std::sync::Arc<[Proposition]>,
    pub authored_layout: Option<AuthoredLayout>,
    /// Whether this record or sum declares at least one lifetime parameter that
    /// does not appear in any runtime reference or view field.
    pub has_erased_lifetimes: bool,
    /// The declaration's `[erased]` fields and payload fields, outside
    /// `shape`: an erased binding "remains in checking and semantic identity
    /// but contributes no runtime field, address, read, or cleanup"
    /// (contracts.md, "Explicit erased bindings"), and "Erased fields need not
    /// enter the executable structural-type graph". So no place, store, claim
    /// or layout ever names one; lowering gives each its Terminal Psi row
    /// with erased relevance (`ErasedField`).
    pub erased: std::sync::Arc<[ErasedField]>,
}

/// One `[erased]` field or payload field of a data type (`RecordType::erased`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ErasedField {
    /// Unique in the module, minted with the relevant fields' identities.
    pub id: StructuralFieldId,
    pub identity: std::sync::Arc<str>,
    /// The text of the field's exact normalized type identity, which is all
    /// Terminal Psi keeps of its type (`StructuralFieldType::Erased`).
    pub type_identity: std::sync::Arc<str>,
    /// The plain scalar type of the term a literal supplies for it, or the
    /// erased Boolean that stands for evidence (`evidence`).
    pub value_type: ValueType,
    /// Holds proof evidence for value-indexed data (`read::families`); runtime
    /// machines pass it as an unread erased value.
    pub evidence: bool,
    /// Mathematical type of an explicitly typed evidence field, when present.
    /// True when this erased field stands for an independent runtime-capable
    /// `Value` binder of the data declaration (`data Index<Limit: u32>`),
    /// rather than an authored `[erased]` field. Construction supplies it
    /// from the type application's argument rather than a literal field.
    /// Ordinal in the owning data declaration, absent for ordinary erased fields.
    pub value_parameter: Option<usize>,
    /// The case whose payload it belongs to, or `None` for a record field.
    pub case: Option<usize>,
    /// Its position among the authored members of its record or payload,
    /// relevant ones included, so the declaration keeps authored order.
    pub position: usize,
}

/// The source declaration's consumer authorization and optional automatic
/// scope-exit cleanup machine. Discovery closes any automatic cleanup body
/// with the other callees before this record is lowered to Terminal Psi.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordCleanup {
    pub declaration_identity: std::sync::Arc<str>,
    pub machine: Option<MachineId>,
    pub authorized_consumers: std::sync::Arc<[MachineId]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StorageShape {
    /// Boundary-supplied contents have nominal identity but no authored fields.
    Opaque,
    BorrowingOpaque {
        lifetime_count: std::num::NonZeroU32,
    },
    Record(std::sync::Arc<[RecordField]>),
    Sum(std::sync::Arc<[CaseType]>),
    ByteSequence(terminal_psi::ByteSequenceCarrier),
    /// The canonical permission descriptor. Its referent remains separate
    /// storage; moving this value never moves or disposes that referent.
    Reference {
        referent: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
    },
    // The same canonical typed descriptor used by Terminal element views.
    // Bare source sequences retain an unspecified access contract; a value's
    // actual immutable backing must still be established by its producer.
    ElementView {
        element: StructuralTypeId,
        qualification: Qualification,
        access: Option<terminal_psi::StructuralAccess>,
    },
    FixedArray {
        element: StructuralTypeId,
        qualification: Qualification,
        length: terminal_psi::ArrayExtent,
    },
    /// A dedicated atomic cell and the complete qualification of its
    /// resident: an `Atomic<u32 in D>` holds only `u32 in D` values, so
    /// every event writes and observes that exact type
    /// (concurrency.md, "Atomic operations").
    AtomicCell(semantic_vocabulary::AtomicCellType, Qualification),
    /// Addressable storage of one scalar, such as an array element. It keeps
    /// the scalar's complete qualification: an element of `[u8 in Mark; 4]`
    /// is a `u8 in Mark` wherever it is read, and only such a value may be
    /// stored there (domains.md, "Carrier-exact membership").
    PrimitiveScalar {
        scalar_type: ScalarType,
        qualification: Qualification,
    },
}

impl StorageShape {
    /// Select the observation whose source is the receiver's actual storage.
    pub fn length_operation(
        &self,
    ) -> Option<fn(terminal_psi::StructuralArgument) -> terminal_psi::OperationKind> {
        match self {
            Self::FixedArray { .. } => {
                Some(|source| terminal_psi::OperationKind::FixedArrayLength { source })
            }
            _ => self.descriptor_length_operation(),
        }
    }

    pub fn descriptor_length_operation(
        &self,
    ) -> Option<fn(terminal_psi::StructuralArgument) -> terminal_psi::OperationKind> {
        use terminal_psi::{ByteSequenceCarrier, OperationKind, StructuralAccess};

        match self {
            Self::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access:
                    None | Some(StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            }) => Some(|source| OperationKind::ByteSequenceLength { source }),
            Self::ElementView {
                access:
                    None | Some(StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
                ..
            } => Some(|source| OperationKind::ElementViewLength { source }),
            _ => None,
        }
    }
}

pub fn source_multiplicity(
    value: language_core::Multiplicity,
) -> terminal_psi::StructuralMultiplicity {
    match value {
        language_core::Multiplicity::Unrestricted => {
            terminal_psi::StructuralMultiplicity::Unrestricted
        }
        language_core::Multiplicity::Affine => terminal_psi::StructuralMultiplicity::Affine,
        language_core::Multiplicity::Linear => terminal_psi::StructuralMultiplicity::Linear,
    }
}

impl RecordType {
    pub fn is_copyable(&self) -> bool {
        self.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
    }

    pub fn fields(&self) -> &[RecordField] {
        match &self.shape {
            StorageShape::Record(fields) => fields,
            _ => &[],
        }
    }

    pub fn cases(&self) -> &[CaseType] {
        match &self.shape {
            StorageShape::Sum(cases) => cases,
            _ => &[],
        }
    }
}

/// The root that stands for `self` in a data type's `requires` clauses
/// (`RecordType::requires`). A clause belongs to a type, not a machine, so
/// this names no storage: it is the one root such a clause can name, and it
/// is replaced before the clause is used.
pub use terminal_check_tables::program::self_place;

/// One case of a sum: its payload fields in declaration order. A payload
/// field is the place `Segment::Case(id)` then `Segment::Field(field)`
/// beneath the sum (`wiki/spec/terminal-psi/ownership.md`: "A Case segment
/// guards its payload namespace; it adds neither physical storage nor an
/// independent claim.").
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaseType {
    /// Unique in the module.
    pub id: StructuralCaseId,
    pub identity: std::sync::Arc<str>,
    pub fields: std::sync::Arc<[RecordField]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordField {
    /// Unique in the module, so a projection is one `(parent, field)` pair.
    pub id: StructuralFieldId,
    pub identity: std::sync::Arc<str>,
    pub value_type: ValueType,
    /// The primitive byte predicates of a byte view field in a domain, which
    /// the lowered form carries on the field's type; empty for every other
    /// field (`read::bytes`, `byte_view_domains`).
    pub byte_predicates: semantic_vocabulary::ByteSequencePredicateSet,
}

/// Scalar operation identities shared by checked expressions and Core’s catalog.
pub use numerics::intrinsics::ScalarBinaryOperation as Strict;

#[cfg(test)]
mod qualification_tests {
    use super::{DomainInstance, DomainSet, Policy, Qualification};
    use symbols::SymbolHandle;

    /// Equal sets are equal values whatever order their members were added
    /// in, a member is added once, and the policy is part of the same
    /// qualification as the declared domains.
    #[test]
    fn a_domain_set_is_one_value_per_set() {
        let [km, positive] = [7, 3].map(|slot| DomainInstance {
            declaration: SymbolHandle::from_arena_index(slot),
            identity: semantic_vocabulary::SemanticDomainId(slot),
        });
        let forward = DomainSet::EMPTY.with(km).unwrap().with(positive).unwrap();
        let backward = DomainSet::EMPTY.with(positive).unwrap().with(km).unwrap();
        assert_eq!(forward, backward);
        assert_eq!(forward.members().collect::<Vec<_>>(), [positive, km]);
        assert!(forward.with(km).is_none());
        assert!(DomainSet::EMPTY.with(km).unwrap().is_subset_of(&forward));
        assert!(!forward.is_subset_of(&DomainSet::EMPTY.with(km).unwrap()));

        let plain = Qualification::NONE;
        assert!(plain.is_none());
        let wrapping = Qualification::of_policy(Policy::Wrapping);
        let qualified = Qualification {
            domains: forward,
            ..wrapping
        };
        assert!(!wrapping.is_none() && wrapping != qualified);
        // Past the inline capacity the set refuses, never drops a member.
        let mut full = DomainSet::EMPTY;
        for index in 0..DomainSet::CAPACITY as u32 {
            full = full
                .with(DomainInstance {
                    declaration: SymbolHandle::from_arena_index(index + 20),
                    identity: semantic_vocabulary::SemanticDomainId(index + 20),
                })
                .unwrap();
        }
        assert!(full.with(km).is_none());
        let other_application = DomainInstance {
            identity: semantic_vocabulary::SemanticDomainId(71),
            ..km
        };
        let applications = DomainSet::EMPTY
            .with(km)
            .unwrap()
            .with(other_application)
            .unwrap();
        assert_eq!(
            applications.members().count(),
            2,
            "a family does not merge different carrier/index applications"
        );
        assert!(
            !DomainSet::EMPTY
                .with(km)
                .unwrap()
                .contains(other_application)
        );
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordIdentity {
    Structural,
    Nominal(std::sync::Arc<str>),
    Generic(std::sync::Arc<str>),
    Named(std::sync::Arc<str>),
}

impl RecordIdentity {
    pub fn declaration(&self) -> Option<&str> {
        match self {
            Self::Nominal(owner) | Self::Generic(owner) => Some(owner),
            Self::Named(_) | Self::Structural => None,
        }
    }

    pub fn is_type_application(&self) -> bool {
        matches!(self, Self::Generic(_) | Self::Named(_))
    }
}

impl RecordType {
    pub fn structural(
        identity: std::sync::Arc<str>,
        multiplicity: terminal_psi::StructuralMultiplicity,
        shape: StorageShape,
    ) -> Self {
        Self {
            declaration_identity: RecordIdentity::Structural,
            multiplicity,
            cleanup: None,
            identity,
            shape,
            requires: std::sync::Arc::from([]),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: std::sync::Arc::from([]),
        }
    }
}
