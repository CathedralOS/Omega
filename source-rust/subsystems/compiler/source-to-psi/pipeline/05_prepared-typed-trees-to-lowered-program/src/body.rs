/*
The closed body: what `read` resolves a machine's typed trees into and what
`lower` consumes. Every name here is already an identity (a slot, a
`MachineId`, a record type or a field position in it) and every type a
`ValueType`, so lowering decides nothing from a typed tree and nothing from
text. The variants are the subset: a construct the reader cannot express here
is refused there, never approximated.

A value is a scalar or a value of a known data type: a record, or a sum with
cases. A data value lives in a structural place, so a data-typed expression
names storage: a slot is the root its local or formal holds, a member path a
projection of it, and a literal or call the fresh root its operation
produces. `ValueType::Record` and `RecordType` name both shapes: a record has
fields and no case, a sum has cases and no field.
*/

pub(crate) mod inhabitation;
pub(crate) mod outcome;

use arena::IdTable;
use semantic_vocabulary::{
    BoundaryMachineId, CrashCause, IntegerValue, MachineId, PlaceId, Proposition, ScalarType,
    StructuralCaseId, StructuralFieldId, StructuralTypeId, TargetMachineCallable, ValueId,
};
use terminal_check_tables::values::RigidType;
use terminal_psi::CrashRouteBucket;

use crate::SourceOrigin;
pub use terminal_check_tables::contracts::{Ceiling, CrashCeiling};

/// The type of a formal, local, result or expression: a carrier (a builtin
/// scalar, a record type by its dense identity in the module's record table,
/// or a rigid type parameter) and the domains the type carries on it.
/// `wiki/spec/terminal-psi/calls_and_outcomes.md`: "Scalar values and
/// structural places retain separate namespaces".
///
/// `wiki/spec/language/domains.md`: "Qualification never selects or changes
/// storage representation", so everything that stores, moves or lowers a
/// value reads the carrier alone. The qualification is part of the type all
/// the same: two types with the same carrier and different domains are
/// different types, and every typing rule that compares two types (a `let`,
/// an argument, a field initializer, a return, the arms of a join) tells
/// them apart ("the supplied expression's static type must carry exactly the
/// domains the destination declares").
///
/// A record type also carries the regions its views are valid for
/// (`Regions`). `wiki/spec/language/lifetimes.md`: "Lifetime arguments are
/// erased regions, separate from runtime generic arity, layout and
/// monomorphization. Erasure does not remove semantic lifetime relations or
/// loan obligations." So the regions are part of the type every typing rule
/// compares, and nothing that stores or lowers a value reads them: a
/// `@'a [u8]` and a `@'b [u8]` are one structural row on the lowered form
/// and two types here.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueType {
    Scalar(ScalarType, Qualification),
    Record(StructuralTypeId, Qualification, Regions),
    /// A value of a type parameter that a generic check form leaves rigid.
    /// It is neither a scalar nor a record: no operator, field or literal
    /// applies to it, so every typing rule that asks for one refuses it. It
    /// can be named, passed to a call and returned.
    Rigid(RigidType),
}

/// The regions a record type is applied at, as one interned tuple: the
/// reader keeps the table (`read::Program::region_tuples`) and only the
/// reader looks inside. `NONE` is the empty tuple, the regions of every type
/// that names no lifetime. Two types are the same type only with the same
/// tuple, so equality here is the region judgment of every typing rule that
/// compares types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Regions(pub(crate) u32);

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
    pub policy: Option<Policy>,
    pub domains: DomainSet,
}

impl Qualification {
    /// The bare carrier: no policy and no declared domain.
    pub const NONE: Self = Self {
        policy: None,
        domains: DomainSet::EMPTY,
    };

    pub const fn of_policy(policy: Policy) -> Self {
        Self {
            policy: Some(policy),
            domains: DomainSet::EMPTY,
        }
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
    len: u8,
    members: [(u32, u32, u32); Self::CAPACITY],
}

/// A primitive byte domain actually used on this descriptor carrier. The
/// reader has checked the complete declaration; lowering retains its identity
/// and predicate beside every place and callable header that carries it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SourceByteDomain {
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
        self.members[..usize::from(self.len)].contains(&domain.coordinates())
    }

    /// Whether every member of this set is a member of `other`.
    pub fn is_subset_of(&self, other: &Self) -> bool {
        self.members().all(|domain| other.contains(domain))
    }

    /// This set with `domain` added: `None` when it is already a member or
    /// the set is full.
    pub fn with(mut self, domain: DomainInstance) -> Option<Self> {
        let count = usize::from(self.len);
        if self.contains(domain) || count == Self::CAPACITY {
            return None;
        }
        let key = domain.coordinates();
        let position = self.members[..count].partition_point(|member| *member < key);
        self.members.copy_within(position..count, position + 1);
        self.members[position] = key;
        self.len += 1;
        Some(self)
    }

    /// This set with `domain` removed: `None` when it is not a member.
    pub fn without(mut self, domain: DomainInstance) -> Option<Self> {
        let count = usize::from(self.len);
        let position = self.members[..count]
            .iter()
            .position(|member| *member == domain.coordinates())?;
        self.members.copy_within(position + 1..count, position);
        self.members[count - 1] = (0, 0, 0);
        self.len -= 1;
        Some(self)
    }
}

/// An arithmetic policy a type can carry, or a suffixed operator selects for
/// one operation. `Exact` is no policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Policy {
    /// Overflow reduces modulo the carrier.
    Wrapping,
    /// Overflow clamps to the carrier's bounds.
    Saturating,
    /// The operation is its own `Trap` site under the primitive's exact
    /// crash predicate, and on normal return computes the exact result
    /// (numeric_values.md, "Overflow policies").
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
    /// The bare scalar carrier, with no domain.
    pub const fn plain(scalar_type: ScalarType) -> Self {
        Self::Scalar(scalar_type, Qualification::NONE)
    }

    /// The bare record carrier, with no domain and no region.
    pub const fn record(record: StructuralTypeId) -> Self {
        Self::Record(record, Qualification::NONE, Regions::NONE)
    }

    /// The regions a record type's views are valid for; none for anything
    /// else.
    pub const fn regions(self) -> Regions {
        match self {
            Self::Record(_, _, regions) => regions,
            Self::Scalar(..) | Self::Rigid(_) => Regions::NONE,
        }
    }

    /// This type with its regions erased, as the lowered form sees it:
    /// lowering compares carriers and domains, never regions, which the
    /// reader has already judged.
    pub const fn erased(self) -> Self {
        match self {
            Self::Record(record, qualification, _) => {
                Self::Record(record, qualification, Regions::NONE)
            }
            other => other,
        }
    }

    /// The scalar a value of this type is stored as, whatever it carries.
    pub const fn scalar(self) -> Option<ScalarType> {
        match self {
            Self::Scalar(scalar_type, _) => Some(scalar_type),
            Self::Record(..) | Self::Rigid(_) => None,
        }
    }

    /// The domains this type carries; a rigid type parameter carries none.
    pub const fn qualification(self) -> Qualification {
        match self {
            Self::Scalar(_, qualification) | Self::Record(_, qualification, _) => qualification,
            Self::Rigid(_) => Qualification::NONE,
        }
    }

    /// This type's carrier with `qualification` in place of its own; a rigid
    /// type parameter has no qualified form.
    pub const fn qualified(self, qualification: Qualification) -> Option<Self> {
        match self {
            Self::Scalar(scalar_type, _) => Some(Self::Scalar(scalar_type, qualification)),
            Self::Record(record, _, regions) => Some(Self::Record(record, qualification, regions)),
            Self::Rigid(_) => None,
        }
    }

    /// The arithmetic policy this type carries, if it carries one.
    pub const fn policy(self) -> Option<Policy> {
        self.qualification().policy
    }

    /// How a value of this type is declared on the lowered form, when it is
    /// a value there and not a place: its declared type, and the rigid type
    /// that declaration stands in for.
    pub const fn declared(self) -> Option<(ScalarType, Option<RigidType>)> {
        match self {
            Self::Scalar(scalar_type, _) => Some((scalar_type, None)),
            Self::Rigid(rigid) => Some((RigidType::DECLARED_AS, Some(rigid))),
            Self::Record(..) => None,
        }
    }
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
    pub identity: String,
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
    pub requires: Vec<Proposition>,
    /// The record is `LayoutStorage<T, Policy>` storage: its bytes follow a
    /// selected plan and a byte view can observe all of them, padding
    /// included. Construction therefore zeroes the storage before storing
    /// its fields, as `let x: T;` followed by field stores does, so no byte
    /// is left without contents (constants.md: "Semantically unobservable
    /// padding is emitted as zero").
    pub authored_layout: bool,
    /// The declaration's `[erased]` fields and payload fields, outside
    /// `shape`: an erased binding "remains in checking and semantic identity
    /// but contributes no runtime field, address, read, or cleanup"
    /// (contracts.md, "Explicit erased bindings"), and "Erased fields need not
    /// enter the executable structural-type graph". So no place, store, claim
    /// or layout ever names one; lowering gives each its Terminal Psi row
    /// with erased relevance (`ErasedField`).
    pub erased: Vec<ErasedField>,
}

/// One `[erased]` field or payload field of a data type (`RecordType::erased`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ErasedField {
    /// Unique in the module, minted with the relevant fields' identities.
    pub id: StructuralFieldId,
    pub identity: String,
    /// The text of the field's exact normalized type identity, which is all
    /// Terminal Psi keeps of its type (`StructuralFieldType::Erased`).
    pub type_identity: String,
    /// The plain scalar type of the term a literal supplies for it, or the
    /// erased Boolean that stands for evidence (`evidence`).
    pub value_type: ValueType,
    /// The field holds evidence of data indexed by values. What it is
    /// evidence of is the mathematical signature's to check
    /// (`read::families`); a running machine passes it as a witness nothing
    /// reads.
    pub evidence: bool,
    /// True when this erased field stands for an independent runtime-capable
    /// `Value` binder of the data declaration (`data Index<Limit: u32>`),
    /// rather than an authored `[erased]` field. Construction supplies it
    /// from the type application's argument rather than a literal field.
    pub value_index: bool,
    /// The case whose payload it belongs to, or `None` for a record field.
    pub case: Option<usize>,
    /// Its position among the authored members of its record or payload,
    /// relevant ones included, so the declaration keeps authored order.
    pub position: usize,
}

/// The source declaration's selected ordinary consumer. Discovery closes its
/// body with the other callees before this record is lowered to Terminal Psi.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordCleanup {
    pub declaration_identity: String,
    pub machine: MachineId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StorageShape {
    /// Boundary-supplied contents have nominal identity but no authored fields.
    Opaque,
    BorrowingOpaque {
        lifetime_count: std::num::NonZeroU32,
    },
    /// Runtime storage of a rigid type parameter, not its logical type witness.
    /// Whole transport preserves its unknown contents; no layout follows.
    TypeParameter(terminal_check_tables::values::RigidType),
    Record(Vec<RecordField>),
    Sum(Vec<CaseType>),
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
    AtomicCell(semantic_vocabulary::AtomicCellType),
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
    /// A fixed array's length belongs to its type, not to stored contents.
    /// Symbolic extents retain their owning invocation and exact input.
    pub(crate) fn fixed_array_extent(&self) -> Option<terminal_psi::ArrayExtent> {
        match self {
            Self::FixedArray { length, .. } => Some(*length),
            _ => None,
        }
    }

    /// Select the observation whose source is the receiver's actual storage.
    pub(crate) fn length_operation(
        &self,
    ) -> Option<fn(terminal_psi::StructuralArgument) -> terminal_psi::OperationKind> {
        match self {
            Self::FixedArray { .. } => {
                Some(|source| terminal_psi::OperationKind::FixedArrayLength { source })
            }
            _ => self.descriptor_length_operation(),
        }
    }

    pub(crate) fn descriptor_length_operation(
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

pub(crate) fn source_multiplicity(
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
    pub identity: String,
    pub fields: Vec<RecordField>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordField {
    /// Unique in the module, so a projection is one `(parent, field)` pair.
    pub id: StructuralFieldId,
    pub identity: String,
    pub value_type: ValueType,
    /// The primitive byte predicates of a byte view field in a domain, which
    /// the lowered form carries on the field's type; empty for every other
    /// field (`read::bytes`, `byte_view_domains`).
    pub byte_predicates: semantic_vocabulary::ByteSequencePredicateSet,
}

/// A private omitted may-ceiling is inferred. Public interfaces and
/// requirements publish false when omitted; a written false stays explicit.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OperationalCeilings {
    pub suspension: Option<bool>,
    pub blocking: Option<bool>,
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

mod content_contracts;
pub use content_contracts::{ContentEquation, ProjectedContent};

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
    /// Callers contribute to these machines' inferred preconditions. Source
    /// closure preparation supplies the complete sorted set; other forms keep
    /// ordinary argument observations when that information is unavailable.
    pub inferred_inputs: Option<&'a [MachineId]>,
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
            ensures: self.ensures.clone(),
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

/// A machine body: slot types (formals first, then locals in binding order)
/// and its statements in authored order.
#[derive(Debug, Clone, PartialEq)]
pub struct Body {
    pub assembly_target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub slots: Vec<ValueType>,
    pub statements: Vec<Statement>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Statement {
    /// Reserve this region's private register slot. Its first write supplies its value.
    AssemblyRegister { slot: usize },
    /// The catalog supplies the operation's service authority (if any). Its
    /// source identity contributes to the caller's reach and the same applied
    /// service owns the published register/port/control operation.
    RegisterAccess {
        operation: language_core::inline_assembly::AsmRegisterOperation,
        inputs: Vec<Expression>,
        source_service: Option<semantic_vocabulary::ServiceReachId>,
        service: Option<semantic_vocabulary::ServiceId>,
        source: SourceOrigin,
    },
    /// Load (`lgdt`) or store (`sgdt`) the 10-byte global descriptor table
    /// register through a checked `[u8; 10]` borrow under `MachineControl`.
    GlobalDescriptorTable {
        operation: language_core::inline_assembly::AsmGlobalDescriptorTableOperation,
        operand: Expression,
        access: language_core::ReferenceAccess,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
        source: SourceOrigin,
    },
    /// Transfer to the next assembly block. Its predicates refer to the
    /// incoming slots in order; lowering binds them to the actual edge.
    AssemblyAdjacent {
        slots: Vec<(usize, language_core::inline_assembly::AsmRegisterView)>,
        requires: Vec<Proposition>,
        label: String,
        source: SourceOrigin,
    },
    /// Inline checked assembly CFG (`asm { ... }`). Block `requires` and
    /// `ensures` propositions use `scalar_clause_slots` (`ValueId(k + 1)`) and
    /// `structural_clause_slots` (`PlaceId(k + 1)`).
    AssemblyGraph {
        scratch_slots: Vec<usize>,
        scalar_clause_slots: Vec<usize>,
        structural_clause_slots: Vec<usize>,
        blocks: Vec<AssemblyGraphBlock>,
        source: SourceOrigin,
    },
    /// Evaluate `value` and bind `slot` to it: a local's initializer, or an
    /// assignment of a whole value, which rebinds the slot. A scalar slot
    /// names the value from then on; a record slot names the fresh root that
    /// holds the assigned value, which is how the current pipeline lowers
    /// `r = other;` on a record local. Every arm completes the machine, so
    /// the statements of a body lie on one spine and a slot has one binding
    /// at each of them.
    Bind { slot: usize, value: Expression },
    /// Save the address of a borrowed dispatch subject before later operands run.
    Observe { slot: usize, value: Expression },
    /// Capture an existing reference binding without reading or copying its
    /// referent. Both slots retain the same storage and access authority.
    CaptureReference { slot: usize, original: usize },
    /// `let x [erased]: T = term;`: the slot names `term` and nothing is
    /// evaluated. contracts.md, "Explicit erased bindings": the binding "may
    /// supply proof computation or static authorization; it cannot determine
    /// runtime data or control." `term` is a literal or a slot, the forms
    /// with no formation condition of their own (contracts.md, "Total
    /// arithmetic": "Exact operations discharge representability before
    /// formation"); the reader refuses any other initializer.
    Witness { slot: usize, term: Expression },
    /// `let x: T;`: a local declared without an initializer.
    ///
    /// A data local is zero-established: its storage holds the zero
    /// representation, a record's scalar fields zero and a sum its first
    /// declared case with a zeroed payload
    /// (`wiki/spec/language/data_and_literals.md`: "The ordinary zero
    /// representation of a sum selects the first declared case and a
    /// recursively zeroed payload."). It is an established value when the
    /// zero satisfies the type's `requires`; otherwise the type is gated
    /// and the storage may not be observed before a store establishes it
    /// (`wiki/spec/language/dependent_values.md`: "If zero satisfies the
    /// default domain, the value is zero-constructible. Otherwise the type
    /// is gated: construction or checked qualification must establish the
    /// domain before observation.").
    ///
    /// A scalar local is zero-constructed by the same rule
    /// (`local-without-initializer`): its storage holds zero, which is an
    /// established value because every scalar type served here (`i8`..`u64`,
    /// `bool`) admits zero. A constrained scalar type is refused by the
    /// reader, so no gated scalar reaches lowering. A scalar slot declared
    /// this way is a storage home, not an SSA value: it is written by
    /// `Store` with an empty path and read through its place.
    ///
    /// `home` is, for a scalar slot, the text identity of its type as the
    /// typed trees render it. Terminal Psi declares the primitive type of
    /// such a home with an interned text identity, as it does a record's
    /// (`RecordType::identity`); lowering copies it there and nothing
    /// compares it. A record slot has `None`: its `RecordType` holds its own.
    Declare {
        slot: usize,
        home: Option<String>,
        source: SourceOrigin,
    },
    /// End the nominal wrapper at a complete consuming pattern. The following
    /// field bindings transfer its components under ordinary ownership rules.
    Decompose { subject: Expression },
    /// Capture the existing destination expression as a place, then evaluate
    /// `value` and store it there. Field and index expressions retain the
    /// same meaning as in a read or loan; no second destination path exists.
    /// `wiki/spec/language/state_contracts.md`: "Assignments first capture
    /// their destination place ... They then evaluate the right-hand side".
    /// A destination made of a slot and fields has nothing to evaluate.
    Store {
        /// The primitive storage identity when this use requires an owned scalar
        /// slot to occupy one place from its binding through a control-flow join.
        slot_home: Option<String>,
        destination: Expression,
        value: Expression,
        source: SourceOrigin,
    },
    /// Evaluate once for effect. The source marker permits discarding a normal
    /// result; a checked non-returning evaluation produces no result to discard.
    Evaluate {
        expression: Expression,
        discards_result: bool,
    },
    /// `transition subject { S::A { .. } -> x  S::B -> y  _ -> z }` over a
    /// sum: the subject is observed once and exactly the selected arm runs
    /// (`wiki/spec/language/patterns.md`: "A dispatch evaluates its subject
    /// once, tests alternatives in authored order, and executes only the
    /// selected arm."). Every arm completes the machine, so nothing follows
    /// the statement. `subject` names storage and is not copied. Each arm is
    /// a case position and its optional field test. Repeated cases retain
    /// authored order; `default` takes both unnamed tags and failed field
    /// tests. A case with no complete alternative or fallback is an error that
    /// lowering reports where it builds the terminator.
    Dispatch {
        subject: Expression,
        arms: Vec<(CaseSelector, Target, SourceOrigin)>,
        default: Option<(Target, SourceOrigin)>,
        source: SourceOrigin,
    },
    /// An arm that completes the current invocation.
    Arm {
        guard: ArmGuard,
        target: Target,
        source: SourceOrigin,
    },
}

impl Statement {
    /// An intentional discard in a synthesized body, with the same custody
    /// obligations as the source `_ =` marker.
    #[cfg(any(test, feature = "test-support"))]
    pub fn discard(expression: Expression) -> Self {
        Self::Evaluate {
            expression,
            discards_result: true,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct AssemblyGraphBlock {
    pub label: String,
    pub requires: Vec<Proposition>,
    pub statements: Vec<Statement>,
    pub ensures: Vec<Proposition>,
    pub exit: AssemblyGraphExit,
    pub source: SourceOrigin,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssemblyGraphExit {
    Fallthrough,
    Jump(usize),
    ZeroFlag {
        zf_slot: usize,
        target: usize,
        when_set: bool,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum ArmGuard {
    Always,
    When(Expression),
    /// The checker must prove the condition on all remaining arrivals.
    Final(Expression),
}

impl ArmGuard {
    pub fn condition(&self) -> Option<&Expression> {
        match self {
            Self::Always => None,
            Self::When(condition) | Self::Final(condition) => Some(condition),
        }
    }

    pub fn closes_dispatch(&self) -> bool {
        !matches!(self, Self::When(_))
    }
}

/// What an arm completes the machine with.
#[derive(Debug, Clone, PartialEq)]
pub enum Target {
    /// Return the value established in an assembly register. Target admission
    /// checks that the selected calling plan returns its scalar in this view.
    AssemblyReturn(language_core::inline_assembly::AsmRegisterView, Expression),
    /// A value, or a terminal call whose result completes the machine.
    Value(Expression),
    /// Unit completion (`{}` arm).
    Unit,
    /// A crash with its cause: a no-successor exit, not a completion.
    /// `wiki/spec/terminal-psi/calls_and_outcomes.md`: "`Trap` and `Abort`
    /// are closed causes on distinct no-successor terminators."
    Crash(CrashCause),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Expression {
    /// Source acknowledgements survive primitive folding until position checking.
    pub call_context: Option<terminal_psi::CallAcknowledgement>,
    pub kind: ExpressionKind,
    /// `None` for a Unit result: a call of a Unit machine, or a `match` whose
    /// arms complete with Unit.
    pub result: Option<ValueType>,
    pub source: SourceOrigin,
}

impl Expression {
    pub(crate) fn with_membership_tests(
        mut self,
        tests: impl DoubleEndedIterator<Item = (Expression, DomainInstance)>,
    ) -> Self {
        for (subject, domain) in tests.rev() {
            self = Self {
                call_context: None,
                result: self.result,
                source: self.source,
                kind: ExpressionKind::TestMembership {
                    subject: Box::new(subject),
                    domain,
                    predicate: Box::new(self),
                },
            };
        }
        self
    }

    /// Whether every path through this expression leaves the enclosing
    /// machine via a `crash` or `transition` statement rather than delivering
    /// a value to its enclosing context.
    pub(crate) fn diverges(&self) -> bool {
        match &self.kind {
            ExpressionKind::Block { statements, value } => {
                value.as_deref().is_some_and(Self::diverges)
                    || (value.is_none()
                        && statements.last().is_some_and(|statement| {
                            matches!(
                                statement,
                                Statement::Dispatch { .. }
                                    | Statement::Arm {
                                        guard: ArmGuard::Always | ArmGuard::Final(_),
                                        ..
                                    }
                            )
                        }))
            }
            ExpressionKind::Match { arms, default, .. } => {
                (!arms.is_empty() || default.is_some())
                    && arms.iter().all(|(_, arm)| arm.diverges())
                    && default.as_deref().is_none_or(Self::diverges)
            }
            _ => false,
        }
    }
}

/// Convert a checked clause value into the scalar lane, retaining the
/// declaration and ordered application operands at every node.
pub(crate) fn scalar_clause_value(
    values: Vec<semantic_vocabulary::ClauseValue>,
) -> Option<semantic_vocabulary::ScalarTerm> {
    use semantic_vocabulary::{ClauseCarrier, ClauseOperand, ScalarTerm};
    let mut terms = Vec::<ScalarTerm>::with_capacity(values.len());
    for value in values {
        let ClauseCarrier::Scalar(scalar_type) = value.carrier else {
            return None;
        };
        let term = match value.operand {
            ClauseOperand::Scalar(term) => term,
            ClauseOperand::Application {
                declaration,
                arguments,
            } => {
                let arguments = arguments
                    .into_iter()
                    .map(|position| terms.get(position as usize).cloned())
                    .collect::<Option<Vec<_>>>()?;
                ScalarTerm::DeclarationApplication {
                    declaration,
                    arguments,
                    scalar_type,
                }
            }
            ClauseOperand::Input(_)
            | ClauseOperand::Formal(_)
            | ClauseOperand::MathematicalApplication { .. }
            | ClauseOperand::FloatMeaning(_) => {
                return None;
            }
        };
        terms.push(term);
    }
    terms.pop()
}

#[derive(Debug, Clone, PartialEq)]
pub enum AtomicOperation {
    Access(AtomicAccess),
    Fence(terminal_psi::FenceOrdering),
}

#[derive(Debug, Clone, PartialEq)]
pub struct AtomicAccess {
    pub place: Box<Expression>,
    pub event: terminal_psi::AtomicAccessEvent<usize>,
    pub operands: Vec<Expression>,
    pub result: language_core::atomic::AtomicExpressionResultCustody,
}

impl AtomicOperation {
    pub(crate) fn inputs(&self) -> impl Iterator<Item = &Expression> {
        let (place, operands) = match self {
            Self::Access(access) => (Some(access.place.as_ref()), access.operands.as_slice()),
            Self::Fence(_) => (None, &[][..]),
        };
        place.into_iter().chain(operands)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackedIntegerOperation {
    Unary(semantic_vocabulary::PackedIntegerUnaryOperation),
    Binary(semantic_vocabulary::PackedIntegerBinaryOperation),
}

#[derive(Debug, Clone, PartialEq)]
pub enum ValueIndexExpectation {
    Expression(Expression),
    SameAsSlot(usize),
}

#[derive(Debug, Clone, PartialEq)]
pub enum DescriptorControlOperation {
    ReadTaskRegister {
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
    ReadSegmentSelector {
        register: language_core::descriptor_tables::SegmentRegister,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
    ReloadSegmentDescriptors {
        kind: language_core::descriptor_tables::SegmentReload,
        entries: u16,
        gdt: Box<Expression>,
        selector: Box<Expression>,
        scratch: Box<Expression>,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
    ActivateTaskRegister {
        entries: u16,
        gdt: Box<Expression>,
        task_state: Box<Expression>,
        task_state_access: language_core::ReferenceAccess,
        selector: Box<Expression>,
        scratch: Box<Expression>,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
}

impl DescriptorControlOperation {
    pub(crate) fn source_service(&self) -> semantic_vocabulary::ServiceReachId {
        match self {
            Self::ReadTaskRegister { source_service, .. }
            | Self::ReadSegmentSelector { source_service, .. }
            | Self::ReloadSegmentDescriptors { source_service, .. }
            | Self::ActivateTaskRegister { source_service, .. } => *source_service,
        }
    }

    /// Operand expressions in source evaluation order with whether each is
    /// mutably borrowed by the operation.
    pub(crate) fn inputs(&self) -> Vec<(&Expression, bool)> {
        match self {
            Self::ReadTaskRegister { .. } | Self::ReadSegmentSelector { .. } => Vec::new(),
            Self::ReloadSegmentDescriptors {
                gdt,
                selector,
                scratch,
                ..
            } => vec![
                (gdt.as_ref(), true),
                (selector.as_ref(), false),
                (scratch.as_ref(), true),
            ],
            Self::ActivateTaskRegister {
                gdt,
                task_state,
                task_state_access,
                selector,
                scratch,
                ..
            } => vec![
                (gdt.as_ref(), true),
                (
                    task_state.as_ref(),
                    *task_state_access != language_core::ReferenceAccess::Shared,
                ),
                (selector.as_ref(), false),
                (scratch.as_ref(), true),
            ],
        }
    }
}

/// Resident extent metadata retained from `view_resident_mut` until lowering
/// resolves the two structural domain IDs (`Granted` and `Resident<P, Source>`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReadResidentReference {
    pub extent_carrier: StructuralTypeId,
    pub base: StructuralFieldId,
    pub length: StructuralFieldId,
    pub granted: DomainInstance,
    pub resident: DomainInstance,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ExpressionKind {
    /// Operand indices refer to the event's source evaluation order.
    Atomic(AtomicOperation),
    /// A cataloged value-producing inline assembly read (`in`, `read_cr*`,
    /// `rdmsr`, `pushfq`, system-register reads).
    RegisterAccess {
        operation: language_core::inline_assembly::AsmRegisterOperation,
        inputs: Vec<Expression>,
        source_service: Option<semantic_vocabulary::ServiceReachId>,
        service: Option<semantic_vocabulary::ServiceId>,
    },
    /// Sealed x86 segment-selector and task-register control operations
    /// lowered directly to Terminal Psi descriptor operations.
    DescriptorControl(DescriptorControlOperation),
    /// In the body of a mathematical machine generic over machines, or of
    /// one that calls such a machine: a machine parameter applied to its
    /// arguments, or a generic mathematical machine applied to the machines
    /// passed for its machine parameters and then its arguments. Only the
    /// mathematical signature reads it; it has no operation.
    Applied {
        head: AppliedHead,
        machines: Vec<PassedMachine>,
        arguments: Vec<Expression>,
    },
    /// Apply the supplied implication to fixed subjects without executing a call.
    /// `source` is one of the machine's proof formals, or a named machine
    /// that does no work, a theorem over indexed data, whose citation is a
    /// fact-only invocation. For a named machine `arguments` are the call's
    /// own, one per formal of the machine.
    TheoremApplication {
        source: terminal_psi::TheoremSource,
        arguments: Vec<Expression>,
        /// For a proof formal, the field path each argument reads: empty
        /// for a scalar subject, and a scalar field's path when the
        /// argument names a record formal. Empty for a named machine.
        fields: Vec<Vec<semantic_vocabulary::CanonicalStructuralPathSegment>>,
        /// For a proof formal, the sum formal given each of the applied
        /// contract's sum subjects, in its order. Empty for a named machine.
        sums: Vec<Expression>,
        /// One proof for each of the applied contract's own proof
        /// parameters, such as `inner` in `Step::<inner>(n)`.
        instantiation: Vec<terminal_psi::TheoremSource>,
    },
    /// The enclosing match's already captured place, never its selector again.
    SavedSubject(arena::Handle<crate::source_state::expression::CompletedValueCapture>),
    /// A logical test needs the operand's prior nominal evidence even when
    /// its runtime predicate never reads that operand.
    TestMembership {
        subject: Box<Expression>,
        domain: DomainInstance,
        predicate: Box<Expression>,
    },
    Integer(IntegerValue),
    /// Concrete fixed-width integer literal whose value exceeds compact `i128`/`u128`.
    WideInteger(Box<bignum::BigInt>),
    /// Exact IEEE representation after one rounding at the landing boundary.
    Float(semantic_vocabulary::IeeeFloatValue),
    Boolean(bool),
    /// Ordinary zero construction, with the same establishment and custody
    /// checks as zero-initialized locals. No source expression is evaluated.
    Zero,
    /// A stored exact selection. Construction keeps code and its required
    /// contract; it evaluates no arguments and invokes no body.
    MachineValue {
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
    /// Actual immutable octets established at this expression's operation.
    ByteLiteral(Vec<u8>),
    /// Observe the selected location once, preserving its actual borrow and projection.
    StorageLocation {
        query: terminal_psi::StorageLocationQuery,
        place: Box<Expression>,
        home: Option<String>,
        first_element: Option<StructuralTypeId>,
    },
    /// The selected builtin observation, after evaluating its actual base.
    /// Even a statically known extent cannot erase that evaluation or its
    /// storage use. The observation itself neither moves nor lends backing.
    CollectionMeasure {
        base: Box<Expression>,
        measure: crate::source_state::expression::CollectionMeasure,
    },
    PackedInteger {
        operation: PackedIntegerOperation,
        operands: Vec<Expression>,
    },
    /// Observe the current bytes through the already formed shared loan.
    /// The Boolean result is tied to that exact view, not its whole backing.
    ByteSequencePredicate {
        base: Box<Expression>,
        predicate: semantic_vocabulary::ByteSequencePredicate,
    },
    /// An erased declaration application whose value leaves name body slots.
    ErasedApplication(semantic_vocabulary::ScalarTerm),
    /// A checked scalar computed in its selected target scope.
    ScalarApplication {
        application: semantic_vocabulary::ScalarApplicationId,
    },
    /// One byte of a borrowed byte view, read at `index`. The view is
    /// measured where the byte is read, and the read owes `index < length`
    /// against that measurement (byte_views.md, `ByteSequenceRead`). A byte
    /// of a view is a value and never a place: it is neither assigned nor
    /// lent.
    ByteElement {
        base: Box<Expression>,
        index: Box<Expression>,
        /// The actual byte carrier, retained for address formation as well
        /// as value reads. A callee cannot choose this storage identity.
        element: StructuralTypeId,
    },
    /// A new descriptor over the same shared backing. Missing endpoints
    /// mean zero and the captured descriptor's own length, respectively.
    CollectionSubslice {
        base: Box<Expression>,
        start: Option<Box<Expression>>,
        end: Option<Box<Expression>>,
    },
    /// A shared reference to the whole of the view `base` as `[T; extent]`.
    /// The view's length must equal `extent`; the reference borrows the
    /// view's backing and copies nothing.
    CollectionFixedArray {
        base: Box<Expression>,
        extent: u64,
    },
    /// A view of the captured collection, preserving its elements or presenting
    /// their complete representation. Formation borrows that exact backing and
    /// owns a separate loan occurrence.
    CollectionView {
        base: Box<Expression>,
        access: language_core::ReferenceAccess,
        element: StructuralTypeId,
    },
    Array {
        elements: Vec<Expression>,
    },
    Index {
        base: Box<Expression>,
        index: Box<Expression>,
    },
    /// A formal or local. A scalar slot is the value it holds, or for a
    /// local declared without an initializer a fresh read of its home; a
    /// record slot is the root place it holds.
    Slot(usize),
    /// A value materialized as storage owned by this invocation.
    /// Each evaluation establishes a fresh root for the loan.
    OwnedTemporary {
        occurrence: crate::source_state::expression::ExpressionHandle,
        value: Box<Expression>,
        scalar_home: Option<StructuralTypeId>,
    },
    /// `R { a: x, b: y }`: each operand in authored order, then one atomic
    /// establishment of the record `result` names.
    /// `wiki/spec/terminal-psi/structural_access.md`: "Each operand is
    /// evaluated in authored order before this operation. Establishment is
    /// atomic after all operands are available". Each entry is the field's
    /// position in the record's declaration and its operand; every field
    /// appears exactly once.
    Record {
        package_witnesses: Vec<StructuralTypeId>,
        fields: Vec<(usize, Expression)>,
        erased: Vec<(StructuralFieldId, Expression)>,
    },
    /// `base.field`: the field at this position of the record `base` names.
    /// `wiki/spec/language/expressions.md`: "Dot access remains data-field
    /// projection; it does not select or invoke a machine."
    Field {
        base: Box<Expression>,
        field: usize,
    },
    /// `S::C { p: x }`, `S::C {}` and `S::C`: each payload operand in
    /// authored order, then one atomic establishment of the sum `result`
    /// names as the case at this position. Each entry is the payload field's
    /// position in the case and its operand; every payload field appears
    /// exactly once. `wiki/spec/language/data_and_literals.md`: "Case values
    /// always use their carrier-qualified member path."
    Case {
        case: usize,
        fields: Vec<(usize, Expression)>,
        erased: Vec<(StructuralFieldId, Expression)>,
    },
    /// The payload field at position `field` of case `case` of the sum
    /// `base` names. It is storage that exists only while that case is
    /// selected; whether it is, at this use, is the checker's payload
    /// judgment (`terminal-psi-to-terminal-psi`, `places`), not something stated here.
    Payload {
        base: Box<Expression>,
        case: usize,
        field: usize,
    },
    /// `subject in S::C`: whether the sum `subject` names currently holds
    /// the case at this position. A Boolean.
    IsCase {
        subject: Box<Expression>,
        case: usize,
    },
    /// Evaluate the captured operands from left to right before testing any
    /// row. A single scalar or sum may dispatch directly by its value or tag.
    /// Other rows carry short-circuit predicates over the completed captures.
    /// A written wildcard supplies the default. Otherwise the checker must
    /// prove the final test for every remaining arrival.
    Match {
        subjects: Vec<MatchOperand>,
        arms: Vec<(Selector, Expression)>,
        default: Option<Box<Expression>>,
    },
    /// A block-valued dispatch arm: its statements in order, then `value`,
    /// whose result is the block's; `None` is the Unit value. The slots the
    /// statements bind leave scope with the arm, which ends their storage on
    /// its edge out of the dispatch
    /// (`wiki/spec/language/expressions.md`: "A block introduces local scope
    /// and cleanup edges, not a new machine declaration").
    Block {
        statements: Vec<Statement>,
        value: Option<Box<Expression>>,
    },
    /// Both operands, left then right, then the operation under its selected
    /// policy. A suffix selects a policy even when the result is bare.
    Strict {
        operation: Strict,
        policy: Option<Policy>,
        left: Box<Expression>,
        right: Box<Expression>,
    },
    Not(Box<Expression>),
    BitwiseNot(Box<Expression>),
    /// `operand as T` between two integer carriers, neither carrying a
    /// domain: the operand, then the one exact conversion to `result`.
    /// `wiki/spec/language/domains.md`, "Carrier casts": "`value as T`
    /// changes the carrier through a unique exact compiler-derived
    /// transformation: exact widening, or narrowing with representability
    /// proved. The denoted value does not change."
    Cast(Box<Expression>),
    /// A cast that adds or removes an arithmetic policy and keeps the carrier,
    /// `x as +Wrapping` or `w as -Wrapping`: the operand, whose value is the
    /// result. Only `result` differs from the operand, and only in its
    /// policy, so no operation is emitted and the operand keeps the
    /// operations its own type chose.
    Requalify(Box<Expression>),
    /// Establish predicates of this operand before continuing. A domain
    /// addition proves its declared conditions; exact narrowing proves a
    /// same-format conversion roundtrip. Clauses name one formal ValueId(1)
    /// and ordinary simultaneous substitution binds the actual operand.
    /// Every incoming edge owes the predicate before it becomes available.
    Establish {
        operand: Box<Expression>,
        clauses: Vec<Proposition>,
        /// Extra machine-formal scalar values referenced as `ValueId(2..)`
        /// in `clauses` (such as const width binders in a generic body's cast).
        const_values: Vec<ValueId>,
        /// The condition the cast must establish, for a diagnostic.
        stated: terminal_check_tables::program::EstablishedCondition,
    },
    /// Require that a runtime-indexed record operand's erased value-index
    /// fields equal the destination application's index expressions at this
    /// program point (`generics.md`, "Runtime index identity and storage").
    RequireValueIndices {
        operand: Box<Expression>,
        indices: Vec<(StructuralFieldId, ValueIndexExpectation)>,
    },
    /// `&&` when `conjunction`, else `||`: the right operand runs only when
    /// the left does not decide the result.
    ShortCircuit {
        conjunction: bool,
        left: Box<Expression>,
        right: Box<Expression>,
    },
    /// `@place` or `@mutable place` as the argument for a borrowed formal, the
    /// one position the reader serves it in: the place a slot, or a member
    /// path beneath one, names, lent to the call for the call's duration.
    /// `result` is the referent's type. A borrowed formal named whole as the
    /// argument for another borrowed formal is the same expression, a
    /// reborrow of its referent. `wiki/spec/terminal-psi/loans.md`: "Loan
    /// formation captures a place, not a live selector expression."
    ///
    /// `home` is set when the place is a scalar local that is an SSA value
    /// here: lending it needs storage, so lowering gives it a home holding
    /// its current value first, and this is the text identity of that
    /// home's type, as `Statement::Declare` carries one.
    Borrow {
        access: language_core::ReferenceAccess,
        place: Box<Expression>,
        home: Option<String>,
    },
    /// Sealed access-view establishment (`view`, `view_mut`, `view_resident_mut`).
    /// Borrows the ordinary RAM or resident extent place into the placed `AccessView`
    /// carrier without copying its contents.
    EstablishAccessReference {
        access: language_core::ReferenceAccess,
        place: Box<Expression>,
        resident: Option<ReadResidentReference>,
    },
    /// Cross the existing reference descriptor into its original backing.
    /// This neither moves the referent nor drops the descriptor's loan.
    Referent(Box<Expression>),
    /// A checked call to one of the native trust-boundary declarations in core.
    NativeBorrow {
        operation: language_core::sealed_intrinsics::NativeBorrow,
        operand: Box<Expression>,
        services: Vec<semantic_vocabulary::ServiceReachId>,
    },
    /// Evaluate the selected callable first, then arguments in authored order.
    Call {
        callee: CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
        static_reach_binding: Option<u32>,
        static_reach_arguments: Vec<terminal_psi::static_reach::StaticReachArgument>,
        forwarded_binders: Vec<(u32, u32)>,
        proof_arguments: Vec<ProofSupply>,
        arguments: Vec<Expression>,
        designated: Option<DesignatedOperands>,
    },
}

/// One proof argument of a call: its source and, when that source is a named
/// theorem with proof parameters of its own, one supply for each of them.
#[derive(Debug, Clone, PartialEq)]
pub struct ProofSupply {
    pub source: terminal_psi::TheoremSource,
    pub instantiation: Vec<terminal_psi::TheoremSource>,
}

impl ProofSupply {
    pub fn plain(source: terminal_psi::TheoremSource) -> Self {
        Self {
            source,
            instantiation: Vec::new(),
        }
    }
}

/// What a mathematical application applies (`ExpressionKind::Applied`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AppliedHead {
    /// A type supplied as a term of a universe, with no machine or value arguments.
    Type(ValueType),
    /// The projection from a mathematical quotient's carrier to its class.
    Project(StructuralTypeId),
    /// A machine parameter of the machine whose body this is.
    Parameter(symbols::SymbolHandle),
    /// A generic mathematical machine.
    Machine(MachineId),
}

/// A machine passed for a machine parameter of a generic mathematical
/// machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PassedMachine {
    /// A machine parameter of the machine whose body this is.
    Parameter(symbols::SymbolHandle),
    /// A concrete mathematical machine: its definition.
    Machine(MachineId),
}

/// The code operand remains separate from every explicit argument. A selected
/// value is authenticated against its retained public contract, never replaced
/// by one named body for checking or execution.
#[derive(Debug, Clone, PartialEq)]
pub enum CallTarget {
    Machine(MachineId),
    Selected {
        callable: Box<Expression>,
        contract: semantic_vocabulary::CallableContractId,
    },
    Boundary {
        boundary: semantic_vocabulary::BoundaryMachineId,
        installed_interrupt: Option<usize>,
    },
}

impl CallTarget {
    pub fn operand(&self) -> Option<&Expression> {
        match self {
            Self::Selected { callable, .. } => Some(callable),
            Self::Machine(_) | Self::Boundary { .. } => None,
        }
    }
}

impl From<MachineId> for CallTarget {
    fn from(machine: MachineId) -> Self {
        Self::Machine(machine)
    }
}

pub use crate::publication::DesignatedOperands;

/// The operand's completed identity is in scope in every row of this match.
#[derive(Debug, Clone, PartialEq)]
pub struct MatchOperand {
    pub capture: arena::Handle<crate::source_state::expression::CompletedValueCapture>,
    pub value: Expression,
}

/// What one arm of a value-position `match` selects.
#[derive(Debug, Clone, PartialEq)]
pub enum Selector {
    /// The case at this position of the sum the subject names.
    Case(CaseSelector),
    /// A value pattern on a scalar subject: the arm runs when the subject
    /// equals it (patterns.md: "Scalars use value patterns"). Always an
    /// `Integer` or `Boolean` literal of the subject's carrier, so it has no
    /// operand, storage use or call for a walker to visit.
    Value(Expression),
    /// A Boolean condition in authored arm order. A record arm can project
    /// its saved subject here. A subjectless arm evaluates only the condition.
    Guard(Expression),
}

impl Selector {
    /// The case this arm selects, when the subject is a sum.
    pub fn case(&self) -> Option<usize> {
        match self {
            Self::Case(selector) => Some(selector.case),
            Self::Value(_) | Self::Guard(_) => None,
        }
    }

    /// The expression tested before an arm runs. A case predicate is read
    /// only inside that case's selected payload namespace.
    pub fn test(&self) -> Option<&Expression> {
        match self {
            Self::Case(selector) => selector.condition.as_deref(),
            Self::Value(value) | Self::Guard(value) => Some(value),
        }
    }
}

/// One case alternative, with its optional projected-value predicate. A tag
/// alone covers its case; a conditional alternative can still fall through
/// to a later alternative for that same case or the wildcard.
#[derive(Debug, Clone, PartialEq)]
pub struct CaseSelector {
    pub case: usize,
    pub condition: Option<Box<Expression>>,
}

impl CaseSelector {
    pub fn tag(case: usize) -> Self {
        Self {
            case,
            condition: None,
        }
    }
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
