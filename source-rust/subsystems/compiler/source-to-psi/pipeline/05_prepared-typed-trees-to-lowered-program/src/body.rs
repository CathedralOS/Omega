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

mod content_contracts;
mod expressions;
pub(crate) mod inhabitation;
pub(crate) mod outcome;
mod signatures;
mod statements;

pub use content_contracts::{ContentEquation, ProjectedContent};
pub(crate) use expressions::scalar_clause_value;
pub use expressions::{
    AppliedHead, AtomicAccess, AtomicOperation, CallTarget, CaseSelector, CollectionContract,
    DescriptorControlOperation, DesignatedOperands, Expression, ExpressionKind, MatchOperand,
    PackedIntegerOperation, PassedMachine, ProofSupply, ReadResidentReference, Selector,
    ValueIndexExpectation,
};
pub use signatures::{
    Axis, Borrowed, BorrowedReferent, OperationalCeilings, RankRange, Ranking, RuntimeMembership,
    RuntimeMembershipSubject, Signature, Termination, formal_values,
};
pub(crate) use signatures::{FormalValueShape, Signatures, formal_value_ids};
pub use statements::{ArmGuard, AssemblyGraphBlock, AssemblyGraphExit, Body, Statement, Target};

use semantic_vocabulary::{
    MachineId, Proposition, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use terminal_check_tables::values::RigidType;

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
    /// Mathematical type of an explicitly typed evidence field, when present.
    pub mathematical_type: Option<crate::source_state::mathematical::MathematicalTypeHandle>,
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
