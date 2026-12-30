// Defines the structural type catalog for Terminal Psi: `StructuralTypeDeclaration`,
// `StructuralTypeShape`, `StructuralCaseDeclaration`, `StructuralFieldDeclaration`, and
// `StructuralReferentIdentity`. Each declaration pairs a module-local `StructuralTypeId`
// with its interned identity, ownership and cleanup flags (`multiplicity`,
// `owns_linear_claim`, `has_erased_lifetimes`, `nominal_cleanup`), optional
// `quotient_carrier` / `scalar_restriction`, declaration-owned `requires` clauses, and
// its `StructuralTypeShape`.

// Scope boundary: this module models target-neutral structural shapes, ownership flags,
// and catalog queries. Physical byte offsets, alignment padding, and ABI register
// assignments belong to `psi-to-code` (except `TargetSum`, which retains an authored
// target layout policy).

// Provenance: field representations live in `fields.rs`, catalog and transitive-borrow
// queries in `queries.rs`, compact zero-sentinel sum eligibility in `home_layout.rs`,
// portable cross-module proposition digests in `portable_propositions.rs`, atomic
// compare-exchange outcome checks in `atomic_outcomes.rs`, and public shape-matching
// macros in `patterns.rs`.

mod atomic_outcomes;
mod fields;
mod home_layout;
mod patterns;
pub mod portable_propositions;
mod queries;
#[cfg(test)]
mod tests;

pub use atomic_outcomes::{atomic_once_outcome_cases, atomic_once_result_is_plain};
pub use fields::{ByteSequenceCarrier, StructuralFieldType};
pub use home_layout::{
    ZeroSentinelSumInfo, sum_uses_zero_sentinel_by, sum_zero_sentinel_info,
    sum_zero_sentinel_info_by, sum_zero_sentinel_total_integer_by,
};
pub use portable_propositions::{
    hash_proposition_for_commitment, hash_structural_path_for_commitment,
    portable_proposition_digest,
};
pub use queries::*;

use crate::TerminalIdentityIndex;
use language_core::BindingRelevance;
use semantic_vocabulary::{ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralTypeDeclaration {
    /// Exact source owner; absent for compiler-generated declarations.
    pub declaration_identity: TerminalIdentityIndex,
    pub quotient_carrier: Option<StructuralTypeId>,
    pub id: StructuralTypeId,
    pub identity: TerminalIdentityIndex,
    /// This declaration's intrinsic root debt, independent of its
    /// declared multiplicity and claims retained in owned components.
    pub owns_linear_claim: bool,
    pub multiplicity: crate::StructuralMultiplicity,
    pub no_code_affine_cleanup: bool,
    pub descriptor_cleanup: bool,
    /// Whether this record, sum, or mixed declaration carries at least one
    /// declared lifetime parameter that does not appear in any runtime
    /// reference/view field (such as a foreign retention token `Pending<'a>`).
    /// Moving it preserves its retained loan dependencies until disposal.
    pub has_erased_lifetimes: bool,
    pub nominal_cleanup: Option<crate::NominalCleanupSelection>,
    pub shape: StructuralTypeShape,
    pub scalar_restriction: Option<StructuralFieldType>,
    /// The data declaration's `requires` clauses, in authored order:
    /// the declaration-owned requirement every construction and
    /// scalar-field replacement proves and every validated read
    /// instantiates (structural_access.md, "Complete record
    /// construction"). A clause names the declaration's own fields
    /// by `StructuralFieldId`, with `self` as place 1, and its cases
    /// by `StructuralCaseId`. Empty for every type of a module
    /// whose producer proves them elsewhere; only a record or a sum
    /// declares any.
    pub requires: Vec<semantic_vocabulary::Proposition>,
}

impl StructuralTypeDeclaration {
    pub const fn is_copyable(&self) -> bool {
        matches!(
            self.multiplicity,
            crate::StructuralMultiplicity::Unrestricted
        )
    }

    pub fn is_float_class_shape(&self) -> bool {
        let StructuralTypeShape::Sum { cases } = &self.shape else {
            return false;
        };
        let [nan, infinity, normal, subnormal, zero] = cases.as_slice() else {
            return false;
        };
        nan.fields.is_empty()
            && [infinity, normal, subnormal, zero].iter().all(|case| {
                matches!(case.fields.as_slice(), [field] if !field.relevance.is_erased()
                && field.field_type == StructuralFieldType::Scalar(ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)))
            })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralReferentIdentity {
    pub id: StructuralTypeId,
    pub identity: TerminalIdentityIndex,
    pub foreign_descriptor: bool, // True when this external referent is represented as a descriptor (slice/view).
    pub abstract_opaque: bool, // True when the referent's layout is intentionally hidden from the module.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralTypeShape {
    /// A nominal value supplied across an admitted boundary. It has no
    /// guest-visible fields or implied storage geometry; moving it
    /// preserves the supplying host's identity, rather than constructing
    /// an empty record with the same name.
    Opaque,
    /// The value owns hidden contents bounded by these declared lifetime
    /// parameters. Moving it transfers its existing loan dependencies; it
    /// supplies neither a reference nor a way to inspect those contents.
    BorrowingOpaque {
        lifetime_count: std::num::NonZeroU32,
    },
    Reference {
        referent: StructuralTypeId,
        access: crate::StructuralAccess,
    },
    PrimitiveScalar(ScalarType),
    ByteSequence(ByteSequenceCarrier),
    ElementView {
        element: StructuralTypeId,
        access: Option<crate::StructuralAccess>,
    },
    Record {
        fields: Vec<StructuralFieldDeclaration>,
        storage: crate::StructuralRecordStorage,
    },
    FixedArray {
        element: StructuralTypeId,
        length: crate::ArrayExtent,
    },
    Sum {
        cases: Vec<StructuralCaseDeclaration>,
    },
    Mixed {
        fields: Vec<StructuralFieldDeclaration>,
        cases: Vec<StructuralCaseDeclaration>,
    },
    /// An authored sum retains the application required to obtain its physical
    /// tag and payload regions for the selected target.
    TargetSum {
        storage: crate::StructuralSumStorage,
        fields: Vec<StructuralFieldDeclaration>,
        cases: Vec<StructuralCaseDeclaration>,
    },
    AtomicCell(semantic_vocabulary::AtomicCellType),
    /// A checking form retains this exact source type parameter. Its
    /// contents and geometry remain unknown until specialization.
    TypeParameter,
}

impl StructuralTypeShape {
    /// Access records describe other storage even when their fields are plain scalars.
    pub fn is_access_record(&self) -> bool {
        use crate::StructuralRecordStorage;
        let Self::Record { storage, .. } = self else {
            return false;
        };
        match storage {
            StructuralRecordStorage::AccessView(_) | StructuralRecordStorage::Accessor(_) => true,
            StructuralRecordStorage::Packed
            | StructuralRecordStorage::FiniteFamily
            | StructuralRecordStorage::Authored(_)
            | StructuralRecordStorage::TargetLayout(_) => false,
        }
    }

    pub fn fixed_range_element(&self, start: u64, end: u64) -> Option<StructuralTypeId> {
        if let Self::FixedArray {
            element,
            length: crate::ArrayExtent::Literal(length),
        } = self
            && start <= end
            && end <= *length
        {
            Some(*element)
        } else {
            None
        }
    }

    pub fn cases(&self) -> &[StructuralCaseDeclaration] {
        match self {
            Self::Sum { cases } | Self::Mixed { cases, .. } | Self::TargetSum { cases, .. } => {
                cases
            }
            Self::Opaque
            | Self::BorrowingOpaque { .. }
            | Self::Reference { .. }
            | Self::PrimitiveScalar(_)
            | Self::ByteSequence(_)
            | Self::ElementView { .. }
            | Self::Record { .. }
            | Self::FixedArray { .. }
            | Self::AtomicCell(_)
            | Self::TypeParameter => &[],
        }
    }

    /// The ordinary tag is the only storage of a one-case sum when every
    /// payload is an empty packed record. Payload ownership is unchanged.
    pub fn sole_case_tag<'a>(
        &self,
        lookup: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>,
    ) -> Option<ScalarType> {
        let Self::Sum { cases } = self else {
            return None;
        };
        let [case] = cases.as_slice() else {
            return None;
        };
        for field in &case.fields {
            let payload = lookup(field.field_type.as_structural()?)?;
            if !matches!(&payload.shape, Self::Record {
                fields, storage: crate::StructuralRecordStorage::Packed,
            } if fields.is_empty())
            {
                return None;
            }
        }
        Some(self.zero_case()?.1)
    }

    /// The case established by an all-zero image. A pending policy has not
    /// supplied its target's tag mapping and cannot establish a case.
    pub fn zero_case(&self) -> Option<(&StructuralCaseDeclaration, ScalarType)> {
        use semantic_vocabulary::{IntegerSign, IntegerType};
        let (ordinal, sign, bits) = match self {
            Self::Sum { .. } | Self::Mixed { .. } => (0, IntegerSign::Signed, 32),
            Self::TargetSum {
                storage: crate::StructuralSumStorage::Resolved(geometry),
                ..
            } => {
                let bytes = u16::try_from(geometry.tag.byte_size).ok()?;
                (
                    geometry.case_for_tag(0)?,
                    IntegerSign::Unsigned,
                    bytes.checked_mul(8)?,
                )
            }
            Self::TargetSum {
                storage: crate::StructuralSumStorage::Target(_),
                ..
            }
            | Self::Opaque
            | Self::BorrowingOpaque { .. }
            | Self::Reference { .. }
            | Self::PrimitiveScalar(_)
            | Self::ByteSequence(_)
            | Self::ElementView { .. }
            | Self::Record { .. }
            | Self::FixedArray { .. }
            | Self::AtomicCell(_)
            | Self::TypeParameter => return None,
        };
        Some((
            self.cases().get(ordinal)?,
            ScalarType::Integer(IntegerType::new(sign, bits).ok()?),
        ))
    }

    pub fn cases_mut(&mut self) -> &mut [StructuralCaseDeclaration] {
        match self {
            Self::Sum { cases } | Self::Mixed { cases, .. } | Self::TargetSum { cases, .. } => {
                cases
            }
            Self::Opaque
            | Self::BorrowingOpaque { .. }
            | Self::Reference { .. }
            | Self::PrimitiveScalar(_)
            | Self::ByteSequence(_)
            | Self::ElementView { .. }
            | Self::Record { .. }
            | Self::FixedArray { .. }
            | Self::AtomicCell(_)
            | Self::TypeParameter => &mut [],
        }
    }

    pub fn fields_with_case(
        &self,
    ) -> impl Iterator<
        Item = (
            Option<&StructuralCaseDeclaration>,
            &StructuralFieldDeclaration,
        ),
    > {
        let fields = match self {
            Self::Record { fields, .. }
            | Self::Mixed { fields, .. }
            | Self::TargetSum { fields, .. } => fields.as_slice(),
            Self::Opaque
            | Self::BorrowingOpaque { .. }
            | Self::Reference { .. }
            | Self::PrimitiveScalar(_)
            | Self::ByteSequence(_)
            | Self::ElementView { .. }
            | Self::FixedArray { .. }
            | Self::Sum { .. }
            | Self::AtomicCell(_)
            | Self::TypeParameter => &[],
        };
        fields.iter().map(|field| (None, field)).chain(
            self.cases()
                .iter()
                .flat_map(|case| case.fields.iter().map(move |field| (Some(case), field))),
        )
    }

    pub fn fields(&self) -> impl Iterator<Item = &StructuralFieldDeclaration> {
        self.fields_with_case().map(|(_, field)| field)
    }

    pub fn fields_mut(&mut self) -> impl Iterator<Item = &mut StructuralFieldDeclaration> {
        let (fields, cases): (
            &mut [StructuralFieldDeclaration],
            &mut [StructuralCaseDeclaration],
        ) = match self {
            Self::Record { fields, .. } => (fields, &mut []),
            Self::Sum { cases } => (&mut [], cases),
            Self::Mixed { fields, cases } | Self::TargetSum { fields, cases, .. } => {
                (fields, cases)
            }
            Self::Opaque
            | Self::BorrowingOpaque { .. }
            | Self::Reference { .. }
            | Self::PrimitiveScalar(_)
            | Self::ByteSequence(_)
            | Self::ElementView { .. }
            | Self::FixedArray { .. }
            | Self::AtomicCell(_)
            | Self::TypeParameter => (&mut [], &mut []),
        };
        fields
            .iter_mut()
            .chain(cases.iter_mut().flat_map(|case| &mut case.fields))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralCaseDeclaration {
    /// Exact source owner; absent for compiler-generated declarations.
    pub declaration_identity: TerminalIdentityIndex,
    pub id: StructuralCaseId,
    pub identity: TerminalIdentityIndex,
    pub fields: Vec<StructuralFieldDeclaration>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralFieldDeclaration {
    /// A compiler-generated field has no source declaration and cannot
    /// satisfy a policy naming a source field, even if its name matches.
    pub declaration_identity: TerminalIdentityIndex,
    pub inline_carrier: Option<StructuralTypeId>,
    pub id: StructuralFieldId,
    pub identity: TerminalIdentityIndex,
    pub relevance: BindingRelevance,
    pub field_type: StructuralFieldType,
    pub storage: Option<semantic_vocabulary::AuthoredFieldStorage>,
}

impl StructuralTypeDeclaration {
    pub fn is_record_shape(&self) -> bool {
        matches!(self.shape, StructuralTypeShape::Record { .. })
    }

    pub fn is_bounded_owned_byte_sequence(&self) -> bool {
        matches!(
            self.shape,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. })
        )
    }
}

impl StructuralTypeShape {
    /// A view value carries its descriptor, including retained payload
    /// access. A reference to descriptor storage has a Reference shape.
    pub const fn is_view_descriptor(&self) -> bool {
        self.is_borrowed_byte_carrier() || matches!(self, Self::ElementView { .. })
    }

    /// Access of an unsized slice descriptor formed from a base and element count.
    pub fn native_slice_access(&self) -> Option<crate::StructuralAccess> {
        use crate::StructuralAccess::{MutableBorrow, SharedBorrow};
        if let Self::ElementView {
            access: Some(access),
            ..
        }
        | Self::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(access),
        }) = self
            && matches!(access, SharedBorrow | MutableBorrow)
        {
            Some(*access)
        } else {
            None
        }
    }

    /// Contents of this value move with it but have no visible field through
    /// which their addresses can be recovered.
    pub const fn carries_hidden_contents(&self) -> bool {
        matches!(self, Self::TypeParameter | Self::BorrowingOpaque { .. })
    }

    /// Descriptors own a carrier whose retirement ends its retained permission.
    pub const fn is_borrowed_descriptor(&self) -> bool {
        matches!(self, Self::Reference { .. }) || self.is_view_descriptor()
    }

    pub fn is_canonical_view_descriptor(&self) -> bool {
        matches!(
            self,
            StructuralTypeShape::ElementView { access: None, .. }
                | StructuralTypeShape::ByteSequence(
                    ByteSequenceCarrier::BorrowedView { access: None }
                        | ByteSequenceCarrier::BoundedView { access: None, .. }
                )
        )
    }

    pub fn is_composite_shape(&self) -> bool {
        matches!(
            self,
            crate::record_or_fixed_array_shape_pattern!() | crate::sum_or_mixed_shape_pattern!()
        )
    }

    pub fn is_borrowed_view_byte_sequence(&self) -> bool {
        matches!(
            self,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        )
    }
}

impl StructuralTypeShape {
    pub fn direct_fields(&self) -> Option<&[StructuralFieldDeclaration]> {
        match self {
            Self::Record { fields, .. }
            | Self::Mixed { fields, .. }
            | Self::TargetSum { fields, .. } => Some(fields),
            Self::Opaque
            | Self::BorrowingOpaque { .. }
            | Self::Reference { .. }
            | Self::PrimitiveScalar(_)
            | Self::ByteSequence(_)
            | Self::ElementView { .. }
            | Self::FixedArray { .. }
            | Self::Sum { .. }
            | Self::AtomicCell(_)
            | Self::TypeParameter => None,
        }
    }

    pub fn record_fields(&self) -> Option<&[StructuralFieldDeclaration]> {
        if let Self::Record { fields, .. } = self {
            Some(fields)
        } else {
            None
        }
    }

    pub fn sum_members(
        &self,
    ) -> Option<(&[StructuralFieldDeclaration], &[StructuralCaseDeclaration])> {
        Some((self.direct_fields().unwrap_or(&[]), self.sum_cases()?))
    }

    pub fn sum_cases(&self) -> Option<&[StructuralCaseDeclaration]> {
        match self {
            Self::Sum { cases } | Self::Mixed { cases, .. } | Self::TargetSum { cases, .. } => {
                Some(cases)
            }
            Self::Opaque
            | Self::BorrowingOpaque { .. }
            | Self::Reference { .. }
            | Self::PrimitiveScalar(_)
            | Self::ByteSequence(_)
            | Self::ElementView { .. }
            | Self::Record { .. }
            | Self::FixedArray { .. }
            | Self::AtomicCell(_)
            | Self::TypeParameter => None,
        }
    }

    pub const fn is_bounded_owned_byte_sequence(&self) -> bool {
        matches!(
            self,
            Self::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. })
        )
    }

    pub const fn is_shared_readable_byte_view(&self) -> bool {
        matches!(
            self,
            Self::ByteSequence(carrier) if carrier.is_shared_readable_view()
        )
    }

    pub const fn is_borrowed_byte_view(&self) -> bool {
        matches!(
            self,
            Self::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        )
    }

    pub const fn is_borrowed_byte_carrier(&self) -> bool {
        matches!(
            self,
            Self::ByteSequence(crate::byte_sequence_view_carrier_pattern!())
        )
    }

    pub const fn is_owned_or_shared_byte_carrier(&self) -> bool {
        matches!(
            self,
            Self::ByteSequence(carrier) if carrier.is_owned_or_shared_byte_carrier()
        )
    }
}
