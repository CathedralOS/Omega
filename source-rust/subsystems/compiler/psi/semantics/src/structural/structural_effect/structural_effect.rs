use semantic_vocabulary::{
    IntegerSign, IntegerType, ObligationId, PlaceId, Proposition, ScalarTerm, ScalarType,
    ServiceId, StructuralCaseId, StructuralCaseSubject, StructuralFieldId, ValueId,
};
use terminal_psi::{Operation, OperationKind, OperationResult, live_field_by_id};

pub(crate) mod byte_extent;
pub(crate) mod byte_predicate;
pub use byte_predicate::byte_predicate_equation;
pub(crate) mod observation;
pub use observation::{
    StructuralEffectObservation, same_descriptor_coordinate, structural_effect_leaf_observation,
};
pub(crate) mod element_extent;
pub use element_extent::{element_view_leaf_scalar, element_view_read_scalar};

use crate::OperationSemanticError;
use crate::operations::OperationSemanticTag;
use semantic_vocabulary::CanonicalStructuralPathSegment;

pub(crate) fn byte_sequence_field_path(
    operand: &terminal_psi::control_flow::ByteSequenceOperand,
    root_type: semantic_vocabulary::StructuralTypeId,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
) -> Option<(PlaceId, Vec<CanonicalStructuralPathSegment>)> {
    let terminal_psi::control_flow::ByteSequenceOperand::Field { source, field, .. } = operand
    else {
        return None;
    };
    let type_index =
        crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(structural_types);
    let (mut path, parent) =
        crate::canonical_static_projection(&type_index, root_type, &source.path)?;
    let fields = match &parent.shape {
        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields,
        _ => return None,
    };
    let selected = live_field_by_id(fields, *field)?;
    selected.field_type.byte_sequence_carrier()?;
    path.push(CanonicalStructuralPathSegment::Field(*field));
    Some((source.place, path))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralEffectResultShape {
    Scalar,
    Boolean,
    Integer,
    ByteCount,
    ElementCount,
    Byte,
    Structural,
    Unit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralEffectCustody {
    NativeAddress,
    ExactReferenceSource,
    ExactReferenceCarrier,
    ExactPrimitiveLocal,
    ExactReadablePrimitiveRoot,
    ExactAddressableReferent,
    ExactReadableSumProjection,
    ExactWriteOnlyPrimitiveRoot,
    ExactStructuralScalarField,
    ExactStructuralByteSequenceField,
    ExactByteSequenceLiteral,
    ExactImmutableByteView,
    ExactMutableByteView,
    ExactBoundedByteOwner,
    ExactByteViewMetadata,
    ExactElementViewSource,
    ExactImmutableElementView,
    ExactMutableElementView,
    ExactElementViewMetadata,
    ExactLiveBooleanField,
    ExactLiveScalarField,
    ExactPublishedService,
    ExactEmptyAffineLocal,
    ExactStructuralArray,
    ExactRecord,
    ExactScalarCase,
    ExactStructuralCase,
    ExactScalarArray,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralEffectAction {
    EstablishNativeCodeLayout,
    EstablishAccessReference,
    EstablishReference,
    BorrowAt,
    UpgradeMutability,
    ReleaseReference,
    EstablishPrimitiveLocal,
    ReadPrimitive,
    ExposeStorageAddress,
    ObserveStorageAlignment,
    ReadFixedArrayLength,
    ObserveCaseMembership,
    StorePrimitive,
    StoreScalarField,
    StoreByteSequenceField,
    StoreByteViewField,
    StoreByteSequence,
    ReadByteSequenceFieldLength,
    StoreByteSequenceFieldByte,
    ReadByteSequenceFieldByte,
    EstablishByteSequencePlace,
    ReadByteSequenceLength,
    ReadByteSequence,
    WriteByteSequence,
    EstablishByteSequenceSubslice,
    EvaluateByteSequencePredicate,
    EvaluateByteSequenceEqual,
    EstablishElementView,
    EstablishMutableElementView,
    ReadElementViewLength,
    ReadElementView,
    WriteElementView,
    EstablishElementViewSubslice,
    EstablishElementViewFixedArray,
    ReadBooleanField,
    ReadScalarField,
    EmitPortWrite,
    EstablishAffinePlace,
    EstablishStructuralArray,
    EstablishRecord,
    EstablishScalarCase,
    EstablishStructuralCase,
    PackedIntegerUnary,
    PackedIntegerBinary,
    PackedIntegerTernary,
    PackedFloatUnary,
    PackedFloatBinary,
    PackedFloatTernary,
    EstablishScalarArray,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum StructuralEffectExternalEffect {
    None,
    PortWrite,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralEffectWorkPolicy {
    ConsumeOne,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralEffectGoalShape {
    None,
    ByteIndexInBounds,
    ByteRangeInBounds,
    ByteLengthWithinFieldCapacity,
    ByteLengthWithinOwnerCapacity,
    ElementIndexInBounds,
    ElementRangeInBounds,
    ElementExtentMatchesArray,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralEffectFrontierPolicy {
    AssertsNativeBackingAndAddsReferenceCarrier,
    CapturesLoanAndAddsReferenceCarrier,
    ReleasesReferenceCarrier,
    TransfersOwnedChildrenAndAddsOwnedPlace,
    RequiresAndKeepsWriteOnlyPrimitivePlace,
    RequiresAndKeepsStructuralPlace,
    RequiresViewAndEstablishesBorrowedView,
    AddsUnrestrictedPlace,
    RequiresAndKeepsAffinePlace,
    KeepsPlaceFrontier,
    AddsAffinePlace,
    AddsOwnedPlace,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralEffectLeafSchema {
    result: StructuralEffectResultShape,
    custody: StructuralEffectCustody,
    action: StructuralEffectAction,
    external_effect: StructuralEffectExternalEffect,
    work: StructuralEffectWorkPolicy,
    goal: StructuralEffectGoalShape,
    frontier: StructuralEffectFrontierPolicy,
}

impl StructuralEffectLeafSchema {
    pub const fn result(self) -> StructuralEffectResultShape {
        self.result
    }

    pub const fn custody(self) -> StructuralEffectCustody {
        self.custody
    }

    pub const fn action(self) -> StructuralEffectAction {
        self.action
    }

    pub(crate) const fn external_effect(self) -> StructuralEffectExternalEffect {
        self.external_effect
    }

    pub const fn work(self) -> StructuralEffectWorkPolicy {
        self.work
    }

    pub const fn goal(self) -> StructuralEffectGoalShape {
        self.goal
    }

    pub const fn frontier(self) -> StructuralEffectFrontierPolicy {
        self.frontier
    }

    /// A fresh permission carrier owns its loan lifecycle even when
    /// its shared type permits later copies. Other creation policies
    /// leave the carrier type's multiplicity unchanged.
    pub const fn required_result_multiplicity(
        self,
    ) -> Option<terminal_psi::StructuralMultiplicity> {
        match self.frontier {
            StructuralEffectFrontierPolicy::AssertsNativeBackingAndAddsReferenceCarrier
            | StructuralEffectFrontierPolicy::CapturesLoanAndAddsReferenceCarrier => {
                Some(terminal_psi::StructuralMultiplicity::Affine)
            }
            _ => None,
        }
    }
}

const fn structural_effect_leaf(
    result: StructuralEffectResultShape,
    custody: StructuralEffectCustody,
    action: StructuralEffectAction,
    external_effect: StructuralEffectExternalEffect,
    frontier: StructuralEffectFrontierPolicy,
) -> StructuralEffectLeafSchema {
    StructuralEffectLeafSchema {
        result,
        custody,
        action,
        external_effect,
        work: StructuralEffectWorkPolicy::ConsumeOne,
        goal: match action {
            StructuralEffectAction::StoreByteSequence => {
                StructuralEffectGoalShape::ByteLengthWithinOwnerCapacity
            }
            StructuralEffectAction::StoreByteSequenceField => {
                StructuralEffectGoalShape::ByteLengthWithinFieldCapacity
            }
            StructuralEffectAction::ReadByteSequence
            | StructuralEffectAction::WriteByteSequence
            | StructuralEffectAction::StoreByteSequenceFieldByte
            | StructuralEffectAction::ReadByteSequenceFieldByte => {
                StructuralEffectGoalShape::ByteIndexInBounds
            }
            StructuralEffectAction::EstablishByteSequenceSubslice => {
                StructuralEffectGoalShape::ByteRangeInBounds
            }
            StructuralEffectAction::ReadElementView | StructuralEffectAction::WriteElementView => {
                StructuralEffectGoalShape::ElementIndexInBounds
            }
            StructuralEffectAction::EstablishElementViewSubslice => {
                StructuralEffectGoalShape::ElementRangeInBounds
            }
            StructuralEffectAction::EstablishElementViewFixedArray => {
                StructuralEffectGoalShape::ElementExtentMatchesArray
            }
            _ => StructuralEffectGoalShape::None,
        },
        frontier,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StructuralEffectSemanticRow {
    tag: OperationSemanticTag,
    schema: StructuralEffectLeafSchema,
}

impl StructuralEffectSemanticRow {
    pub const fn tag(self) -> OperationSemanticTag {
        self.tag
    }

    pub const fn schema(self) -> StructuralEffectLeafSchema {
        self.schema
    }
}

macro_rules! structural_effect_rows {
    ($( $tag:ident => ($result:ident, $custody:ident, $action:ident, $external:ident, $frontier:ident) ),+ $(,)?) => {
        impl StructuralEffectSemanticRow {
            /// Select the immutable lifecycle row directly; a producer
            /// need not validate a supplied catalog for each operation.
            pub const fn for_tag(tag: OperationSemanticTag) -> Option<Self> {
                match tag {
                    $( OperationSemanticTag::$tag => Some(Self {
                        tag,
                        schema: structural_effect_leaf(
                            StructuralEffectResultShape::$result,
                            StructuralEffectCustody::$custody,
                            StructuralEffectAction::$action,
                            StructuralEffectExternalEffect::$external,
                            StructuralEffectFrontierPolicy::$frontier,
                        ),
                    }), )+
                    _ => None,
                }
            }

            pub const ALL: [Self; structural_effect_rows!(@count $( $tag )+)] = [
                $( Self {
                    tag: OperationSemanticTag::$tag,
                    schema: structural_effect_leaf(
                        StructuralEffectResultShape::$result,
                        StructuralEffectCustody::$custody,
                        StructuralEffectAction::$action,
                        StructuralEffectExternalEffect::$external,
                        StructuralEffectFrontierPolicy::$frontier,
                    ),
                } ),+
            ];
        }

        crate::operations::operation_semantic_cohort! {
            rows: StructuralEffectSemanticRow,
            tags: STRUCTURAL_EFFECT_TAGS,
            is_tag: is_structural_effect_tag,
            exact_row: exact_structural_effect_semantic_row_in,
            reject_unexpected: reject_unexpected_structural_effect_rows,
            missing: MissingStructuralEffectRow,
            duplicate: DuplicateStructuralEffectRow,
            unexpected: UnexpectedStructuralEffectRow,
            $( $tag ),+
        }
    };
    (@count $( $variant:ident )+) => {
        <[()]>::len(&[$(structural_effect_rows!(@unit $variant)),+])
    };
    (@unit $variant:ident) => { () };
}

structural_effect_rows! {
    StorageAddress => (Scalar, ExactAddressableReferent, ExposeStorageAddress, None, RequiresAndKeepsStructuralPlace),
    StorageAlignment => (Scalar, ExactAddressableReferent, ObserveStorageAlignment, None, RequiresAndKeepsStructuralPlace),
    EstablishAccessReference => (Structural, ExactReferenceSource, EstablishAccessReference, None, CapturesLoanAndAddsReferenceCarrier),
    BorrowAt => (Structural, NativeAddress, BorrowAt, None, AssertsNativeBackingAndAddsReferenceCarrier),
    UpgradeMutability => (Structural, ExactReferenceSource, UpgradeMutability, None, CapturesLoanAndAddsReferenceCarrier),
    EstablishReference => (Structural, ExactReferenceSource, EstablishReference, None, CapturesLoanAndAddsReferenceCarrier),
    ReleaseReference => (Unit, ExactReferenceCarrier, ReleaseReference, None, ReleasesReferenceCarrier),
    PackedIntegerUnary => (Structural, ExactScalarArray, PackedIntegerUnary, None, AddsUnrestrictedPlace),
    PackedIntegerBinary => (Structural, ExactScalarArray, PackedIntegerBinary, None, AddsUnrestrictedPlace),
    PackedIntegerTernary => (Structural, ExactScalarArray, PackedIntegerTernary, None, AddsUnrestrictedPlace),
    PackedFloatUnary => (Structural, ExactScalarArray, PackedFloatUnary, None, AddsUnrestrictedPlace),
    PackedFloatBinary => (Structural, ExactScalarArray, PackedFloatBinary, None, AddsUnrestrictedPlace),
    PackedFloatTernary => (Structural, ExactScalarArray, PackedFloatTernary, None, AddsUnrestrictedPlace),
    EstablishScalarArray => (Structural, ExactScalarArray, EstablishScalarArray, None, AddsUnrestrictedPlace),
    EstablishPrimitiveLocal => (Structural, ExactPrimitiveLocal, EstablishPrimitiveLocal, None, AddsUnrestrictedPlace),
    PrimitiveScalarRead => (Scalar, ExactReadablePrimitiveRoot, ReadPrimitive, None, RequiresAndKeepsStructuralPlace),
    StructuralCaseMembership => (Boolean, ExactReadableSumProjection, ObserveCaseMembership, None, RequiresAndKeepsStructuralPlace),
    StructuralByteSequenceFieldLength => (ByteCount, ExactStructuralByteSequenceField, ReadByteSequenceFieldLength, None, RequiresAndKeepsStructuralPlace),
    StructuralByteSequenceFieldByteStore => (Unit, ExactStructuralByteSequenceField, StoreByteSequenceFieldByte, None, RequiresAndKeepsStructuralPlace),
    ByteSequenceStore => (Unit, ExactBoundedByteOwner, StoreByteSequence, None, RequiresAndKeepsStructuralPlace),
    StructuralByteSequenceFieldStore => (Unit, ExactStructuralByteSequenceField, StoreByteSequenceField, None, RequiresAndKeepsStructuralPlace),
    StructuralByteViewFieldStore => (Unit, ExactStructuralByteSequenceField, StoreByteViewField, None, RequiresAndKeepsStructuralPlace),
    StructuralByteSequenceFieldRead => (Byte, ExactStructuralByteSequenceField, ReadByteSequenceFieldByte, None, RequiresAndKeepsStructuralPlace),
    ByteSequenceSubslice => (Structural, ExactImmutableByteView, EstablishByteSequenceSubslice, None, RequiresViewAndEstablishesBorrowedView),
    ByteSequencePredicate => (Boolean, ExactImmutableByteView, EvaluateByteSequencePredicate, None, RequiresAndKeepsStructuralPlace),
    ByteSequenceEqual => (Boolean, ExactImmutableByteView, EvaluateByteSequenceEqual, None, RequiresAndKeepsStructuralPlace),
    EstablishElementView => (Structural, ExactElementViewSource, EstablishElementView, None, RequiresViewAndEstablishesBorrowedView),
    EstablishMutableElementView => (Structural, ExactElementViewSource, EstablishMutableElementView, None, RequiresViewAndEstablishesBorrowedView),
    FixedArrayLength => (ElementCount, ExactStructuralArray, ReadFixedArrayLength, None, RequiresAndKeepsStructuralPlace),
    ElementViewLength => (ElementCount, ExactElementViewMetadata, ReadElementViewLength, None, RequiresAndKeepsStructuralPlace),
    ElementViewRead => (Scalar, ExactImmutableElementView, ReadElementView, None, RequiresAndKeepsStructuralPlace),
    ElementViewWrite => (Unit, ExactMutableElementView, WriteElementView, None, RequiresAndKeepsStructuralPlace),
    ElementViewSubslice => (Structural, ExactImmutableElementView, EstablishElementViewSubslice, None, RequiresViewAndEstablishesBorrowedView),
    ElementViewFixedArray => (Structural, ExactImmutableElementView, EstablishElementViewFixedArray, None, CapturesLoanAndAddsReferenceCarrier),
    ByteSequenceRead => (Scalar, ExactImmutableByteView, ReadByteSequence, None, RequiresAndKeepsStructuralPlace),
    ByteSequenceWrite => (Unit, ExactMutableByteView, WriteByteSequence, None, RequiresAndKeepsStructuralPlace),
    ByteSequenceLength => (ByteCount, ExactByteViewMetadata, ReadByteSequenceLength, None, RequiresAndKeepsStructuralPlace),
    WriteOnlyPrimitiveStore => (Unit, ExactWriteOnlyPrimitiveRoot, StorePrimitive, None, RequiresAndKeepsWriteOnlyPrimitivePlace),
    StructuralScalarFieldStore => (Unit, ExactStructuralScalarField, StoreScalarField, None, RequiresAndKeepsStructuralPlace),
    EstablishScalarCase => (Structural, ExactScalarCase, EstablishScalarCase, None, AddsOwnedPlace),
    EstablishStructuralCase => (Structural, ExactStructuralCase, EstablishStructuralCase, None, TransfersOwnedChildrenAndAddsOwnedPlace),
    EstablishByteSequenceLiteral => (Unit, ExactByteSequenceLiteral, EstablishByteSequencePlace, None, AddsUnrestrictedPlace),
    BooleanStructuralField => (Boolean, ExactLiveBooleanField, ReadBooleanField, None, RequiresAndKeepsAffinePlace),
    ScalarStructuralField => (Scalar, ExactLiveScalarField, ReadScalarField, None, RequiresAndKeepsStructuralPlace),
    PortWrite => (Unit, ExactPublishedService, EmitPortWrite, PortWrite, KeepsPlaceFrontier),
    EstablishTrivialAffineLocal => (Unit, ExactEmptyAffineLocal, EstablishAffinePlace, None, AddsAffinePlace),
    EstablishStructuralArray => (Structural, ExactStructuralArray, EstablishStructuralArray, None, TransfersOwnedChildrenAndAddsOwnedPlace),
    EstablishRecord => (Structural, ExactRecord, EstablishRecord, None, TransfersOwnedChildrenAndAddsOwnedPlace),
    EstablishNativeCodeLayout => (Structural, ExactRecord, EstablishNativeCodeLayout, None, AddsOwnedPlace),
}

pub(crate) fn validate_structural_effect_semantic_rows(
    rows: &[StructuralEffectSemanticRow],
) -> Result<(), OperationSemanticError> {
    reject_unexpected_structural_effect_rows(rows)?;
    for tag in STRUCTURAL_EFFECT_TAGS {
        let row = exact_structural_effect_semantic_row_in(tag, rows)?
            .expect("the requested tag belongs to the structural/effect cohort");
        validate_structural_effect_schema(tag, row.schema)?;
    }
    Ok(())
}

pub(crate) fn ensure_canonical_structural_effect_rows_valid() -> Result<(), OperationSemanticError>
{
    static VALIDATED: std::sync::OnceLock<Result<(), OperationSemanticError>> =
        std::sync::OnceLock::new();
    VALIDATED
        .get_or_init(|| validate_structural_effect_semantic_rows(&StructuralEffectSemanticRow::ALL))
        .clone()
}

/// `ElementViewFixedArray` borrows a measured view's whole window as a
/// reference carrier.
fn fixed_array_schema(schema: StructuralEffectLeafSchema) -> bool {
    schema.result == StructuralEffectResultShape::Structural
        && schema.custody == StructuralEffectCustody::ExactImmutableElementView
        && schema.external_effect == StructuralEffectExternalEffect::None
        && schema.frontier == StructuralEffectFrontierPolicy::CapturesLoanAndAddsReferenceCarrier
}

fn validate_structural_effect_schema(
    tag: OperationSemanticTag,
    schema: StructuralEffectLeafSchema,
) -> Result<(), OperationSemanticError> {
    let action_tag = match schema.action {
        StructuralEffectAction::EstablishNativeCodeLayout => {
            OperationSemanticTag::EstablishNativeCodeLayout
        }
        StructuralEffectAction::EstablishAccessReference => {
            OperationSemanticTag::EstablishAccessReference
        }
        StructuralEffectAction::BorrowAt => OperationSemanticTag::BorrowAt,
        StructuralEffectAction::UpgradeMutability => OperationSemanticTag::UpgradeMutability,
        StructuralEffectAction::EstablishReference => OperationSemanticTag::EstablishReference,
        StructuralEffectAction::ReleaseReference => OperationSemanticTag::ReleaseReference,
        StructuralEffectAction::EstablishPrimitiveLocal => {
            OperationSemanticTag::EstablishPrimitiveLocal
        }
        StructuralEffectAction::ReadPrimitive => OperationSemanticTag::PrimitiveScalarRead,
        StructuralEffectAction::ExposeStorageAddress => OperationSemanticTag::StorageAddress,
        StructuralEffectAction::ReadFixedArrayLength => OperationSemanticTag::FixedArrayLength,
        StructuralEffectAction::ObserveStorageAlignment => OperationSemanticTag::StorageAlignment,
        StructuralEffectAction::ObserveCaseMembership => {
            OperationSemanticTag::StructuralCaseMembership
        }
        StructuralEffectAction::ReadByteSequenceFieldLength => {
            OperationSemanticTag::StructuralByteSequenceFieldLength
        }
        StructuralEffectAction::StoreByteSequenceFieldByte => {
            OperationSemanticTag::StructuralByteSequenceFieldByteStore
        }
        StructuralEffectAction::ReadByteSequenceFieldByte => {
            OperationSemanticTag::StructuralByteSequenceFieldRead
        }
        StructuralEffectAction::StoreByteSequence => OperationSemanticTag::ByteSequenceStore,
        StructuralEffectAction::StoreByteSequenceField => {
            OperationSemanticTag::StructuralByteSequenceFieldStore
        }
        StructuralEffectAction::StoreByteViewField => {
            OperationSemanticTag::StructuralByteViewFieldStore
        }
        StructuralEffectAction::EstablishByteSequenceSubslice => {
            OperationSemanticTag::ByteSequenceSubslice
        }
        StructuralEffectAction::EvaluateByteSequencePredicate => {
            OperationSemanticTag::ByteSequencePredicate
        }
        StructuralEffectAction::EvaluateByteSequenceEqual => {
            OperationSemanticTag::ByteSequenceEqual
        }
        StructuralEffectAction::EstablishElementView => OperationSemanticTag::EstablishElementView,
        StructuralEffectAction::EstablishMutableElementView => {
            OperationSemanticTag::EstablishMutableElementView
        }
        StructuralEffectAction::ReadElementViewLength => OperationSemanticTag::ElementViewLength,
        StructuralEffectAction::ReadElementView => OperationSemanticTag::ElementViewRead,
        StructuralEffectAction::WriteElementView => OperationSemanticTag::ElementViewWrite,
        StructuralEffectAction::EstablishElementViewSubslice => {
            OperationSemanticTag::ElementViewSubslice
        }
        StructuralEffectAction::EstablishElementViewFixedArray => {
            OperationSemanticTag::ElementViewFixedArray
        }
        StructuralEffectAction::WriteByteSequence => OperationSemanticTag::ByteSequenceWrite,
        StructuralEffectAction::ReadByteSequence => OperationSemanticTag::ByteSequenceRead,
        StructuralEffectAction::ReadByteSequenceLength => OperationSemanticTag::ByteSequenceLength,
        StructuralEffectAction::StorePrimitive => OperationSemanticTag::WriteOnlyPrimitiveStore,
        StructuralEffectAction::StoreScalarField => {
            OperationSemanticTag::StructuralScalarFieldStore
        }
        StructuralEffectAction::EstablishByteSequencePlace => {
            OperationSemanticTag::EstablishByteSequenceLiteral
        }
        StructuralEffectAction::ReadBooleanField => OperationSemanticTag::BooleanStructuralField,
        StructuralEffectAction::ReadScalarField => OperationSemanticTag::ScalarStructuralField,
        StructuralEffectAction::EmitPortWrite => OperationSemanticTag::PortWrite,
        StructuralEffectAction::EstablishAffinePlace => {
            OperationSemanticTag::EstablishTrivialAffineLocal
        }
        StructuralEffectAction::EstablishStructuralArray => {
            OperationSemanticTag::EstablishStructuralArray
        }
        StructuralEffectAction::EstablishRecord => OperationSemanticTag::EstablishRecord,
        StructuralEffectAction::EstablishScalarCase => OperationSemanticTag::EstablishScalarCase,
        StructuralEffectAction::EstablishStructuralCase => {
            OperationSemanticTag::EstablishStructuralCase
        }
        StructuralEffectAction::PackedIntegerUnary => OperationSemanticTag::PackedIntegerUnary,
        StructuralEffectAction::PackedIntegerBinary => OperationSemanticTag::PackedIntegerBinary,
        StructuralEffectAction::PackedIntegerTernary => OperationSemanticTag::PackedIntegerTernary,
        StructuralEffectAction::PackedFloatUnary => OperationSemanticTag::PackedFloatUnary,
        StructuralEffectAction::PackedFloatBinary => OperationSemanticTag::PackedFloatBinary,
        StructuralEffectAction::PackedFloatTernary => OperationSemanticTag::PackedFloatTernary,
        StructuralEffectAction::EstablishScalarArray => OperationSemanticTag::EstablishScalarArray,
    };
    let expected_goal = match schema.action {
        StructuralEffectAction::StoreByteSequence => {
            StructuralEffectGoalShape::ByteLengthWithinOwnerCapacity
        }
        StructuralEffectAction::StoreByteSequenceField => {
            StructuralEffectGoalShape::ByteLengthWithinFieldCapacity
        }
        StructuralEffectAction::EstablishByteSequenceSubslice => {
            StructuralEffectGoalShape::ByteRangeInBounds
        }
        StructuralEffectAction::ReadByteSequence
        | StructuralEffectAction::WriteByteSequence
        | StructuralEffectAction::StoreByteSequenceFieldByte
        | StructuralEffectAction::ReadByteSequenceFieldByte => {
            StructuralEffectGoalShape::ByteIndexInBounds
        }
        StructuralEffectAction::ReadElementView | StructuralEffectAction::WriteElementView => {
            StructuralEffectGoalShape::ElementIndexInBounds
        }
        StructuralEffectAction::EstablishElementViewSubslice => {
            StructuralEffectGoalShape::ElementRangeInBounds
        }
        StructuralEffectAction::EstablishElementViewFixedArray => {
            StructuralEffectGoalShape::ElementExtentMatchesArray
        }
        _ => StructuralEffectGoalShape::None,
    };
    let valid =
        action_tag == tag && schema.goal == expected_goal && match schema.action {
            StructuralEffectAction::EstablishNativeCodeLayout => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactRecord
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier == StructuralEffectFrontierPolicy::AddsOwnedPlace
            }
            StructuralEffectAction::EstablishAccessReference
            | StructuralEffectAction::UpgradeMutability
            | StructuralEffectAction::EstablishReference => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactReferenceSource
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::CapturesLoanAndAddsReferenceCarrier
            }
            StructuralEffectAction::BorrowAt => schema.result
                == StructuralEffectResultShape::Structural
                && schema.custody == StructuralEffectCustody::NativeAddress
                && schema.external_effect == StructuralEffectExternalEffect::None
                && schema.frontier
                    == StructuralEffectFrontierPolicy::AssertsNativeBackingAndAddsReferenceCarrier,
            StructuralEffectAction::ReleaseReference => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactReferenceCarrier
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier == StructuralEffectFrontierPolicy::ReleasesReferenceCarrier
            }
            StructuralEffectAction::EstablishPrimitiveLocal => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactPrimitiveLocal
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier == StructuralEffectFrontierPolicy::AddsUnrestrictedPlace
            }
            StructuralEffectAction::ExposeStorageAddress
            | StructuralEffectAction::ObserveStorageAlignment => {
                schema.result == StructuralEffectResultShape::Scalar
                    && schema.custody == StructuralEffectCustody::ExactAddressableReferent
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::ReadPrimitive => {
                schema.result == StructuralEffectResultShape::Scalar
                    && schema.custody == StructuralEffectCustody::ExactReadablePrimitiveRoot
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::ObserveCaseMembership => {
                schema.result == StructuralEffectResultShape::Boolean
                    && schema.custody == StructuralEffectCustody::ExactReadableSumProjection
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::EvaluateByteSequencePredicate
            | StructuralEffectAction::EvaluateByteSequenceEqual => {
                schema.result == StructuralEffectResultShape::Boolean
                    && schema.custody == StructuralEffectCustody::ExactImmutableByteView
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::ReadByteSequenceFieldLength
            | StructuralEffectAction::StoreByteSequenceFieldByte
            | StructuralEffectAction::ReadByteSequenceFieldByte => {
                schema.result
                    == match schema.action {
                        StructuralEffectAction::ReadByteSequenceFieldLength => {
                            StructuralEffectResultShape::ByteCount
                        }
                        StructuralEffectAction::ReadByteSequenceFieldByte => {
                            StructuralEffectResultShape::Byte
                        }
                        _ => StructuralEffectResultShape::Unit,
                    }
                    && schema.custody == StructuralEffectCustody::ExactStructuralByteSequenceField
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::StoreByteSequence => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactBoundedByteOwner
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::StoreByteSequenceField
            | StructuralEffectAction::StoreByteViewField => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactStructuralByteSequenceField
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::EstablishByteSequenceSubslice => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactImmutableByteView
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresViewAndEstablishesBorrowedView
            }
            StructuralEffectAction::ReadByteSequence => {
                schema.result == StructuralEffectResultShape::Scalar
                    && schema.custody == StructuralEffectCustody::ExactImmutableByteView
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::WriteByteSequence => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactMutableByteView
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::ReadByteSequenceLength => {
                schema.result == StructuralEffectResultShape::ByteCount
                    && schema.custody == StructuralEffectCustody::ExactByteViewMetadata
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::EstablishElementView
            | StructuralEffectAction::EstablishMutableElementView => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactElementViewSource
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresViewAndEstablishesBorrowedView
            }
            StructuralEffectAction::ReadFixedArrayLength => {
                schema.result == StructuralEffectResultShape::ElementCount
                    && schema.custody == StructuralEffectCustody::ExactStructuralArray
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::ReadElementViewLength => {
                schema.result == StructuralEffectResultShape::ElementCount
                    && schema.custody == StructuralEffectCustody::ExactElementViewMetadata
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::ReadElementView => {
                schema.result == StructuralEffectResultShape::Scalar
                    && schema.custody == StructuralEffectCustody::ExactImmutableElementView
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::WriteElementView => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactMutableElementView
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::EstablishElementViewSubslice => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactImmutableElementView
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresViewAndEstablishesBorrowedView
            }
            StructuralEffectAction::StorePrimitive => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactWriteOnlyPrimitiveRoot
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsWriteOnlyPrimitivePlace
            }
            StructuralEffectAction::StoreScalarField => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactStructuralScalarField
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::EstablishByteSequencePlace => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactByteSequenceLiteral
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier == StructuralEffectFrontierPolicy::AddsUnrestrictedPlace
            }
            StructuralEffectAction::ReadBooleanField => {
                schema.result == StructuralEffectResultShape::Boolean
                    && schema.custody == StructuralEffectCustody::ExactLiveBooleanField
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsAffinePlace
            }
            StructuralEffectAction::ReadScalarField => {
                schema.result == StructuralEffectResultShape::Scalar
                    && schema.custody == StructuralEffectCustody::ExactLiveScalarField
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::RequiresAndKeepsStructuralPlace
            }
            StructuralEffectAction::EmitPortWrite => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactPublishedService
                    && schema.external_effect == StructuralEffectExternalEffect::PortWrite
                    && schema.frontier == StructuralEffectFrontierPolicy::KeepsPlaceFrontier
            }
            StructuralEffectAction::EstablishAffinePlace => {
                schema.result == StructuralEffectResultShape::Unit
                    && schema.custody == StructuralEffectCustody::ExactEmptyAffineLocal
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier == StructuralEffectFrontierPolicy::AddsAffinePlace
            }
            StructuralEffectAction::EstablishStructuralArray => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactStructuralArray
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::TransfersOwnedChildrenAndAddsOwnedPlace
            }
            StructuralEffectAction::EstablishRecord => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactRecord
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::TransfersOwnedChildrenAndAddsOwnedPlace
            }
            StructuralEffectAction::EstablishScalarCase => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactScalarCase
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier == StructuralEffectFrontierPolicy::AddsOwnedPlace
            }
            StructuralEffectAction::EstablishStructuralCase => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactStructuralCase
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier
                        == StructuralEffectFrontierPolicy::TransfersOwnedChildrenAndAddsOwnedPlace
            }
            StructuralEffectAction::PackedIntegerUnary
            | StructuralEffectAction::PackedIntegerBinary
            | StructuralEffectAction::PackedIntegerTernary
            | StructuralEffectAction::PackedFloatUnary
            | StructuralEffectAction::PackedFloatBinary
            | StructuralEffectAction::PackedFloatTernary
            | StructuralEffectAction::EstablishScalarArray => {
                schema.result == StructuralEffectResultShape::Structural
                    && schema.custody == StructuralEffectCustody::ExactScalarArray
                    && schema.external_effect == StructuralEffectExternalEffect::None
                    && schema.frontier == StructuralEffectFrontierPolicy::AddsUnrestrictedPlace
            }
            StructuralEffectAction::EstablishElementViewFixedArray => fixed_array_schema(schema),
        } && schema.work == StructuralEffectWorkPolicy::ConsumeOne;
    valid
        .then_some(())
        .ok_or(OperationSemanticError::StructuralEffectSchemaMismatch(tag))
}

fn validate_structural_effect_result(
    operation: &Operation,
    tag: OperationSemanticTag,
    schema: StructuralEffectLeafSchema,
) -> Result<(), OperationSemanticError> {
    let valid = match schema.result {
        StructuralEffectResultShape::Scalar => operation.result.scalar_ref().is_some(),
        StructuralEffectResultShape::Byte => operation.result.scalar_ref().is_some_and(|result| {
            matches!(result.scalar_type, ScalarType::Integer(integer) if integer == IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"))
        }),
        StructuralEffectResultShape::ByteCount | StructuralEffectResultShape::ElementCount => {
            operation.result.scalar_ref().is_some_and(|result| {
                matches!(result.scalar_type, ScalarType::Integer(integer) if integer == IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"))
            })
        }
        StructuralEffectResultShape::Boolean => operation
            .result
            .scalar_ref()
            .is_some_and(|result| result.scalar_type == ScalarType::Boolean),
        StructuralEffectResultShape::Integer => operation
            .result
            .scalar_ref()
            .is_some_and(|result| matches!(result.scalar_type, ScalarType::Integer(_))),
        StructuralEffectResultShape::Structural => operation.result.structural().is_some(),
        StructuralEffectResultShape::Unit => matches!(operation.result, OperationResult::Unit)
    };
    valid
        .then_some(())
        .ok_or(OperationSemanticError::StructuralEffectResultShapeMismatch(
            tag,
        ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_structural_effect_row_passes_schema_validation() {
        validate_structural_effect_semantic_rows(&StructuralEffectSemanticRow::ALL)
            .expect("every declared structural-effect row must match its schema validator");
        for row in StructuralEffectSemanticRow::ALL {
            assert_eq!(StructuralEffectSemanticRow::for_tag(row.tag()), Some(row));
        }
    }
}
