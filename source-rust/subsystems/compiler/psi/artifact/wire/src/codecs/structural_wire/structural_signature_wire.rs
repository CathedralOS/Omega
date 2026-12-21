// Wire codecs for `BoundaryMachineDeclaration` headers: callable execution kinds, parameters,
// result regions and lifetimes, domain and scalar requirements, content guarantees, retained
// borrow custody, and reference outputs (delegated to `reference_outputs`). Shared parameter,
// result, and access codecs are re-exported from `psi_callable_encoding` and
// `psi_declaration_encoding` so declaration headers and module bodies share one layout.
//
// @Volatile: Record field order and enum discriminants in this file (including the intentional
// gap at tag 1 in `ActivationOp`) must stay synchronized with `encoding.md` and `spec_tag_tables`.

// This module only frames boundary signatures and enforces local tag/encoding validity (such as
// refusing unsupported hosted primitives or non-canonical numeric intrinsics); cross-module
// callable contract validation lives in `foundation_validation::calls`.

pub(crate) use psi_callable_encoding::signatures::{ParameterKind, StructuralParameter};
#[cfg(test)]
pub(crate) use psi_declaration_encoding::access::mode::decode_structural_access;
pub(crate) use psi_declaration_encoding::access::mode::encode_structural_access;
pub(crate) use psi_declaration_encoding::results::CallResult;

use psi_declaration_encoding::access::mode::decode_structural_access_tag;
use semantic_vocabulary::{ContentPlaceSegment, ContentPlaceVersion};
use terminal_psi::{
    BoundaryCompletion, BoundaryContentGuarantee, BoundaryDeclarationRole,
    BoundaryMachineDeclaration, BoundaryRequirementKind, CheckedBoundaryCallable,
    CheckedBoundaryExecution, ExternalCompletionKind, ProgramLocalRootIntroductionSchema,
    RetainedBorrowContentProjection, RetainedBorrowCustody, RetainedBorrowPlace,
    RetainedBorrowPlaceRoot, ScalarDomainRequirement, StructuralAccess,
    StructuralDomainRequirement,
};

use super::CodecError;
use super::wire::{Reader, Writer};
use super::wire_fields::{
    Access, ContentAlgebra, ContentExpression, ContentProjection, CrashRoutes, Digest, Field, Flag,
    Id, Ids, Index, List, MachineDeclaration, Multiplicity, Nominal, Optional, OptionalId, Path,
    ProjectionIdentity, Proposition, QualificationPath, ReachArgument, Scalar, Text, U32, U64,
    delegated_fields, wire_enum, wire_record,
};

pub(crate) mod reference_outputs;

type ReferenceOutputs = List<reference_outputs::ReferenceOutput>;

wire_record! {
    BoundaryMachine: BoundaryMachineDeclaration {
        id: Id,
        declaration: Optional<Callable>,
        numeric_intrinsic: NumericIntrinsic,
        identity: Index,
        owner: Nominal,
        role: Role,
        kind: RequirementKind,
        completion: Completion,
        unconditional_termination: Flag,
        attachment: OptionalId,
        parameter_order: List<ParameterKind>,
        scalar_parameters: List<Scalar>,
        crash_routes: CrashRoutes,
        structural_parameters: List<StructuralParameter>,
        result: CallResult,
        result_reference_regions: ReferenceRegions,
        result_lifetimes: Optional<List<crate::module_wire::closed_conformance_wire::ResultLifetime>>,
        requires: List<DomainRequirement>,
        normal_qualifications: List<DomainRequirement>,
        membership_requires: List<super::contract_wire::Membership>,
        membership_ensures: List<super::contract_wire::Membership>,
        scalar_domain_requirements: List<ScalarDomain>,
        scalar_requires: List<Proposition>,
        scalar_ensures: List<Proposition>,
        reference_outputs: ReferenceOutputs,
        program_local_root_introductions: List<RootIntroduction>,
        content_guarantees: List<ContentGuarantee>,
        fixed_service_reach: Ids,
        service_reach_is_installation_bound: Flag,
        owning_service: OptionalId,
        published_service_ceiling: Ids,
        published_synchronous_entries: Ids,
    }
    Callable: CheckedBoundaryCallable {
        service_declaration: Digest,
        source: MachineDeclaration,
        method_arguments: List<ReachArgument>,
        execution: Execution,
    }
    DomainRequirement: StructuralDomainRequirement {
        argument_index: U32,
        path: QualificationPath,
        domain: Id,
    }
    ScalarDomain: ScalarDomainRequirement { argument_index: U32, domain: Id }
    RootIntroduction: ProgramLocalRootIntroductionSchema {
        argument_index: U32,
        source_parameter_position: U32,
        qualification: Id,
        carrier: Id,
        projection: ProjectionIdentity,
        algebra: ContentAlgebra,
        capacity: ContentExpression,
        compatibility_report_identity: U64,
    }
    BorrowPlace: RetainedBorrowPlace {
        version: PlaceVersion,
        root: PlaceRoot,
        segments: List<PlaceSegment>,
    }
    BorrowProjection: RetainedBorrowContentProjection {
        semantic_domain: Id,
        carrier_identity: Index,
        projection: ContentProjection,
    }
    BorrowCustody: RetainedBorrowCustody {
        callable_identity: Index,
        source: BorrowPlace,
        result: BorrowPlace,
        access: Access,
        callable_lifetime_parameter_count: U32,
        callable_lifetime_parameter_ordinal: U32,
        result_nominal_identity: Index,
        result_multiplicity: Multiplicity,
        result_lifetime_argument_count: U32,
        result_lifetime_argument_ordinal: U32,
        result_lifetime_slot_is_erased: Flag,
        retained_semantic_domain: Id,
        source_projection: BorrowProjection,
        result_projection: BorrowProjection,
    }
}

// Only `ProcessExit` is admitted as a boundary `HostedPrimitive`; other `HostedOperation`
// variants belong to sealed service intrinsics and are rejected here with tag 255.
struct HostedOperationWire;
impl Field<language_core::sealed_intrinsics::HostedOperation> for HostedOperationWire {
    fn write(
        writer: &mut Writer,
        value: &language_core::sealed_intrinsics::HostedOperation,
    ) -> Result<(), CodecError> {
        match value {
            language_core::sealed_intrinsics::HostedOperation::ProcessExit => {
                writer.u8(0);
                Ok(())
            }
            language_core::sealed_intrinsics::HostedOperation::ConsoleWriteByte
            | language_core::sealed_intrinsics::HostedOperation::ConsoleReadByte => {
                Err(CodecError::InvalidTag("hosted primitive operation", 255))
            }
        }
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<language_core::sealed_intrinsics::HostedOperation, CodecError> {
        match reader.u8()? {
            0 => Ok(language_core::sealed_intrinsics::HostedOperation::ProcessExit),
            tag => Err(CodecError::InvalidTag("hosted primitive operation", tag)),
        }
    }
}

use language_core::sealed_intrinsics::{
    ActivationOperation, ByteRunOperation, CoreEachOperation, CoreResidentOperation,
    RunPartitionOperation, RunSliceOperation,
};
wire_enum! {
    ActivationOp: ActivationOperation, "activation control operation" {
        0 => Park,
        2 => Prepare,
        3 => StepFixed,
        4 => Resume,
        5 => ParkShared,
        6 => ParkMutable,
        7 => OpenLease,
        8 => LeaseGet,
        9 => LeaseGetMutable,
        10 => ResumeLease,
        11 => StepFixedProgress,
        12 => StepSplit,
        13 => StepSplitProgress,
    }
    RunPartitionOp: RunPartitionOperation, "run partition operation" { 0 => Split, 1 => Merge }
    RunSliceOp: RunSliceOperation, "run slice operation" { 0 => Shared, 1 => Mutable }
    ByteRunOp: ByteRunOperation, "byte run operation" {
        0 => InitializeZeroedBytes,
        1 => RetireByteRun,
        2 => RetirePlainRun,
    }
    CoreResidentOp: CoreResidentOperation, "core resident operation" {
        0 => Initialize,
        1 => InitializePinned,
        2 => MoveOut,
        3 => DestroyTake,
        4 => BorrowShared,
        5 => BorrowMut,
        6 => BorrowPinnedMut,
        7 => PinnedAsRef,
        8 => StackBackingOpen,
        9 => StackBackingClose,
        10 => BorrowSlice,
        11 => BorrowSliceMut,
        12 => AdoptZeroed,
        13 => ZeroInitialize,
        14 => RetirePlain,
        15 => Relocate,
    }
    CoreEachOp: CoreEachOperation, "core each operation" {
        0 => EmptyQuantity,
        1 => RetireEmptyQuantity,
        2 => FromOneQuantity,
        3 => IntoOneQuantity,
        4 => SplitQuantity,
        5 => MergeQuantity,
        6 => Empty,
        7 => RetireEmpty,
        8 => FromOne,
        9 => IntoOne,
        10 => Split,
        11 => Merge,
        12 => ShiftLeft,
        13 => ShiftRight,
        14 => BorrowOne,
        15 => BorrowOneMut,
        16 => SparseEmpty,
        17 => SparseRetireEmpty,
        18 => SparseFromOne,
        19 => SparseFromRange,
        20 => SparseIntoRange,
        21 => SparseMerge,
        22 => SparseSplitOne,
        23 => SparseBorrowOne,
        24 => SparseBorrowOneMut,
    }
    Execution: CheckedBoundaryExecution, "checked boundary execution" {
        0 => Provider,
        1 => AccessInitialize,
        2 => AccessMoveOut,
        3 => AccessView,
        4 => EmptyRunRelease,
        5 => AccessRelocate,
        6 => StaticInterruptInstall,
        7 => StaticInterruptContext,
        8 => StaticInterruptBeginCompletion,
        9 => StaticInterruptFinishCompletion,
        10 => HostedPrimitive { operation: HostedOperationWire, requirement: Id },
        11 => NumericPrimitive,
        12 => LayoutTargetFacts,
        13 => OwnedActivation(operation: ActivationOp),
        14 => RunPartition(operation: RunPartitionOp),
        15 => RunSlice(operation: RunSliceOp),
        16 => ByteRun(operation: ByteRunOp),
        17 => StaticInterruptArrivalFrame,
        18 => ZeroedRun { element: Id },
        19 => AlphaConsoleReadByte,
        20 => AlphaConsoleWriteByte,
        21 => CoreResident(operation: CoreResidentOp),
        22 => CoreResidentPinnedFieldMut {
            owner: Id,
            field: Id,
        },
        23 => CoreEach(operation: CoreEachOp),
    }
    Role: BoundaryDeclarationRole, "BoundaryDeclarationRole" { 0 => Callable, 1 => ContractEvidence }
    RequirementKind: BoundaryRequirementKind, "BoundaryRequirementKind" {
        0 => Machine,
        1 => Trait,
        2 => Operator,
    }
    ContentGuarantee: BoundaryContentGuarantee, "BoundaryContentGuarantee" {
        1 => Conservation(guarantee: super::content_wire::Guarantee),
        2 => RetainedBorrow(custody: BorrowCustody),
    }
    PlaceVersion: ContentPlaceVersion, "ContentPlaceVersion" { 1 => Entry, 2 => Current }
    PlaceRoot: RetainedBorrowPlaceRoot, "RetainedBorrowPlaceRoot" {
        1 => Parameter { position: U32, identity: Index },
        2 => Result,
    }
    PlaceSegment: ContentPlaceSegment, "ContentPlaceSegment" {
        1 => Case(identity: Text),
        2 => Field(identity: Text),
        3 => FixedIndex(index: U64),
    }
}

struct NumericIntrinsic;
impl Field<Option<numerics::intrinsics::NumericIntrinsic>> for NumericIntrinsic {
    fn write(
        writer: &mut Writer,
        value: &Option<numerics::intrinsics::NumericIntrinsic>,
    ) -> Result<(), CodecError> {
        // Validate canonical encoding before writing the presence flag so
        // unsupported intrinsics fail without emitting partial wire bytes.
        let encoded = match value {
            None => None,
            Some(meaning) => Some(meaning.canonical_encoding().ok_or(
                CodecError::MalformedStructuralFoundation("unsupported numeric intrinsic meaning"),
            )?),
        };
        writer.boolean(encoded.is_some());
        if let Some(bytes) = encoded {
            writer.bytes(&bytes);
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<Option<numerics::intrinsics::NumericIntrinsic>, CodecError> {
        if !reader.boolean()? {
            return Ok(None);
        }
        let bytes = reader.array::<{ numerics::intrinsics::NumericIntrinsic::ENCODED_SIZE }>()?;
        numerics::intrinsics::NumericIntrinsic::from_canonical_encoding(bytes)
            .map(Some)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "invalid numeric intrinsic meaning",
            ))
    }
}

pub(crate) struct Completion;
impl Field<BoundaryCompletion> for Completion {
    fn write(writer: &mut Writer, value: &BoundaryCompletion) -> Result<(), CodecError> {
        writer.u8(match value {
            BoundaryCompletion::NormalReturn => 0,
            BoundaryCompletion::External(ExternalCompletionKind::ProcessExit) => 1,
        });
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<BoundaryCompletion, CodecError> {
        match reader.u8()? {
            0 => Ok(BoundaryCompletion::NormalReturn),
            1 => Ok(BoundaryCompletion::External(
                ExternalCompletionKind::ProcessExit,
            )),
            tag => Err(CodecError::InvalidTag("BoundaryCompletion", tag)),
        }
    }
}

delegated_fields! {
    ReferenceRegions: Vec<terminal_psi::TerminalDynamicReferenceRegion>
        => super::module_wire::dynamic_dispatch_wire::encode_reference_regions,
           super::module_wire::dynamic_dispatch_wire::decode_reference_regions;
}

pub(crate) fn decode_optional_structural_access(
    reader: &mut Reader<'_>,
) -> Result<Option<StructuralAccess>, CodecError> {
    match reader.u8()? {
        0 => Ok(None),
        tag => Ok(Some(decode_structural_access_tag(tag)?)),
    }
}

#[cfg(test)]
mod execution_tag_tests {
    use super::*;

    #[test]
    fn release_relocation_and_interrupt_terminal_tags_do_not_alias() {
        for (value, tag) in [
            (CheckedBoundaryExecution::EmptyRunRelease, 4),
            (CheckedBoundaryExecution::AccessRelocate, 5),
            (CheckedBoundaryExecution::StaticInterruptInstall, 6),
            (CheckedBoundaryExecution::StaticInterruptContext, 7),
            (CheckedBoundaryExecution::StaticInterruptBeginCompletion, 8),
            (CheckedBoundaryExecution::StaticInterruptFinishCompletion, 9),
            (CheckedBoundaryExecution::StaticInterruptArrivalFrame, 17),
            (CheckedBoundaryExecution::AlphaConsoleReadByte, 19),
            (CheckedBoundaryExecution::AlphaConsoleWriteByte, 20),
        ] {
            let mut writer = Writer::default();
            Execution::write(&mut writer, &value).unwrap();
            let bytes = writer.finish();
            assert_eq!(bytes, [tag]);
            let mut reader = Reader::new(&bytes);
            assert_eq!(Execution::read(&mut reader).unwrap(), value);
            assert_eq!(reader.remaining(), 0);
        }
        for (value, expected) in [
            (
                CheckedBoundaryExecution::RunPartition(RunPartitionOperation::Split),
                [14_u8, 0],
            ),
            (
                CheckedBoundaryExecution::RunPartition(RunPartitionOperation::Merge),
                [14_u8, 1],
            ),
            (
                CheckedBoundaryExecution::RunSlice(RunSliceOperation::Shared),
                [15_u8, 0],
            ),
            (
                CheckedBoundaryExecution::RunSlice(RunSliceOperation::Mutable),
                [15_u8, 1],
            ),
            (
                CheckedBoundaryExecution::ByteRun(ByteRunOperation::InitializeZeroedBytes),
                [16_u8, 0],
            ),
            (
                CheckedBoundaryExecution::ByteRun(ByteRunOperation::RetireByteRun),
                [16_u8, 1],
            ),
            (
                CheckedBoundaryExecution::ByteRun(ByteRunOperation::RetirePlainRun),
                [16_u8, 2],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::Initialize),
                [21_u8, 0],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::InitializePinned),
                [21_u8, 1],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::MoveOut),
                [21_u8, 2],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::DestroyTake),
                [21_u8, 3],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowShared),
                [21_u8, 4],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowMut),
                [21_u8, 5],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowPinnedMut),
                [21_u8, 6],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::PinnedAsRef),
                [21_u8, 7],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::StackBackingOpen),
                [21_u8, 8],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::StackBackingClose),
                [21_u8, 9],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowSlice),
                [21_u8, 10],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowSliceMut),
                [21_u8, 11],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::AdoptZeroed),
                [21_u8, 12],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::ZeroInitialize),
                [21_u8, 13],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::RetirePlain),
                [21_u8, 14],
            ),
            (
                CheckedBoundaryExecution::CoreResident(CoreResidentOperation::Relocate),
                [21_u8, 15],
            ),
        ] {
            let mut writer = Writer::default();
            Execution::write(&mut writer, &value).unwrap();
            let bytes = writer.finish();
            assert_eq!(bytes, expected);
            let mut reader = Reader::new(&bytes);
            assert_eq!(Execution::read(&mut reader).unwrap(), value);
            assert_eq!(reader.remaining(), 0);
        }
        let field_mut = CheckedBoundaryExecution::CoreResidentPinnedFieldMut {
            owner: semantic_vocabulary::StructuralTypeId::new(7).expect("7"),
            field: semantic_vocabulary::StructuralFieldId::new(3).expect("3"),
        };
        let mut writer = Writer::default();
        Execution::write(&mut writer, &field_mut).unwrap();
        let field_bytes = writer.finish();
        let mut reader = Reader::new(&field_bytes);
        assert_eq!(Execution::read(&mut reader).unwrap(), field_mut);
        assert_eq!(reader.remaining(), 0);
        assert!(Execution::read(&mut Reader::new(&[])).is_err());
        assert!(Execution::read(&mut Reader::new(&[14])).is_err());
        assert!(Execution::read(&mut Reader::new(&[14, 2])).is_err());
        assert!(Execution::read(&mut Reader::new(&[15])).is_err());
        assert!(Execution::read(&mut Reader::new(&[15, 2])).is_err());
        assert!(Execution::read(&mut Reader::new(&[16])).is_err());
        assert!(Execution::read(&mut Reader::new(&[16, 3])).is_err());
        assert!(Execution::read(&mut Reader::new(&[21])).is_err());
        assert!(Execution::read(&mut Reader::new(&[21, 16])).is_err());
        assert!(Execution::read(&mut Reader::new(&[22])).is_err());
        for (tag, op) in CoreEachOperation::ALL.into_iter().enumerate() {
            let value = CheckedBoundaryExecution::CoreEach(op);
            let mut writer = Writer::default();
            Execution::write(&mut writer, &value).unwrap();
            let bytes = writer.finish();
            assert_eq!(bytes, [23_u8, tag as u8]);
            let mut reader = Reader::new(&bytes);
            assert_eq!(Execution::read(&mut reader).unwrap(), value);
            assert_eq!(reader.remaining(), 0);
        }
        assert!(Execution::read(&mut Reader::new(&[23])).is_err());
        assert!(Execution::read(&mut Reader::new(&[23, 25])).is_err());
        assert!(Execution::read(&mut Reader::new(&[255])).is_err());
    }
}
