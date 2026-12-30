use super::psi::{
    AssemblyExitConstraint, AtomicAccessEvent, Block, ByteSequencePredicate, ElementViewRegion,
    ErasedProofFormal, FloatResultPolicy, MemoryOrdering, Operation, OperationKind,
    OperationResult, ProofFormalSource, RegisterAccessEvent, SlabItem, StructuralAccess,
    StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralStoreDisposition,
    SuccessorEdge, TerminalIdentityIndex, Terminator, TrappingIntegerOperation, ValueDeclaration,
    machines::ByteSequenceOperand,
};
use language_core::{
    atomic::FenceOrdering,
    cpu_features::{CpuFeature, X86TargetFeature},
    descriptor_tables::{SegmentRegister, SegmentReload},
    inline_assembly::{
        AsmFxStateOperation, AsmGlobalDescriptorTableOperation, AsmPrivilegeExitKind,
    },
};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, CallableContractId, CanonicalStructuralPathSegment, ClaimId,
    ContractId, CrashCause, EdgeId, ExternalCompletionKind, IeeeFloatComparisonOperation,
    IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, MachineDescriptorId, MachineId,
    ObligationId, OperationId, PackedFloatBinaryOperation, PackedFloatTernaryOperation,
    PackedFloatUnaryOperation, PackedIntegerBinaryOperation, PackedIntegerTernaryOperation,
    PackedIntegerUnaryOperation, PlaceId, ScalarApplicationId, ScalarBitOperation,
    ScalarQualificationSetId, ScalarType, ServiceId, StructuralCaseId, StructuralFieldId,
    StructuralTypeId, SuspensionCrossingId, ValueId, WidthParameter,
};
fn path() -> Vec<StructuralPathSegment> {
    vec![
        StructuralPathSegment::Field(TerminalIdentityIndex(4)),
        StructuralPathSegment::FixedIndex(2),
    ]
}
fn argument() -> StructuralArgument {
    StructuralArgument {
        place: PlaceId::new(u64::MAX).unwrap(),
        path: path().into(),
        access: StructuralAccess::SharedBorrow,
    }
}
fn kinds() -> Vec<OperationKind> {
    let value = ValueId::new(u64::MAX).unwrap();
    let place = PlaceId::new(u64::MAX).unwrap();
    let service = ServiceId::new(42).unwrap();
    vec![
        OperationKind::CpuSupports {
            feature: CpuFeature::X86_64(X86TargetFeature::Sse2),
        },
        OperationKind::ActivateTaskRegister {
            service,
            entries: 16,
            gdt: argument(),
            task_state: argument(),
            selector: value,
            scratch: argument(),
        },
        OperationKind::PackedIntegerUnary {
            operation: PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count: 15 },
            source: argument(),
        },
        OperationKind::PackedIntegerBinary {
            operation: PackedIntegerBinaryOperation::WrappingAddI16x8,
            left: argument(),
            right: argument(),
        },
        OperationKind::PackedIntegerTernary {
            operation: PackedIntegerTernaryOperation::TableLookup2U8x16,
            a: argument(),
            b: argument(),
            c: argument(),
        },
        OperationKind::PackedFloatUnary {
            operation: PackedFloatUnaryOperation::SplatF32x8,
            source: argument(),
        },
        OperationKind::PackedFloatBinary {
            operation: PackedFloatBinaryOperation::AddF32x4,
            left: argument(),
            right: argument(),
        },
        OperationKind::PackedFloatTernary {
            operation: PackedFloatTernaryOperation::FmaF32x4,
            a: argument(),
            b: argument(),
            c: argument(),
        },
        OperationKind::ReadTaskRegister { service },
        OperationKind::ReloadSegmentDescriptors {
            service,
            entries: 16,
            kind: SegmentReload::Code,
            gdt: argument(),
            selector: value,
            scratch: argument(),
        },
        OperationKind::ReadSegmentSelector {
            service,
            register: SegmentRegister::Data,
        },
        OperationKind::ReadScalarApplication {
            application: ScalarApplicationId::new(u64::MAX).unwrap(),
        },
        OperationKind::EstablishNativeCodeLayout {
            machine: MachineId::new(u64::MAX).unwrap(),
        },
        OperationKind::MachineAddress {
            machine: MachineId::new(u64::MAX).unwrap(),
        },
        OperationKind::BorrowAt {
            address: value,
            element_count: None,
        },
        OperationKind::UpgradeMutability { source: argument() },
        OperationKind::StorageAddress { source: argument() },
        OperationKind::StorageAlignment { source: argument() },
        OperationKind::FixedArrayLength { source: argument() },
        OperationKind::GlobalDescriptorTable {
            service,
            operation: AsmGlobalDescriptorTableOperation::Store,
            source: argument(),
        },
        OperationKind::FxState {
            operation: AsmFxStateOperation::Save,
            source: argument(),
        },
        OperationKind::EstablishAccessReference {
            source: argument(),
            resident: None,
        },
        OperationKind::EstablishReference {
            source: argument(),
            storage: None,
        },
        OperationKind::ReleaseReference {
            source: place,
            path: path(),
        },
        OperationKind::EstablishScalarArray {
            elements: vec![value, value],
        },
        OperationKind::EstablishActivationClaim {
            bound: 13,
            committed: ValueId::new(2).unwrap(),
            backing_type: StructuralTypeId::new(u64::MAX).unwrap(),
            established_case: StructuralCaseId::new(u64::MAX).unwrap(),
            rejected_case: StructuralCaseId::new(u64::MAX).unwrap(),
        },
        OperationKind::ReleaseActivationClaim {
            source: argument(),
            claim: ClaimId::new(u64::MAX).unwrap(),
        },
        OperationKind::SplitActivationClaim {
            source: argument(),
            claim: ClaimId::new(u64::MAX).unwrap(),
            bound_at: 13,
            committed_at: ValueId::new(2).unwrap(),
            covered_case: StructuralCaseId::new(u64::MAX).unwrap(),
            rejected_case: StructuralCaseId::new(u64::MAX).unwrap(),
        },
        OperationKind::MergeActivationClaim {
            lower: argument(),
            upper: argument(),
            lower_claim: ClaimId::new(u64::MAX).unwrap(),
            upper_claim: ClaimId::new(u64::MAX).unwrap(),
            covered_case: StructuralCaseId::new(u64::MAX).unwrap(),
            rejected_case: StructuralCaseId::new(u64::MAX).unwrap(),
        },
        OperationKind::EstablishStructuralArray {
            elements: vec![argument()],
        },
        OperationKind::EstablishZeroedStructural {},
        OperationKind::EstablishStructuralLocal {},
        OperationKind::EstablishPrimitiveLocal {
            value,
            range_obligation: None,
        },
        OperationKind::PrimitiveScalarRead {
            source: place,
            path: path(),
        },
        OperationKind::StructuralByteSequenceFieldLength {
            source: place,
            path: path(),
            field: StructuralFieldId::new(u64::MAX).unwrap(),
        },
        OperationKind::StructuralByteSequenceFieldByteStore {
            destination: place,
            path: path(),
            field: StructuralFieldId::new(u64::MAX).unwrap(),
            index: ValueId::new(2).unwrap(),
            value,
            length: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::WriteOnlyPrimitiveStore {
            destination: place,
            path: path(),
            value,
            range_obligation: None,
        },
        OperationKind::ByteSequenceStore {
            destination: place,
            source: place,
            length: value,
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::StructuralByteSequenceFieldStore {
            destination: place,
            path: path(),
            field: StructuralFieldId::new(u64::MAX).unwrap(),
            source: place,
            length: value,
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::StructuralByteViewFieldStore {
            destination: place,
            path: path(),
            field: None,
            source: place,
            predicate_obligation: None,
        },
        OperationKind::StructuralByteSequenceFieldRead {
            source: place,
            path: path(),
            field: StructuralFieldId::new(u64::MAX).unwrap(),
            index: ValueId::new(2).unwrap(),
            length: value,
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::StructuralScalarFieldStore {
            destination: place,
            path: path(),
            field: StructuralFieldId::new(u64::MAX).unwrap(),
            value: ValueId::new(2).unwrap(),
            range_obligation: None,
        },
        OperationKind::MoveStructuralField {
            source: place,
            path: path(),
            field: None,
        },
        OperationKind::StoreStructuralField {
            streaming: false,
            disposition: StructuralStoreDisposition::Vacant,
            destination: place,
            path: path(),
            field: None,
            value: argument(),
        },
        OperationKind::EstablishScalarCase {
            result_case: StructuralCaseId::new(u64::MAX).unwrap(),
            fields: Default::default(),
        },
        OperationKind::EstablishStructuralCase {
            result_case: StructuralCaseId::new(u64::MAX).unwrap(),
            fields: Default::default(),
        },
        OperationKind::StructuralCaseMembership {
            source: place,
            path: path(),
            case: StructuralCaseId::new(u64::MAX).unwrap(),
        },
        OperationKind::MoveStructuralValue { source: argument() },
        OperationKind::DecomposeStructuralValue {
            subject: argument(),
        },
        OperationKind::TransformContent {
            source: argument(),
            parents: vec![argument()],
            derivations: Default::default(),
        },
        OperationKind::StructuralLeafCopy {
            source: place,
            path: path(),
        },
        OperationKind::StructuralCaseLeafCopy {
            source: place,
            path: vec![
                CanonicalStructuralPathSegment::FixedIndex(1),
                CanonicalStructuralPathSegment::FixedIndex(2),
            ],
        },
        OperationKind::EstablishByteSequenceConcatenation {
            left: ByteSequenceOperand::Whole {
                source: argument(),
                length: value,
            },
            right: ByteSequenceOperand::Whole {
                source: argument(),
                length: value,
            },
            capacity_obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::EstablishByteSequenceLiteral {
            destination: place,
            bytes: vec![1, 255],
            qualifications: Default::default(),
        },
        OperationKind::ByteSequenceLength { source: argument() },
        OperationKind::ByteSequenceRead {
            source: argument(),
            index: ValueId::new(2).unwrap(),
            length: value,
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ByteSequenceWrite {
            destination: argument(),
            index: ValueId::new(2).unwrap(),
            value,
            length: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ByteSequenceSubslice {
            source: argument(),
            start: ValueId::new(2).unwrap(),
            end: value,
            length: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ByteSequencePredicate {
            operand: ByteSequenceOperand::Whole {
                source: argument(),
                length: value,
            },
            predicate: ByteSequencePredicate::AsciiOnly,
        },
        OperationKind::ByteSequenceEqual {
            left: ByteSequenceOperand::Whole {
                source: argument(),
                length: value,
            },
            right: ByteSequenceOperand::Whole {
                source: argument(),
                length: value,
            },
        },
        OperationKind::EstablishElementView {
            destination: place,
            source: argument(),
            element: StructuralTypeId::new(u64::MAX).unwrap(),
            region: ElementViewRegion::WholeCollection,
        },
        OperationKind::EstablishMutableElementView {
            destination: place,
            source: argument(),
            element: StructuralTypeId::new(u64::MAX).unwrap(),
            region: ElementViewRegion::WholeCollection,
        },
        OperationKind::ElementViewLength { source: argument() },
        OperationKind::ElementViewRead {
            source: argument(),
            index: ValueId::new(2).unwrap(),
            length: value,
            obligation: ObligationId::new(u64::MAX).unwrap(),
            path: path(),
        },
        OperationKind::ElementViewSubslice {
            source: argument(),
            start: ValueId::new(2).unwrap(),
            end: value,
            length: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ElementViewFixedArray {
            source: argument(),
            length: ValueId::new(2).unwrap(),
            extent: 13,
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ElementViewWrite {
            destination: argument(),
            path: path(),
            index: value,
            value: ValueId::new(2).unwrap(),
            length: value,
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::EstablishTrivialAffineLocal { destination: place },
        OperationKind::EstablishRecord {
            fields: Default::default(),
        },
        OperationKind::SelectMachine {
            descriptor: MachineDescriptorId::new(u64::MAX).unwrap(),
        },
        OperationKind::CallMachine {
            callee: value,
            contract: CallableContractId::new(u64::MAX).unwrap(),
            arguments: vec![value].into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: vec![argument()].into(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
        OperationKind::Call {
            callee: MachineId::new(u64::MAX).unwrap(),
            arguments: vec![value].into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
        OperationKind::CallUnit {
            callee: MachineId::new(u64::MAX).unwrap(),
            arguments: vec![value].into(),
            erased_arguments: vec![semantic_vocabulary::ScalarTerm::Application {
                application: ScalarApplicationId::new(5).unwrap(),
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            }]
            .into(),
            erased_proof_arguments: vec![semantic_vocabulary::ProofTerm::Formal { position: 0 }]
                .into(),
            structural_arguments: vec![argument()].into(),
            claim_transfers: vec![super::psi::ClaimTransfer {
                claim: ClaimId::new(2).unwrap(),
                argument_index: 0,
                path: path().into(),
            }]
            .into(),
            requirement_obligations: vec![ObligationId::new(3).unwrap()].into(),
            crash_continuations: vec![super::psi::CrashRouteBucket {
                cause: CrashCause::Trap,
                alternatives: vec![super::psi::CrashRouteGuard::Truth],
            }]
            .into(),
        },
        OperationKind::CallStructuralScalar {
            callee: MachineId::new(u64::MAX).unwrap(),
            arguments: vec![value].into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: vec![argument()].into(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
        OperationKind::CallStructural {
            callee: MachineId::new(u64::MAX).unwrap(),
            structural_arguments: vec![argument()].into(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
            selected_evidence: Default::default(),
        },
        OperationKind::CallStructuralWithScalarArguments {
            callee: MachineId::new(u64::MAX).unwrap(),
            arguments: vec![value].into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: vec![argument()].into(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
            selected_evidence: Default::default(),
        },
        OperationKind::BoundaryCall {
            boundary: BoundaryMachineId::new(u64::MAX).unwrap(),
            arguments: vec![value].into(),
            structural_arguments: vec![argument()].into(),
            completion_receipts: Default::default(),
            requirement_obligations: Default::default(),
        },
        OperationKind::PortWrite {
            service,
            port: 16,
            value: 2,
        },
        OperationKind::RegisterAccess {
            service: None,
            event: RegisterAccessEvent::CpuPause,
        },
        OperationKind::IntegerConstant {
            value: IntegerValue::Signed(i128::MIN),
        },
        OperationKind::BooleanConstant { value: false },
        OperationKind::IeeeFloatConstant {
            value: IeeeFloatValue::Binary64(u64::MAX),
        },
        OperationKind::FloatResultPolicy {
            policy: FloatResultPolicy::Trapping { raw_result: value },
        },
        OperationKind::IeeeFloatCompare {
            comparison: IeeeFloatComparisonOperation::Equal,
            left: ValueId::new(2).unwrap(),
            right: value,
        },
        OperationKind::ScalarRepresentationView {
            operand: value,
            landing_obligation: None,
        },
        OperationKind::NearestIeeeFloatFusedMultiplyAdd {
            left: value,
            right: ValueId::new(2).unwrap(),
            addend: value,
        },
        OperationKind::BooleanStructuralField {
            source: place,
            path: vec![
                CanonicalStructuralPathSegment::FixedIndex(1),
                CanonicalStructuralPathSegment::FixedIndex(2),
            ],
            field: StructuralFieldId::new(u64::MAX).unwrap(),
        },
        OperationKind::ScalarStructuralField {
            source: place,
            path: vec![
                CanonicalStructuralPathSegment::FixedIndex(1),
                CanonicalStructuralPathSegment::FixedIndex(2),
            ],
            field: StructuralFieldId::new(u64::MAX).unwrap(),
        },
        OperationKind::BooleanNot { operand: value },
        OperationKind::BooleanEqual {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::IntegerEqual {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::IntegerLessThan {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::IntegerLessOrEqual {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::IntegerBitwiseNot { operand: value },
        OperationKind::IntegerBitOp {
            operation: ScalarBitOperation::SwapBytes,
            operand: ValueId::new(2).unwrap(),
        },
        OperationKind::IntegerWiden { operand: value },
        OperationKind::IntegerExactCast {
            operand: value,
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::IntegerBitwiseAnd {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::IntegerBitwiseOr {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::IntegerBitwiseXor {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::WrappingIntegerShiftLeft {
            value,
            count: ValueId::new(2).unwrap(),
        },
        OperationKind::WrappingIntegerShiftRight {
            value,
            count: ValueId::new(2).unwrap(),
        },
        OperationKind::ExactIntegerShiftLeft {
            value,
            count: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ExactIntegerShiftRight {
            value,
            count: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ExactIntegerAdd {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ExactIntegerSubtract {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ExactIntegerMultiply {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ExactIntegerDivide {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::ExactIntegerRemainder {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::WrappingIntegerDivide {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::WrappingIntegerRemainder {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::SaturatingIntegerDivide {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::SaturatingIntegerRemainder {
            left: value,
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(u64::MAX).unwrap(),
        },
        OperationKind::WrappingIntegerAdd {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::SaturatingIntegerAdd {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::WrappingIntegerSubtract {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::SaturatingIntegerSubtract {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::WrappingIntegerMultiply {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::SaturatingIntegerMultiply {
            left: value,
            right: ValueId::new(2).unwrap(),
        },
        OperationKind::TrappingInteger {
            operation: TrappingIntegerOperation::Add {
                left: value,
                right: value,
            },
        },
        OperationKind::AtomicAccess {
            place,
            path: path(),
            event: AtomicAccessEvent::Load {
                ordering: MemoryOrdering::Receive,
            },
            resident_obligation: None,
        },
        OperationKind::AtomicFence {
            ordering: FenceOrdering::Receive,
        },
    ]
}
pub(super) fn blocks() -> Vec<Block> {
    blocks_with_type(ScalarType::Integer(IntegerType::parameterized(
        IntegerSign::Signed,
        WidthParameter {
            owner: MachineId::new(u64::MAX).unwrap(),
            value: ValueId::new(u64::MAX).unwrap(),
        },
    )))
}

pub(super) fn blocks_with_type(scalar_type: ScalarType) -> Vec<Block> {
    let value = ValueId::new(u64::MAX).unwrap();
    let place = PlaceId::new(u64::MAX).unwrap();
    let service = ServiceId::new(42).unwrap();
    let edge = EdgeId::new(u64::MAX).unwrap();
    let target = BlockId::new(u64::MAX).unwrap();
    let terms = [
        Terminator::EliminateEmpty {
            edge,
            source: place,
            path: path(),
        },
        Terminator::InvokeNoNormal {
            edge,
            static_reach_binding: None,
            required_contract: None,
            callee: MachineId::new(u64::MAX).unwrap(),
            arguments: vec![value].into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: vec![argument()].into(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
        Terminator::ExternalCompletion {
            edge,
            boundary: BoundaryMachineId::new(u64::MAX).unwrap(),
            kind: ExternalCompletionKind::ProcessExit,
            arguments: vec![value].into(),
            structural_arguments: vec![argument()].into(),
            requirement_obligations: Default::default(),
            frontier_lower_bound: Default::default(),
        },
        Terminator::Jump {
            edge,
            target,
            arguments: vec![value].into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: vec![argument()].into(),
            cleanup_actions: Default::default(),
        },
        Terminator::Conditional {
            condition: value,
            when_true: SlabItem::new(SuccessorEdge {
                edge,
                target,
                arguments: vec![value].into(),
                erased_arguments: Default::default(),
                erased_proof_arguments: Default::default(),
                structural_arguments: Default::default(),
                cleanup_actions: Default::default(),
            }),
            when_false: SlabItem::new(SuccessorEdge {
                edge,
                target,
                arguments: vec![value].into(),
                erased_arguments: Default::default(),
                erased_proof_arguments: Default::default(),
                structural_arguments: Default::default(),
                cleanup_actions: Default::default(),
            }),
        },
        Terminator::StructuralCase {
            source: place,
            path: path(),
            cases: Default::default(),
        },
        Terminator::Return {
            edge,
            value: ValueId::new(2).unwrap(),
            cleanup_actions: Default::default(),
        },
        Terminator::ReturnUnit {
            edge,
            cleanup_actions: Default::default(),
        },
        Terminator::ReturnStructural {
            edge,
            source: place,
            returned_claims: Default::default(),
            cleanup_actions: Default::default(),
        },
        Terminator::Crash {
            edge,
            cause: CrashCause::Trap,
            site_guard: Default::default(),
            frontier_lower_bound: Default::default(),
        },
        Terminator::PrivilegeExit {
            edge,
            machine_control: service,
            interrupt_control: service,
            kind: AsmPrivilegeExitKind::SystemReturn,
            operands: vec![value, value],
            restored_registers: None,
        },
    ];
    let scalar = ValueDeclaration {
        id: value,
        scalar_type,
        qualifications: ScalarQualificationSetId::new(12),
    };
    let mut blocks: Vec<_> = terms
        .into_iter()
        .map(|term| Block::plain(target, vec![], term))
        .collect();
    let mut operations: Vec<_> = kinds()
        .into_iter()
        .enumerate()
        .map(|(index, kind)| {
            Operation::unsuspended(
                OperationId::new(index as u64 + 1).unwrap(),
                OperationResult::Unit,
                kind,
            )
        })
        .collect();
    operations[0].id = OperationId::new(u64::MAX).unwrap();
    operations[0].static_reach_binding = Some(0);
    operations[0].required_contract = ContractId::new(u64::MAX);
    operations[0].suspension_crossing = SuspensionCrossingId::new(17);
    operations[0].result = OperationResult::Scalar(scalar);
    operations[1].result = OperationResult::Scalar(scalar);
    let structural_type = StructuralTypeId::new(2).unwrap();
    let multiplicity = StructuralMultiplicity::Unrestricted;
    operations[2].result = OperationResult::Structural(SlabItem::new(StructuralOperationResult {
        place,
        structural_type,
        multiplicity,
        qualifications: Default::default(),
        projected_qualifications: Default::default(),
        additional_input_qualifications: Default::default(),
        qualification_establishments: Default::default(),
        claims: Default::default(),
    }));
    blocks[3].operations = operations.split_off(60).into();
    blocks[0].operations = operations.into();
    blocks[2].parameters = vec![scalar].into();
    blocks[2].erased_scalar_formals = vec![scalar].into();
    blocks[2].erased_proof_formals = vec![ErasedProofFormal {
        source: ProofFormalSource::ValueParameter(2),
        type_identity: TerminalIdentityIndex(4),
    }]
    .into();
    blocks[2].structural_parameters = vec![StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type,
        multiplicity,
        access: StructuralAccess::SharedBorrow,
        qualifications: Default::default(),
        projected_qualifications: Default::default(),
        additional_input_qualifications: Default::default(),
    }]
    .into();
    blocks[3].assembly_exit = Some(AssemblyExitConstraint::Adjacent {
        target,
        registers: Default::default(),
    });
    blocks
}
