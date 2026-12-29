use super::{MachineBodySlab, OpRow, Span32, WIDE_A, WIDE_B, append, push};
use crate::{
    AtomicAccessEvent, ByteSequencePredicate, ElementViewRegion, FloatResultPolicy, OperationKind,
    ReferenceStorageView, RegisterAccessEvent, ResidentReferenceSource, StructuralArgument,
    StructuralStoreDisposition, TrappingIntegerOperation, machines::ByteSequenceOperand,
};
use semantic_vocabulary::{
    BoundaryMachineId, CallableContractId, ClaimId, IeeeFloatComparisonOperation, IeeeFloatValue,
    IntegerValue, MachineDescriptorId, MachineId, ObligationId, PackedFloatBinaryOperation,
    PackedFloatTernaryOperation, PackedFloatUnaryOperation, PackedIntegerBinaryOperation,
    PackedIntegerTernaryOperation, PackedIntegerUnaryOperation, PlaceId, ScalarApplicationId,
    ScalarBitOperation, ServiceId, StructuralCaseId, StructuralFieldId, StructuralTypeId, ValueId,
};

// Inline variants use the two narrow operand slots, then the full-width
// auxiliary word. The remaining variants select a typed payload column.
// Keep each field in one roster so new variants and fields fail compilation.
macro_rules! operation_rows {
    (
        inline { $($inline:ident {
            $($first:ident: $first_ty:ident
                $(, $second:ident: $second_ty:ident
                    $(, $third:ident: $third_ty:ident)?
                )?
            )?
        })* }
        paths { $($path:ident)* }
        $($payload:ident => $table:ident {
            $($variant:ident { $($field:ident: $ty:ty $(=> $column:ident)?),* })*
        })*
    ) => {
        /// Local scanner tags. Wire tags remain owned by the artifact codec.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        #[repr(u8)]
        pub enum OpTag {
            $($inline,)* $($path,)*
            BooleanConstant, IntegerConstant, IeeeFloatConstant,
            $($($variant,)*)*
        }

        $(pub(super) enum $payload {
            $($variant { $($field: $ty,)* },)*
        })*

        impl OpRow {
            pub(super) fn pack_kind(&mut self, slab: &mut MachineBodySlab, kind: &OperationKind) {
                self.tag = match kind {
                    $(OperationKind::$inline { $($first $(, $second $(, $third)?)?)? } => {
                        $(self.operand_a = slab.narrow($first.get(), &mut self.flags, WIDE_A);
                            $(self.operand_b = slab.narrow($second.get(), &mut self.flags, WIDE_B);
                                $(self.aux = $third.get();)?
                            )?
                        )?
                        OpTag::$inline
                    })*
                    $(OperationKind::$path { source, path } => {
                        self.operand_a = slab.narrow(source.get(), &mut self.flags, WIDE_A);
                        let span = append(&mut slab.path_segments, path);
                        self.operand_b = span.start;
                        self.aux = span.len.into();
                        OpTag::$path
                    })*
                    OperationKind::BooleanConstant { value } => {
                        self.aux = u64::from(*value);
                        OpTag::BooleanConstant
                    }
                    OperationKind::IntegerConstant { value } => {
                        self.pack_integer(slab, *value);
                        OpTag::IntegerConstant
                    }
                    OperationKind::IeeeFloatConstant { value } => {
                        match *value {
                            IeeeFloatValue::Binary32(bits) => self.aux = bits.into(),
                            IeeeFloatValue::Binary64(bits) => {
                                self.operand_a = 1;
                                self.aux = bits;
                            }
                        }
                        OpTag::IeeeFloatConstant
                    }
                    $($(OperationKind::$variant { $($field,)* } => {
                        let payload = $payload::$variant {
                            $($field: store_field!(slab, $field $(, $column)?),)*
                        };
                        self.operand_a = push(&mut slab.$table, payload);
                        OpTag::$variant
                    })*)*
                } as u8;
            }

            pub fn decode_kind(&self, slab: &MachineBodySlab) -> OperationKind {
                match self.tag {
                    $(tag if tag == OpTag::$inline as u8 => OperationKind::$inline {
                        $($first: $first_ty::new(slab.expand(self.operand_a, self.flags, WIDE_A))
                            .expect("first operand"),
                            $($second: $second_ty::new(slab.expand(self.operand_b, self.flags, WIDE_B))
                                .expect("second operand"),
                                $($third: $third_ty::new(self.aux).expect("third operand"),)?
                            )?
                        )?
                    },)*
                    $(tag if tag == OpTag::$path as u8 => OperationKind::$path {
                        source: PlaceId::new(slab.expand(self.operand_a, self.flags, WIDE_A))
                            .expect("path root"),
                        path: Span32 { start: self.operand_b, len: self.aux as u32 }
                            .slice(&slab.path_segments).to_vec(),
                    },)*
                    tag if tag == OpTag::BooleanConstant as u8 => OperationKind::BooleanConstant {
                        value: self.aux != 0,
                    },
                    tag if tag == OpTag::IntegerConstant as u8 => OperationKind::IntegerConstant {
                        value: self.integer(slab),
                    },
                    tag if tag == OpTag::IeeeFloatConstant as u8 => OperationKind::IeeeFloatConstant {
                        value: match self.operand_a {
                            0 => IeeeFloatValue::Binary32(self.aux as u32),
                            1 => IeeeFloatValue::Binary64(self.aux),
                            invalid => panic!("invalid float kind {invalid}"),
                        },
                    },
                    $($(tag if tag == OpTag::$variant as u8 => {
                        let $payload::$variant { $($field,)* } = &slab.$table[self.operand_a as usize]
                            else { panic!("mismatched operation payload") };
                        OperationKind::$variant {
                            $($field: load_field!(slab, $field $(, $column)?),)*
                        }
                    })*)*
                    invalid => panic!("invalid operation tag {invalid}"),
                }
            }
        }
    };
}

impl OpRow {
    fn pack_integer(&mut self, slab: &mut MachineBodySlab, value: IntegerValue) {
        match value {
            IntegerValue::Signed(number) if i64::try_from(number).is_ok() => {
                self.operand_a = 1;
                self.aux = number as u64;
            }
            IntegerValue::Unsigned(number) if u64::try_from(number).is_ok() => {
                self.operand_a = 2;
                self.aux = number as u64;
            }
            IntegerValue::Signed(_) | IntegerValue::Unsigned(_) => {
                self.operand_b = push(&mut slab.i128_consts, value)
            }
        }
    }
    fn integer(&self, slab: &MachineBodySlab) -> IntegerValue {
        match self.operand_a {
            0 => slab.i128_consts[self.operand_b as usize],
            1 => IntegerValue::Signed((self.aux as i64).into()),
            2 => IntegerValue::Unsigned(self.aux.into()),
            invalid => panic!("invalid integer kind {invalid}"),
        }
    }
}

operation_rows! {
    inline {
        ReadTaskRegister { service: ServiceId }
        ReadScalarApplication { application: ScalarApplicationId }
        EstablishNativeCodeLayout { machine: MachineId }
        MachineAddress { machine: MachineId }
        EstablishZeroedStructural {}
        EstablishStructuralLocal {}
        EstablishTrivialAffineLocal { destination: PlaceId }
        SelectMachine { descriptor: MachineDescriptorId }
        NearestIeeeFloatFusedMultiplyAdd { left: ValueId, right: ValueId, addend: ValueId }
        BooleanNot { operand: ValueId }
        BooleanEqual { left: ValueId, right: ValueId }
        IntegerEqual { left: ValueId, right: ValueId }
        IntegerLessThan { left: ValueId, right: ValueId }
        IntegerLessOrEqual { left: ValueId, right: ValueId }
        IntegerBitwiseNot { operand: ValueId }
        IntegerWiden { operand: ValueId }
        IntegerExactCast { operand: ValueId, obligation: ObligationId }
        IntegerBitwiseAnd { left: ValueId, right: ValueId }
        IntegerBitwiseOr { left: ValueId, right: ValueId }
        IntegerBitwiseXor { left: ValueId, right: ValueId }
        WrappingIntegerShiftLeft { value: ValueId, count: ValueId }
        WrappingIntegerShiftRight { value: ValueId, count: ValueId }
        ExactIntegerShiftLeft { value: ValueId, count: ValueId, obligation: ObligationId }
        ExactIntegerShiftRight { value: ValueId, count: ValueId, obligation: ObligationId }
        ExactIntegerAdd { left: ValueId, right: ValueId, obligation: ObligationId }
        ExactIntegerSubtract { left: ValueId, right: ValueId, obligation: ObligationId }
        ExactIntegerMultiply { left: ValueId, right: ValueId, obligation: ObligationId }
        ExactIntegerDivide { left: ValueId, right: ValueId, obligation: ObligationId }
        ExactIntegerRemainder { left: ValueId, right: ValueId, obligation: ObligationId }
        WrappingIntegerDivide { left: ValueId, right: ValueId, obligation: ObligationId }
        WrappingIntegerRemainder { left: ValueId, right: ValueId, obligation: ObligationId }
        SaturatingIntegerDivide { left: ValueId, right: ValueId, obligation: ObligationId }
        SaturatingIntegerRemainder { left: ValueId, right: ValueId, obligation: ObligationId }
        WrappingIntegerAdd { left: ValueId, right: ValueId }
        SaturatingIntegerAdd { left: ValueId, right: ValueId }
        WrappingIntegerSubtract { left: ValueId, right: ValueId }
        SaturatingIntegerSubtract { left: ValueId, right: ValueId }
        WrappingIntegerMultiply { left: ValueId, right: ValueId }
        SaturatingIntegerMultiply { left: ValueId, right: ValueId }
    }
    paths { PrimitiveScalarRead ReleaseReference StructuralLeafCopy }
    CallPayload => call_payloads {
        CallMachine {
            callee: ValueId,
            contract: CallableContractId,
            arguments: Span32 => value_ids,
            erased_arguments: Span32 => scalar_terms,
            erased_proof_arguments: Span32 => proof_terms,
            structural_arguments: Span32 => structural_args,
            claim_transfers: Span32 => claim_transfers,
            requirement_obligations: Span32 => obligations,
            crash_continuations: Span32 => crash_buckets
        }
        Call {
            callee: MachineId,
            arguments: Span32 => value_ids,
            erased_arguments: Span32 => scalar_terms,
            erased_proof_arguments: Span32 => proof_terms,
            requirement_obligations: Span32 => obligations,
            crash_continuations: Span32 => crash_buckets
        }
        CallUnit {
            callee: MachineId,
            arguments: Span32 => value_ids,
            erased_arguments: Span32 => scalar_terms,
            erased_proof_arguments: Span32 => proof_terms,
            structural_arguments: Span32 => structural_args,
            claim_transfers: Span32 => claim_transfers,
            requirement_obligations: Span32 => obligations,
            crash_continuations: Span32 => crash_buckets
        }
        CallStructuralScalar {
            callee: MachineId,
            arguments: Span32 => value_ids,
            erased_arguments: Span32 => scalar_terms,
            erased_proof_arguments: Span32 => proof_terms,
            structural_arguments: Span32 => structural_args,
            claim_transfers: Span32 => claim_transfers,
            requirement_obligations: Span32 => obligations,
            crash_continuations: Span32 => crash_buckets
        }
        CallStructural {
            callee: MachineId,
            structural_arguments: Span32 => structural_args,
            claim_transfers: Span32 => claim_transfers,
            requirement_obligations: Span32 => obligations,
            crash_continuations: Span32 => crash_buckets,
            selected_evidence: Span32 => evidence
        }
        CallStructuralWithScalarArguments {
            callee: MachineId,
            arguments: Span32 => value_ids,
            erased_arguments: Span32 => scalar_terms,
            erased_proof_arguments: Span32 => proof_terms,
            structural_arguments: Span32 => structural_args,
            claim_transfers: Span32 => claim_transfers,
            requirement_obligations: Span32 => obligations,
            crash_continuations: Span32 => crash_buckets,
            selected_evidence: Span32 => evidence
        }
        BoundaryCall {
            boundary: BoundaryMachineId,
            arguments: Span32 => value_ids,
            structural_arguments: Span32 => structural_args,
            completion_receipts: Span32 => receipts,
            requirement_obligations: Span32 => obligations
        }
    }
    RareOp => rare_ops {
        CpuSupports { feature: language_core::cpu_features::CpuFeature }
        ActivateTaskRegister {
            service: ServiceId,
            entries: u16,
            gdt: StructuralArgument,
            task_state: StructuralArgument,
            selector: ValueId,
            scratch: StructuralArgument
        }
        PackedIntegerUnary { operation: PackedIntegerUnaryOperation, source: StructuralArgument }
        PackedIntegerBinary {
            operation: PackedIntegerBinaryOperation,
            left: StructuralArgument,
            right: StructuralArgument
        }
        PackedIntegerTernary {
            operation: PackedIntegerTernaryOperation,
            a: StructuralArgument,
            b: StructuralArgument,
            c: StructuralArgument
        }
        PackedFloatUnary { operation: PackedFloatUnaryOperation, source: StructuralArgument }
        PackedFloatBinary {
            operation: PackedFloatBinaryOperation,
            left: StructuralArgument,
            right: StructuralArgument
        }
        PackedFloatTernary {
            operation: PackedFloatTernaryOperation,
            a: StructuralArgument,
            b: StructuralArgument,
            c: StructuralArgument
        }
        ReloadSegmentDescriptors {
            service: ServiceId,
            entries: u16,
            kind: language_core::descriptor_tables::SegmentReload,
            gdt: StructuralArgument,
            selector: ValueId,
            scratch: StructuralArgument
        }
        ReadSegmentSelector {
            service: ServiceId,
            register: language_core::descriptor_tables::SegmentRegister
        }
        BorrowAt { address: ValueId, element_count: Option<ValueId> }
        UpgradeMutability { source: StructuralArgument }
        StorageAddress { source: StructuralArgument }
        StorageAlignment { source: StructuralArgument }
        FixedArrayLength { source: StructuralArgument }
        GlobalDescriptorTable {
            service: ServiceId,
            operation: language_core::inline_assembly::AsmGlobalDescriptorTableOperation,
            source: StructuralArgument
        }
        FxState {
            operation: language_core::inline_assembly::AsmFxStateOperation,
            source: StructuralArgument
        }
        EstablishAccessReference {
            source: StructuralArgument,
            resident: Option<ResidentReferenceSource>
        }
        EstablishReference { source: StructuralArgument, storage: Option<ReferenceStorageView> }
        EstablishScalarArray { elements: Span32 => value_ids }
        EstablishActivationClaim {
            bound: u64,
            committed: ValueId,
            backing_type: StructuralTypeId,
            established_case: StructuralCaseId,
            rejected_case: StructuralCaseId
        }
        ReleaseActivationClaim { source: StructuralArgument, claim: ClaimId }
        SplitActivationClaim {
            source: StructuralArgument,
            claim: ClaimId,
            bound_at: u64,
            committed_at: ValueId,
            covered_case: StructuralCaseId,
            rejected_case: StructuralCaseId
        }
        MergeActivationClaim {
            lower: StructuralArgument,
            upper: StructuralArgument,
            lower_claim: ClaimId,
            upper_claim: ClaimId,
            covered_case: StructuralCaseId,
            rejected_case: StructuralCaseId
        }
        EstablishStructuralArray { elements: Span32 => structural_args }
        EstablishPrimitiveLocal { value: ValueId, range_obligation: Option<ObligationId> }
        StructuralByteSequenceFieldLength {
            source: PlaceId,
            path: Span32 => path_segments,
            field: StructuralFieldId
        }
        StructuralByteSequenceFieldByteStore {
            destination: PlaceId,
            path: Span32 => path_segments,
            field: StructuralFieldId,
            index: ValueId,
            value: ValueId,
            length: ValueId,
            obligation: ObligationId
        }
        WriteOnlyPrimitiveStore {
            destination: PlaceId,
            path: Span32 => path_segments,
            value: ValueId,
            range_obligation: Option<ObligationId>
        }
        ByteSequenceStore {
            destination: PlaceId,
            source: PlaceId,
            length: ValueId,
            obligation: ObligationId
        }
        StructuralByteSequenceFieldStore {
            destination: PlaceId,
            path: Span32 => path_segments,
            field: StructuralFieldId,
            source: PlaceId,
            length: ValueId,
            obligation: ObligationId
        }
        StructuralByteViewFieldStore {
            destination: PlaceId,
            path: Span32 => path_segments,
            field: Option<StructuralFieldId>,
            source: PlaceId,
            predicate_obligation: Option<ObligationId>
        }
        StructuralByteSequenceFieldRead {
            source: PlaceId,
            path: Span32 => path_segments,
            field: StructuralFieldId,
            index: ValueId,
            length: ValueId,
            obligation: ObligationId
        }
        StructuralScalarFieldStore {
            destination: PlaceId,
            path: Span32 => path_segments,
            field: StructuralFieldId,
            value: ValueId,
            range_obligation: Option<ObligationId>
        }
        MoveStructuralField {
            source: PlaceId,
            path: Span32 => path_segments,
            field: Option<StructuralFieldId>
        }
        StoreStructuralField {
            streaming: bool,
            disposition: StructuralStoreDisposition,
            destination: PlaceId,
            path: Span32 => path_segments,
            field: Option<StructuralFieldId>,
            value: StructuralArgument
        }
        EstablishScalarCase { result_case: StructuralCaseId, fields: Span32 => scalar_fields }
        EstablishStructuralCase { result_case: StructuralCaseId, fields: Span32 => record_fields }
        StructuralCaseMembership {
            source: PlaceId,
            path: Span32 => path_segments,
            case: StructuralCaseId
        }
        MoveStructuralValue { source: StructuralArgument }
        DecomposeStructuralValue { subject: StructuralArgument }
        TransformContent {
            source: StructuralArgument,
            parents: Span32 => structural_args,
            derivations: Span32 => derivations
        }
        StructuralCaseLeafCopy { source: PlaceId, path: Span32 => canonical_paths }
        EstablishByteSequenceConcatenation {
            left: ByteSequenceOperand,
            right: ByteSequenceOperand,
            capacity_obligation: ObligationId
        }
        EstablishByteSequenceLiteral {
            destination: PlaceId,
            bytes: Span32 => bytes,
            qualifications: Span32 => domains
        }
        ByteSequenceLength { source: StructuralArgument }
        ByteSequenceRead {
            source: StructuralArgument,
            index: ValueId,
            length: ValueId,
            obligation: ObligationId
        }
        ByteSequenceWrite {
            destination: StructuralArgument,
            index: ValueId,
            value: ValueId,
            length: ValueId,
            obligation: ObligationId
        }
        ByteSequenceSubslice {
            source: StructuralArgument,
            start: ValueId,
            end: ValueId,
            length: ValueId,
            obligation: ObligationId
        }
        ByteSequencePredicate { operand: ByteSequenceOperand, predicate: ByteSequencePredicate }
        ByteSequenceEqual { left: ByteSequenceOperand, right: ByteSequenceOperand }
        EstablishElementView {
            destination: PlaceId,
            source: StructuralArgument,
            element: StructuralTypeId,
            region: ElementViewRegion
        }
        EstablishMutableElementView {
            destination: PlaceId,
            source: StructuralArgument,
            element: StructuralTypeId,
            region: ElementViewRegion
        }
        ElementViewLength { source: StructuralArgument }
        ElementViewRead {
            source: StructuralArgument,
            index: ValueId,
            length: ValueId,
            obligation: ObligationId,
            path: Span32 => path_segments
        }
        ElementViewSubslice {
            source: StructuralArgument,
            start: ValueId,
            end: ValueId,
            length: ValueId,
            obligation: ObligationId
        }
        ElementViewFixedArray {
            source: StructuralArgument,
            length: ValueId,
            extent: u64,
            obligation: ObligationId
        }
        ElementViewWrite {
            destination: StructuralArgument,
            path: Span32 => path_segments,
            index: ValueId,
            value: ValueId,
            length: ValueId,
            obligation: ObligationId
        }
        EstablishRecord { fields: Span32 => record_fields }
        PortWrite { service: ServiceId, port: u16, value: u8 }
        RegisterAccess { service: Option<ServiceId>, event: RegisterAccessEvent }
        FloatResultPolicy { policy: FloatResultPolicy }
        IeeeFloatCompare { comparison: IeeeFloatComparisonOperation, left: ValueId, right: ValueId }
        ScalarRepresentationView { operand: ValueId, landing_obligation: Option<ObligationId> }
        BooleanStructuralField {
            source: PlaceId,
            path: Span32 => canonical_paths,
            field: StructuralFieldId
        }
        ScalarStructuralField {
            source: PlaceId,
            path: Span32 => canonical_paths,
            field: StructuralFieldId
        }
        IntegerBitOp { operation: ScalarBitOperation, operand: ValueId }
        TrappingInteger { operation: TrappingIntegerOperation }
        AtomicAccess {
            place: PlaceId,
            path: Span32 => path_segments,
            event: AtomicAccessEvent,
            resident_obligation: Option<ObligationId>
        }
        AtomicFence { ordering: language_core::atomic::FenceOrdering }
    }
}
