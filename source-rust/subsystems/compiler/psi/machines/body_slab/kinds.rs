use super::{OpRow, Span32, WIDE_A, WIDE_B, WaveBodySlab, append, push};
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

/// An operation whose fields live in a payload column. Lowering can build one
/// from side-column spans without allocating an [`OperationKind`].
pub trait OperationPayload {
    fn op_tag(&self) -> OpTag;
    /// Append the payload and return its position.
    fn store(self, slab: &mut WaveBodySlab) -> u32;
}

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

        $(
            /// Fields of the operations stored in one payload column. Each span
            /// names a slice of the side column holding its element type.
            pub enum $payload {
                $($variant { $($field: $ty,)* },)*
            }
            impl OperationPayload for $payload {
                fn op_tag(&self) -> OpTag {
                    match self {
                        $(Self::$variant { .. } => OpTag::$variant,)*
                    }
                }
                fn store(self, slab: &mut WaveBodySlab) -> u32 {
                    push(&mut slab.$table, self)
                }
            }
        )*

        impl OpRow {
            pub fn op_tag(&self) -> Option<OpTag> {
                const TAGS: &[OpTag] = &[
                    $(OpTag::$inline,)* $(OpTag::$path,)*
                    OpTag::BooleanConstant, OpTag::IntegerConstant, OpTag::IeeeFloatConstant,
                    $($(OpTag::$variant,)*)*
                ];
                TAGS.get(self.tag as usize).copied()
            }

            fn visit_inputs(
                &self,
                slab: &WaveBodySlab,
                mut visit: impl FnMut(PlaceId, &[crate::StructuralPathSegment]),
            ) {
                match self.op_tag().expect("invalid operation tag") {
                    $(OpTag::$inline |)* OpTag::BooleanConstant | OpTag::IntegerConstant
                    | OpTag::IeeeFloatConstant => {}
                    $(OpTag::$path)|* => visit(
                        PlaceId::new(slab.expand(self.operand_a, self.flags, WIDE_A))
                            .expect("path root"),
                        Span32 { start: self.operand_b, len: self.aux as u32 }
                            .slice(&slab.path_segments),
                    ),
                    $($(OpTag::$variant => {
                        let payload = &slab.$table[self.operand_a as usize];
                        assert!(matches!(payload, $payload::$variant { .. }), "invalid operation payload");
                        payload.visit_inputs(slab, visit);
                    })*)*
                }
            }

            pub(super) fn pack_kind(&mut self, slab: &mut WaveBodySlab, kind: &OperationKind) {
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
                        self.operand_a = payload.store(slab);
                        OpTag::$variant
                    })*)*
                } as u8;
            }

            pub fn decode_kind(&self, slab: &WaveBodySlab) -> OperationKind {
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
    fn pack_integer(&mut self, slab: &mut WaveBodySlab, value: IntegerValue) {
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
    fn integer(&self, slab: &WaveBodySlab) -> IntegerValue {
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
        ScalarSelect { condition: ValueId, when_true: ValueId, when_false: ValueId }
        ScalarClassify { value: ValueId }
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
        ReclassifyStorage { source: StructuralArgument }
        ScalarDeclassify { value: ValueId, service: Option<ServiceId> }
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

impl OpRow {
    pub fn direct_callee(&self, slab: &WaveBodySlab) -> Option<MachineId> {
        if !matches!(
            self.op_tag().expect("invalid operation tag"),
            OpTag::Call
                | OpTag::CallUnit
                | OpTag::CallStructuralScalar
                | OpTag::CallStructural
                | OpTag::CallStructuralWithScalarArguments
        ) {
            return None;
        }
        match &slab.call_payloads[self.operand_a as usize] {
            CallPayload::Call { callee, .. }
            | CallPayload::CallUnit { callee, .. }
            | CallPayload::CallStructuralScalar { callee, .. }
            | CallPayload::CallStructural { callee, .. }
            | CallPayload::CallStructuralWithScalarArguments { callee, .. } => Some(*callee),
            CallPayload::BoundaryCall { .. } | CallPayload::CallMachine { .. } => {
                panic!("invalid direct call")
            }
        }
    }
    pub fn boundary_callee(&self, slab: &WaveBodySlab) -> Option<BoundaryMachineId> {
        if self.op_tag().expect("invalid operation tag") != OpTag::BoundaryCall {
            return None;
        }
        let CallPayload::BoundaryCall { boundary, .. } =
            &slab.call_payloads[self.operand_a as usize]
        else {
            panic!("invalid boundary call")
        };
        Some(*boundary)
    }
    pub fn structural_result<'body>(
        &self,
        slab: &'body WaveBodySlab,
    ) -> Option<&'body crate::StructuralOperationResult> {
        match self.result_kind {
            0 | 1 => None,
            2 => Some(&slab.structural_results[self.result_meta as usize]),
            invalid => panic!("invalid result {invalid}"),
        }
    }
    pub fn has_static_reach_binding(&self, slab: &WaveBodySlab) -> bool {
        self.flags & super::COLD != 0
            && slab.cold_op_meta[self.id as usize]
                .static_reach_binding
                .is_some()
    }
    pub fn visit_storage_root_uses(&self, slab: &WaveBodySlab, mut visit: impl FnMut(PlaceId)) {
        self.visit_inputs(slab, |root, _| visit(root))
    }
    pub fn has_representation_view(&self, slab: &WaveBodySlab) -> bool {
        let mut found = false;
        self.visit_inputs(slab, |_, path| {
            found |= path.iter().any(|segment| {
                matches!(
                    segment,
                    crate::StructuralPathSegment::RepresentationView { .. }
                )
            })
        });
        found
    }
}

impl CallPayload {
    fn visit_inputs(
        &self,
        slab: &WaveBodySlab,
        mut visit: impl FnMut(PlaceId, &[crate::StructuralPathSegment]),
    ) {
        for argument in self.arguments(slab) {
            visit(argument.place, &argument.path)
        }
    }
    fn arguments<'body>(&self, slab: &'body WaveBodySlab) -> &'body [StructuralArgument] {
        let arguments = match self {
            Self::Call { .. } => return &[],
            Self::CallUnit {
                structural_arguments,
                ..
            }
            | Self::CallStructuralScalar {
                structural_arguments,
                ..
            }
            | Self::CallStructural {
                structural_arguments,
                ..
            }
            | Self::CallStructuralWithScalarArguments {
                structural_arguments,
                ..
            }
            | Self::CallMachine {
                structural_arguments,
                ..
            }
            | Self::BoundaryCall {
                structural_arguments,
                ..
            } => structural_arguments,
        };
        arguments.slice(&slab.structural_args)
    }
}
impl RareOp {
    fn visit_inputs(
        &self,
        slab: &WaveBodySlab,
        mut visit: impl FnMut(PlaceId, &[crate::StructuralPathSegment]),
    ) {
        let mut argument = |value: &StructuralArgument| visit(value.place, &value.path);
        match self {
            Self::ActivateTaskRegister {
                gdt,
                task_state,
                scratch,
                ..
            } => [gdt, task_state, scratch].into_iter().for_each(argument),
            Self::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                [gdt, scratch].into_iter().for_each(argument)
            }
            Self::PackedIntegerBinary { left, right, .. }
            | Self::PackedFloatBinary { left, right, .. }
            | Self::MergeActivationClaim {
                lower: left,
                upper: right,
                ..
            } => [left, right].into_iter().for_each(argument),
            Self::PackedIntegerTernary {
                a: first,
                b: second,
                c: third,
                ..
            }
            | Self::PackedFloatTernary {
                a: first,
                b: second,
                c: third,
                ..
            } => [first, second, third].into_iter().for_each(argument),
            Self::PackedIntegerUnary { source, .. }
            | Self::PackedFloatUnary { source, .. }
            | Self::UpgradeMutability { source }
            | Self::ReclassifyStorage { source }
            | Self::StorageAddress { source }
            | Self::StorageAlignment { source }
            | Self::FixedArrayLength { source }
            | Self::GlobalDescriptorTable { source, .. }
            | Self::FxState { source, .. }
            | Self::EstablishAccessReference { source, .. }
            | Self::EstablishReference { source, .. }
            | Self::ReleaseActivationClaim { source, .. }
            | Self::SplitActivationClaim { source, .. }
            | Self::MoveStructuralValue { source }
            | Self::DecomposeStructuralValue { subject: source }
            | Self::ByteSequenceLength { source }
            | Self::ByteSequenceRead { source, .. }
            | Self::ByteSequenceWrite {
                destination: source,
                ..
            }
            | Self::ByteSequenceSubslice { source, .. }
            | Self::EstablishElementView { source, .. }
            | Self::EstablishMutableElementView { source, .. }
            | Self::ElementViewLength { source }
            | Self::ElementViewSubslice { source, .. }
            | Self::ElementViewFixedArray { source, .. } => argument(source),
            Self::ElementViewRead { source, path, .. }
            | Self::ElementViewWrite {
                destination: source,
                path,
                ..
            } => {
                let segments = path.slice(&slab.path_segments);
                let path = if segments.iter().any(|segment| {
                    matches!(
                        segment,
                        crate::StructuralPathSegment::RepresentationView { .. }
                    )
                }) {
                    segments
                } else {
                    &source.path
                };
                visit(source.place, path);
            }
            Self::EstablishStructuralArray { elements } => elements
                .slice(&slab.structural_args)
                .iter()
                .for_each(argument),
            Self::TransformContent {
                source, parents, ..
            } => {
                argument(source);
                parents
                    .slice(&slab.structural_args)
                    .iter()
                    .for_each(argument)
            }
            Self::EstablishRecord { fields } | Self::EstablishStructuralCase { fields, .. } => {
                for field in fields.slice(&slab.record_fields) {
                    if let crate::RecordFieldValue::Structural(value) = &field.value {
                        argument(value)
                    }
                }
            }
            Self::StructuralByteSequenceFieldLength { source, path, .. }
            | Self::StructuralByteSequenceFieldRead { source, path, .. }
            | Self::MoveStructuralField { source, path, .. }
            | Self::StructuralCaseMembership { source, path, .. }
            | Self::AtomicAccess {
                place: source,
                path,
                ..
            }
            | Self::StructuralByteSequenceFieldByteStore {
                destination: source,
                path,
                ..
            }
            | Self::StructuralScalarFieldStore {
                destination: source,
                path,
                ..
            }
            | Self::WriteOnlyPrimitiveStore {
                destination: source,
                path,
                ..
            } => visit(*source, path.slice(&slab.path_segments)),
            Self::StoreStructuralField {
                destination,
                path,
                value,
                ..
            } => {
                visit(*destination, path.slice(&slab.path_segments));
                visit(value.place, &value.path)
            }
            Self::StructuralByteSequenceFieldStore {
                destination,
                path,
                source,
                ..
            }
            | Self::StructuralByteViewFieldStore {
                destination,
                path,
                source,
                ..
            } => {
                visit(*destination, path.slice(&slab.path_segments));
                visit(*source, &[])
            }
            Self::ByteSequenceStore {
                destination,
                source,
                ..
            } => {
                visit(*destination, &[]);
                visit(*source, &[])
            }
            Self::StructuralCaseLeafCopy { source, .. }
            | Self::ScalarStructuralField { source, .. } => visit(*source, &[]),
            Self::EstablishByteSequenceConcatenation { left, right, .. }
            | Self::ByteSequenceEqual { left, right } => {
                for operand in [left, right] {
                    let projection = operand.storage_projection();
                    visit(projection.root, projection.path)
                }
            }
            Self::ByteSequencePredicate { operand, .. } => {
                let projection = operand.storage_projection();
                visit(projection.root, projection.path)
            }
            Self::RegisterAccess { event, .. } => {
                if let RegisterAccessEvent::PrefetchRead { source, .. } = event {
                    visit(*source, &[])
                }
            }
            Self::CpuSupports { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::BorrowAt { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishActivationClaim { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::EstablishScalarCase { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::PortWrite { .. }
            | Self::FloatResultPolicy { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::IntegerBitOp { .. }
            | Self::TrappingInteger { .. }
            | Self::AtomicFence { .. }
            | Self::ScalarDeclassify { .. } => {}
        }
    }
}

impl OpRow {
    pub fn call_arguments<'body>(&self, slab: &'body WaveBodySlab) -> &'body [StructuralArgument] {
        if matches!(
            self.op_tag().expect("packed tag"),
            OpTag::Call
                | OpTag::CallUnit
                | OpTag::CallStructural
                | OpTag::CallStructuralWithScalarArguments
                | OpTag::CallStructuralScalar
                | OpTag::CallMachine
                | OpTag::BoundaryCall
        ) {
            slab.call_payloads[self.operand_a as usize].arguments(slab)
        } else {
            &[]
        }
    }
    pub fn has_call_claims(&self, slab: &WaveBodySlab) -> bool {
        if !matches!(
            self.op_tag().expect("packed tag"),
            OpTag::Call
                | OpTag::CallUnit
                | OpTag::CallStructural
                | OpTag::CallStructuralWithScalarArguments
                | OpTag::CallStructuralScalar
                | OpTag::CallMachine
                | OpTag::BoundaryCall
        ) {
            return false;
        }
        match &slab.call_payloads[self.operand_a as usize] {
            CallPayload::Call { .. } => false,
            CallPayload::BoundaryCall {
                completion_receipts,
                ..
            } => completion_receipts.len != 0,
            CallPayload::CallMachine {
                claim_transfers, ..
            }
            | CallPayload::CallStructural {
                claim_transfers, ..
            }
            | CallPayload::CallUnit {
                claim_transfers, ..
            }
            | CallPayload::CallStructuralScalar {
                claim_transfers, ..
            }
            | CallPayload::CallStructuralWithScalarArguments {
                claim_transfers, ..
            } => claim_transfers.len != 0,
        }
    }
}
