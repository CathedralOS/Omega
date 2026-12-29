// Mechanism:
// This module owns canonical wire encoding and decoding for `TerminalMachine`
// control-flow blocks (`Block`, `Operation`, `OperationKind`, and `Terminator`).
// `BlockRow` and `OperationRow` serialize the uniform block/operation envelopes,
// while `operation_wire!` splits `OperationKind` into three buckets: uniform
// single-tag `rows`, `paired` tags that select between two opcodes based on an
// optional trailing `ObligationId`, and custom multi-tag encodings delegated to
// `atomic_operations`, `call_operations`, `scalar_operations`, and
// `storage_operations`. Terminator edges live in `terminator_wire`, and checked
// assembly exit constraints live in `assembly_exit`.

// Scope boundary:
// We encode and decode block syntax and local wire invariants (tag validity,
// non-empty projected paths, service-authority tag agreement). Whole-block
// semantic validation of assembly exits lives in `assembly_exit::validate`, and
// broader module-level checks run after decoding.

// Provenance:
// Wire regression tests for block operations and assembly exits live in
// `assembly_exit/tests.rs`, `element_view_tests.rs`, `operation_row_tests.rs`,
// `owned_value_tests.rs`, `packed_selector_tests.rs`, and `unknown_tag_tests.rs`.

pub(crate) mod assembly_exit;
mod body_slab;
#[cfg(test)]
use terminal_psi as psi;
#[cfg(test)]
#[path = "../../../../../machines/body_slab/fixtures.rs"]
mod fixtures;
use assembly_exit::AssemblyExit;

pub(crate) mod atomic_operations;

pub(crate) mod call_operations;

pub(crate) mod scalar_operations;

pub(crate) mod storage_operations;
pub(crate) mod terminator_wire;

#[cfg(test)]
mod element_view_tests;
#[cfg(test)]
mod operation_row_tests;
#[cfg(test)]
mod owned_value_tests;
#[cfg(test)]
mod packed_selector_tests;
#[cfg(test)]
mod unknown_tag_tests;

use terminal_psi::{Block, Operation, OperationKind, OperationResult};

use super::super::CodecError;
use super::super::machine_wire::{decode_declaration, encode_declaration};
use super::super::proof_term_wire::{decode_proof_formals, encode_proof_formals};
use super::super::structural_result_wire::{decode_operation_result, encode_operation_result};
use super::super::structural_signature_wire::StructuralParameter;
use super::super::wire::{Reader, Writer};
use super::super::wire_fields::{
    self, Field, Id, List, Optional, U32, delegated_fields, wire_enum, wire_record,
};

struct ValueDeclarationField;
impl Field<terminal_psi::ValueDeclaration> for ValueDeclarationField {
    fn write(
        writer: &mut Writer,
        value: &terminal_psi::ValueDeclaration,
    ) -> Result<(), CodecError> {
        encode_declaration(writer, *value)
    }
    fn read(reader: &mut Reader<'_>) -> Result<terminal_psi::ValueDeclaration, CodecError> {
        decode_declaration(reader)
    }
}

delegated_fields! {
    StructuralResultField: terminal_psi::StructuralOperationResult
        => encode_operation_result, decode_operation_result;
    ProofFormalsField: Vec<terminal_psi::ErasedProofFormal>
        => encode_proof_formals, decode_proof_formals;
    TerminatorField: terminal_psi::Terminator
        => terminator_wire::encode_terminator, terminator_wire::decode_terminator;
}

struct OperationKindField;
impl Field<OperationKind> for OperationKindField {
    fn write(writer: &mut Writer, kind: &OperationKind) -> Result<(), CodecError> {
        encode_operation_kind_ref(writer, kind)
    }
    fn read(reader: &mut Reader<'_>) -> Result<OperationKind, CodecError> {
        decode_operation_kind(reader)
    }
}

#[cfg(test)]
fn encode_operation_kind(writer: &mut Writer, kind: OperationKind) -> Result<(), CodecError> {
    encode_operation_kind_ref(writer, &kind)
}

impl Field<terminal_psi::ThinList<terminal_psi::ErasedProofFormal>> for ProofFormalsField {
    fn write(
        writer: &mut Writer,
        value: &terminal_psi::ThinList<terminal_psi::ErasedProofFormal>,
    ) -> Result<(), CodecError> {
        encode_proof_formals(writer, value)
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<terminal_psi::ThinList<terminal_psi::ErasedProofFormal>, CodecError> {
        decode_proof_formals(reader).map(terminal_psi::ThinList::from)
    }
}

struct SharedStructuralResultField;
impl Field<terminal_psi::SlabItem<terminal_psi::StructuralOperationResult>>
    for SharedStructuralResultField
{
    fn write(
        writer: &mut Writer,
        value: &terminal_psi::SlabItem<terminal_psi::StructuralOperationResult>,
    ) -> Result<(), CodecError> {
        StructuralResultField::write(writer, value)
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<terminal_psi::SlabItem<terminal_psi::StructuralOperationResult>, CodecError> {
        StructuralResultField::read(reader).map(terminal_psi::SlabItem::new)
    }
}

wire_enum! {
    OperationResultField: OperationResult, "OperationResult" {
        0 => Unit,
        1 => Scalar(value: ValueDeclarationField),
        2 => Structural(value: SharedStructuralResultField),
    }
}

crate::columns::split_record! {
    BlockRow: Block, BLOCKS, OPERATIONS,
    write_block_row, read_block_row, write_operation_row, read_operation_row,
    {
        id: Id,
        parameters: crate::columns::RangeField<ValueDeclarationField>,
        erased_scalar_formals: List<ValueDeclarationField>,
        erased_proof_formals: ProofFormalsField,
        structural_parameters: crate::columns::RangeField<StructuralParameter>,
    }
    operations: crate::columns::RangeField<OperationRow>,
    {
        terminator: TerminatorField,
        assembly_exit: Optional<AssemblyExit>,
    }
}

wire_record! {
    OperationRow: Operation {
        id: Id,
        static_reach_binding: Optional<U32>,
        required_contract: Optional<Id>,
        result: OperationResultField,
        kind: OperationKindField,
        suspension_crossing: Optional<Id>,
    }
}

pub(crate) fn encode_block(writer: &mut Writer, block: &Block) -> Result<(), CodecError> {
    BlockRow::write(writer, block)
}

pub(crate) fn decode_block(reader: &mut Reader<'_>) -> Result<Block, CodecError> {
    BlockRow::read(reader)
}

#[cfg(test)]
fn encode_operation(writer: &mut Writer, operation: &Operation) -> Result<(), CodecError> {
    OperationRow::write(writer, operation)
}

#[cfg(test)]
pub(crate) fn decode_operation(reader: &mut Reader<'_>) -> Result<Operation, CodecError> {
    OperationRow::read(reader)
}

macro_rules! operation_wire {
    (
        rows { $($tag:literal => $variant:ident { $($field:ident: $kind:ty),* $(,)? }),* $(,)? }
        paired {
            $($absent:literal | $present:literal => $paired:ident {
                $($paired_field:ident: $paired_kind:ty),* ; $optional:ident
            }),* $(,)?
        }
        encode($writer:ident) { $($encode_pattern:pat => $encode_body:expr),* $(,)? }
        decode($reader:ident) { $($decode_tag:pat => $decode_body:expr),* $(,)? }
    ) => {
        fn encode_operation_kind_ref(
            $writer: &mut Writer,
            kind: &OperationKind,
        ) -> Result<(), CodecError> {
            use wire_fields::*;
            match kind {
                $(OperationKind::$variant { $($field),* } => {
                    $writer.u8($tag);
                    $(<$kind as Field<_>>::write($writer, $field)?;)*
                })*
                $(OperationKind::$paired { $($paired_field,)* $optional } => {
                    $writer.u8(if $optional.is_some() { $present } else { $absent });
                    $(<$paired_kind as Field<_>>::write($writer, $paired_field)?;)*
                    if let Some(obligation) = *$optional {
                        $writer.id(obligation);
                    }
                })*
                $($encode_pattern => {
                    $encode_body;
                })*
            }
            Ok(())
        }

        pub(crate) fn decode_operation_kind($reader: &mut Reader<'_>) -> Result<OperationKind, CodecError> {
            use wire_fields::*;
            Ok(match $reader.u8()? {
                $($tag => OperationKind::$variant {
                    $($field: <$kind as Field<_>>::read($reader)?),*
                },)*
                $($absent => OperationKind::$paired {
                    $($paired_field: <$paired_kind as Field<_>>::read($reader)?,)*
                    $optional: None,
                },
                $present => OperationKind::$paired {
                    $($paired_field: <$paired_kind as Field<_>>::read($reader)?,)*
                    $optional: Some($reader.id("ObligationId")?),
                },)*
                $($decode_tag => $decode_body,)*
                tag => return Err(CodecError::InvalidTag("OperationKind", tag)),
            })
        }
    };
}

// @Volatile: OperationKind tags here must stay in sync with
// `source-rust/subsystems/compiler/psi/artifact/wire/encoding.md`.
operation_wire! {
    rows {
        1 => IntegerConstant { value: Integer },
        2 => BooleanConstant { value: Flag },
        3 => WrappingIntegerAdd { left: Id, right: Id },
        4 => SaturatingIntegerAdd { left: Id, right: Id },
        5 => WrappingIntegerSubtract { left: Id, right: Id },
        6 => SaturatingIntegerSubtract { left: Id, right: Id },
        7 => WrappingIntegerMultiply { left: Id, right: Id },
        8 => SaturatingIntegerMultiply { left: Id, right: Id },
        9 => BooleanNot { operand: Id },
        10 => BooleanEqual { left: Id, right: Id },
        11 => IntegerEqual { left: Id, right: Id },
        12 => IntegerLessThan { left: Id, right: Id },
        13 => IntegerLessOrEqual { left: Id, right: Id },
        14 => IntegerBitwiseAnd { left: Id, right: Id },
        15 => IntegerBitwiseOr { left: Id, right: Id },
        16 => IntegerBitwiseXor { left: Id, right: Id },
        17 => WrappingIntegerShiftLeft { value: Id, count: Id },
        18 => WrappingIntegerShiftRight { value: Id, count: Id },
        19 => IntegerBitwiseNot { operand: Id },
        20 => IntegerWiden { operand: Id },
        21 => IntegerExactCast { operand: Id, obligation: Id },
        22 => ExactIntegerShiftRight { value: Id, count: Id, obligation: Id },
        23 => ExactIntegerShiftLeft { value: Id, count: Id, obligation: Id },
        24 => ExactIntegerAdd { left: Id, right: Id, obligation: Id },
        25 => ExactIntegerSubtract { left: Id, right: Id, obligation: Id },
        26 => ExactIntegerMultiply { left: Id, right: Id, obligation: Id },
        27 => ExactIntegerDivide { left: Id, right: Id, obligation: Id },
        28 => ExactIntegerRemainder { left: Id, right: Id, obligation: Id },
        29 => WrappingIntegerDivide { left: Id, right: Id, obligation: Id },
        30 => WrappingIntegerRemainder { left: Id, right: Id, obligation: Id },
        31 => SaturatingIntegerDivide { left: Id, right: Id, obligation: Id },
        32 => SaturatingIntegerRemainder { left: Id, right: Id, obligation: Id },
        33 => Call {
            callee: Id,
            arguments: Ids,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            requirement_obligations: Ids,
            crash_continuations: CrashRoutes,
        },
        34 => CallUnit {
            callee: Id,
            arguments: Ids,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            structural_arguments: Arguments,
            claim_transfers: ClaimTransfers,
            requirement_obligations: Ids,
            crash_continuations: CrashRoutes,
        },
        35 => BoundaryCall {
            boundary: Id,
            arguments: Ids,
            structural_arguments: Arguments,
            completion_receipts: CompletionReceipts,
            requirement_obligations: Ids,
        },
        36 => PortWrite { service: Id, port: U16, value: U8 },
        37 => EstablishTrivialAffineLocal { destination: Id },
        38 => BooleanStructuralField { source: Id, path: FieldPath, field: Id },
        39 => CallStructuralScalar {
            callee: Id,
            arguments: Ids,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            structural_arguments: Arguments,
            claim_transfers: ClaimTransfers,
            requirement_obligations: Ids,
            crash_continuations: CrashRoutes,
        },
        40 => EstablishByteSequenceLiteral { destination: Id, bytes: Bytes, qualifications: Ids },
        41 => CallStructural {
            callee: Id,
            structural_arguments: Arguments,
            claim_transfers: ClaimTransfers,
            requirement_obligations: Ids,
            crash_continuations: CrashRoutes,
            selected_evidence: SelectedEvidence,
        },
        42 => EstablishScalarCase { result_case: Id, fields: ScalarCaseFields },
        44 => IeeeFloatConstant { value: Float },
        45 => NearestIeeeFloatFusedMultiplyAdd { left: Id, right: Id, addend: Id },
        47 => ScalarStructuralField { source: Id, path: FieldPath, field: Id },
        50 => CallStructuralWithScalarArguments {
            callee: Id,
            arguments: Ids,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            structural_arguments: Arguments,
            claim_transfers: ClaimTransfers,
            requirement_obligations: Ids,
            crash_continuations: CrashRoutes,
            selected_evidence: SelectedEvidence,
        },
        58 => StructuralByteSequenceFieldStore {
            destination: Id, path: Path, field: Id, source: Id, length: Id, obligation: Id,
        },
        59 => StructuralByteSequenceFieldLength { source: Id, path: Path, field: Id },
        60 => StructuralByteSequenceFieldByteStore {
            destination: Id, path: Path, field: Id, index: Id, value: Id, length: Id, obligation: Id,
        },
        64 => EstablishScalarArray { elements: Ids },
        65 => IeeeFloatCompare { comparison: FloatComparison, left: Id, right: Id },
        66 => StructuralCaseMembership { source: Id, path: Path, case: Id },
        68 => EstablishRecord { fields: RecordFields },
        77 => MoveStructuralField { source: Id, path: Path, field: OptionalField },
        79 => EstablishElementView { destination: Id, source: Argument, element: Id, region: Region },
        83 => EstablishStructuralCase { result_case: Id, fields: RecordFields },
        84 => StructuralLeafCopy { source: Id, path: Path },
        86 => StructuralByteSequenceFieldRead {
            source: Id, path: Path, field: Id, index: Id, length: Id, obligation: Id,
        },
        91 => TrappingInteger { operation: scalar_operations::TrappingInteger },
        94 => EstablishZeroedStructural {},
        95 => EstablishByteSequenceConcatenation {
            left: ByteOperand, right: ByteOperand, capacity_obligation: Id,
        },
        96 => ByteSequenceStore { destination: Id, source: Id, length: Id, obligation: Id },
        97 => ElementViewWrite {
            destination: Argument, path: Path, index: Id, value: Id, length: Id, obligation: Id,
        },
        98 => EstablishMutableElementView { destination: Id, source: Argument, element: Id, region: Region },
        99 => FloatResultPolicy { policy: scalar_operations::FloatPolicy },
        103 => EstablishStructuralLocal {},
        104 => ByteSequencePredicate { operand: ByteOperand, predicate: Predicate },
        105 => ByteSequenceEqual { left: ByteOperand, right: ByteOperand },
        107 => EstablishStructuralArray { elements: Arguments },
        112 => ElementViewLength { source: Argument },
        113 => ByteSequenceSubslice { source: Argument, start: Id, end: Id, length: Id, obligation: Id },
        114 => ElementViewSubslice { source: Argument, start: Id, end: Id, length: Id, obligation: Id },
        115 => ByteSequenceLength { source: Argument },
        117 => EstablishPrimitiveLocal { value: Id, range_obligation: OptionalId },
        119 => AtomicFence { ordering: atomic_operations::Fence },
        120 => EstablishAccessReference { source: Argument, resident: Resident },
        122 => EstablishNativeCodeLayout { machine: Id },
        123 => StorageAddress { source: Argument },
        124 => MoveStructuralValue { source: Argument },
        127 => EstablishActivationClaim {
            bound: U64, committed: Id, backing_type: Id, established_case: Id, rejected_case: Id,
        },
        128 => ReleaseActivationClaim { source: Argument, claim: Id },
        129 => SplitActivationClaim {
            source: Argument, claim: Id, bound_at: U64, committed_at: Id, covered_case: Id, rejected_case: Id,
        },
        130 => MergeActivationClaim {
            lower: Argument, upper: Argument, lower_claim: Id, upper_claim: Id, covered_case: Id, rejected_case: Id,
        },
        132 => ReadScalarApplication { application: Id },
        133 => GlobalDescriptorTable { service: Id, operation: GlobalDescriptorTable, source: Argument },
        134 => ActivateTaskRegister {
            service: Id, entries: U16, gdt: Argument, task_state: Argument, selector: Id, scratch: Argument,
        },
        135 => ReadTaskRegister { service: Id },
        136 => ReloadSegmentDescriptors {
            service: Id, entries: U16, kind: SegmentReloadKind, gdt: Argument, selector: Id, scratch: Argument,
        },
        137 => ReadSegmentSelector { service: Id, register: SegmentSelectorRegister },
        138 => SelectMachine { descriptor: Id },
        139 => CallMachine {
            callee: Id,
            contract: Id,
            arguments: Ids,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            structural_arguments: Arguments,
            claim_transfers: ClaimTransfers,
            requirement_obligations: Ids,
            crash_continuations: CrashRoutes,
        },
        140 => DecomposeStructuralValue { subject: Argument },
        141 => StorageAlignment { source: Argument },
        142 => PackedIntegerBinary { operation: PackedIntegerBinary, left: Argument, right: Argument },
        143 => PackedIntegerUnary { operation: PackedIntegerUnary, source: Argument },
        144 => ElementViewFixedArray { source: Argument, length: Id, extent: U64, obligation: Id },
        146 => UpgradeMutability { source: Argument },
        147 => FixedArrayLength { source: Argument },
        148 => PackedFloatBinary { operation: PackedFloatBinary, left: Argument, right: Argument },
        149 => PackedFloatTernary { operation: PackedFloatTernary, a: Argument, b: Argument, c: Argument },
        150 => MachineAddress { machine: Id },
        151 => ByteSequenceRead { source: Argument, index: Id, length: Id, obligation: Id },
        152 => ByteSequenceWrite { destination: Argument, index: Id, value: Id, length: Id, obligation: Id },
        153 => PackedFloatUnary { operation: PackedFloatUnary, source: Argument },
        154 => FxState { operation: FxState, source: Argument },
        155 => IntegerBitOp { operation: wire_fields::ScalarBitOp, operand: Id },
        156 => PackedIntegerTernary { operation: wire_fields::PackedIntegerTernary, a: Argument, b: Argument, c: Argument },
        159 => CpuSupports { feature: CpuFeatureField },
    }
    paired {
        100 | 106 => StructuralByteViewFieldStore {
            destination: Id, path: Path, field: OptionalField, source: Id; predicate_obligation
        },
        46 | 75 => StructuralScalarFieldStore {
            destination: Id, path: Path, field: Id, value: Id; range_obligation
        },
        101 | 102 => ScalarRepresentationView { operand: Id; landing_obligation },
    }
    encode(writer) {
        OperationKind::BorrowAt { address, element_count } => {
            writer.u8(if element_count.is_some() { 158 } else { 145 });
            writer.id(*address);
            if let Some(count) = element_count {
                writer.id(*count);
            }
        },
        OperationKind::EstablishReference { source, storage } => {
            storage_operations::encode_establish_reference(writer, source, *storage)?
        },
        OperationKind::ReleaseReference { source, path } => {
            storage_operations::encode_optional_path_op(writer, 70, 108, *source, path)?
        },
        OperationKind::PrimitiveScalarRead { source, path } => {
            storage_operations::encode_optional_path_op(writer, 62, 89, *source, path)?
        },
        OperationKind::TransformContent { source, parents, derivations } => {
            writer.u8(125);
            super::super::structural_place_wire::encode_structural_arguments(
                writer,
                std::slice::from_ref(source),
            )?;
            super::super::structural_place_wire::encode_structural_arguments(writer, parents)?;
            super::super::content_wire::encode_content_transformations(writer, derivations)?;
        },
        OperationKind::StructuralCaseLeafCopy { source, path } => {
            writer.u8(85);
            super::super::structural_field_wire::encode_canonical_structural_field(
                writer, *source, path, "case leaf copy path",
            )?;
        },
        OperationKind::WriteOnlyPrimitiveStore { destination, value, path, range_obligation } => {
            storage_operations::encode_write_only_primitive_store(
                writer, *destination, *value, path, *range_obligation,
            )?
        },
        OperationKind::StoreStructuralField { streaming, disposition, destination, path, field, value } => {
            storage_operations::encode_store_structural_field(
                writer, *destination, *disposition, *streaming, path, *field, value,
            )?
        },
        OperationKind::ElementViewRead { source, index, length, obligation, path } => {
            storage_operations::encode_element_view_read(
                writer, source, *index, *length, *obligation, path,
            )?
        },
        OperationKind::RegisterAccess { service, event } => {
            call_operations::encode_register_access(writer, *service, *event)?
        },
        OperationKind::AtomicAccess { place, path, event, resident_obligation } => {
            atomic_operations::encode_atomic_access(writer, *place, path, *event, *resident_obligation)?
        },
    }
    decode(reader) {
        145 => OperationKind::BorrowAt { address: reader.id("ValueId")?, element_count: None },
        158 => OperationKind::BorrowAt {
            address: reader.id("ValueId")?,
            element_count: Some(reader.id("ValueId")?),
        },
        69 => storage_operations::decode_establish_reference(reader, false)?,
        111 => storage_operations::decode_establish_reference(reader, true)?,
        70 => OperationKind::ReleaseReference { source: reader.id("PlaceId")?, path: Vec::new() },
        108 => OperationKind::ReleaseReference {
            source: reader.id("PlaceId")?,
            path: storage_operations::decode_nonempty_path(reader, "projected release requires a nonempty path")?,
        },
        62 => OperationKind::PrimitiveScalarRead { source: reader.id("PlaceId")?, path: Vec::new() },
        89 => OperationKind::PrimitiveScalarRead {
            source: reader.id("PlaceId")?,
            path: storage_operations::decode_nonempty_path(reader, "empty projected primitive path")?,
        },
        125 => {
            if reader.count()? != 1 {
                return crate::codec_error::malformed(
                    "content transformation requires one payload",
                );
            }
            let source = Argument::read(reader)?;
            OperationKind::TransformContent {
                source,
                parents: super::super::structural_place_wire::decode_structural_arguments(reader)?,
                derivations: super::super::content_wire::decode_content_transformations(reader)?,
            }
        },
        85 => {
            let (source, path) = super::super::structural_field_wire::decode_canonical_structural_field(reader)?;
            OperationKind::StructuralCaseLeafCopy { source, path }
        },
        43 => OperationKind::WriteOnlyPrimitiveStore {
            destination: reader.id("PlaceId")?,
            path: Vec::new(),
            value: reader.id("ValueId")?,
            range_obligation: None,
        },
        90 => OperationKind::WriteOnlyPrimitiveStore {
            destination: reader.id("PlaceId")?,
            path: storage_operations::decode_nonempty_path(reader, "empty projected primitive path")?,
            value: reader.id("ValueId")?,
            range_obligation: None,
        },
        116 => OperationKind::WriteOnlyPrimitiveStore {
            destination: reader.id("PlaceId")?,
            path: super::super::structural_place_wire::decode_structural_path(reader)?,
            value: reader.id("ValueId")?,
            range_obligation: Some(reader.id("ObligationId")?),
        },
        78 => storage_operations::decode_store_structural_field(reader, terminal_psi::StructuralStoreDisposition::Vacant, false)?,
        118 => storage_operations::decode_store_structural_field(reader, terminal_psi::StructuralStoreDisposition::ReplaceDiscardable, false)?,
        157 => storage_operations::decode_store_structural_field(reader, terminal_psi::StructuralStoreDisposition::ReplaceDiscardable, true)?,
        81 => storage_operations::decode_element_view_read(reader, false)?,
        92 => storage_operations::decode_element_view_read(reader, true)?,
        121 => call_operations::decode_register_access(reader, true)?,
        126 => call_operations::decode_register_access(reader, false)?,
        93 => atomic_operations::decode_atomic_access(reader, false)?,
        131 => atomic_operations::decode_atomic_access(reader, true)?,
    }
}

use crate::columns::{OPERATIONS, Tables};
use crate::packed::{get, put};

use terminal_psi::machines::body_slab::{OperationHeader, ResultFields};
fn write_operation_row(
    tables: &mut Tables<Writer>,
    operation: &Operation,
) -> Result<(), CodecError> {
    write_operation_fields(&mut tables[OPERATIONS], operation.into(), &operation.kind)
}

fn write_operation_fields(
    writer: &mut Writer,
    header: OperationHeader<'_>,
    kind: &OperationKind,
) -> Result<(), CodecError> {
    let OperationHeader {
        id,
        static_reach_binding,
        required_contract,
        result,
        suspension_crossing,
    } = header;
    put(writer, id.get());
    let tag = match &result {
        ResultFields::Unit => 0,
        ResultFields::Scalar(_) => 1,
        ResultFields::Structural(_) => 2,
    };
    writer.u8(tag
        | (u8::from(static_reach_binding.is_some()) << 2)
        | (u8::from(required_contract.is_some()) << 3)
        | (u8::from(suspension_crossing.is_some()) << 4));
    if let Some(binding) = static_reach_binding {
        put(writer, u64::from(binding));
    }
    if let Some(contract) = required_contract {
        put(writer, contract.get());
    }
    if let Some(crossing) = suspension_crossing {
        put(writer, crossing.get());
    }
    match result {
        ResultFields::Unit => Ok(()),
        ResultFields::Scalar(value) => ValueDeclarationField::write(writer, &value),
        ResultFields::Structural(value) => StructuralResultField::write(writer, &value),
    }?;
    OperationKindField::write(writer, kind)
}

fn read_operation_row(tables: &mut Tables<Reader<'_>>) -> Result<Operation, CodecError> {
    let (header, kind) = read_operation_fields(&mut tables[OPERATIONS])?;
    Ok(header.into_operation(kind))
}

fn read_operation_fields(
    reader: &mut Reader<'_>,
) -> Result<(OperationHeader<'static>, OperationKind), CodecError> {
    use semantic_vocabulary::{ContractId, OperationId, SuspensionCrossingId};

    let id = OperationId::new(get(reader)?).ok_or(CodecError::ZeroIdentity("operation"))?;
    let flags = reader.u8()?;
    if flags >= 32 || flags & 3 == 3 {
        return Err(CodecError::InvalidTag("OperationFlags", flags));
    }
    let static_reach_binding = if flags & 4 != 0 {
        Some(u32::try_from(get(reader)?).map_err(|_| CodecError::NonCanonicalEncoding)?)
    } else {
        None
    };
    let required_contract = if flags & 8 != 0 {
        Some(ContractId::new(get(reader)?).ok_or(CodecError::ZeroIdentity("required contract"))?)
    } else {
        None
    };
    let suspension_crossing = if flags & 16 != 0 {
        Some(
            SuspensionCrossingId::new(get(reader)?)
                .ok_or(CodecError::ZeroIdentity("suspension crossing"))?,
        )
    } else {
        None
    };
    let result = match flags & 3 {
        0 => ResultFields::Unit,
        1 => ResultFields::Scalar(ValueDeclarationField::read(reader)?),
        2 => ResultFields::Structural(std::borrow::Cow::Owned(StructuralResultField::read(
            reader,
        )?)),
        tag => return Err(CodecError::InvalidTag("OperationResult", tag)),
    };
    Ok((
        OperationHeader {
            id,
            static_reach_binding,
            required_contract,
            suspension_crossing,
            result,
        },
        OperationKindField::read(reader)?,
    ))
}
