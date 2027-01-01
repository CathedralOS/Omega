// Mechanism:
// This module owns canonical wire encoding and decoding for `TerminalMachine`
// control-flow blocks (`Block`, `Operation`, `OperationKind`, and `Terminator`).
// `BlockRow` and `OperationRow` serialize the uniform block/operation envelopes,
// while `operation_wire!` splits `OperationKind` into uniform single-tag `rows`
// and custom encodings delegated to `atomic_operations`, `call_operations`,
// `scalar_operations`, and `storage_operations`. Terminator edges live in
// `terminator_wire`, and checked assembly exit constraints live in
// `assembly_exit`.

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
pub(crate) mod id_widths;
use id_widths::{BodyColumns, Family};
mod branch_columns;
#[cfg(test)]
use terminal_psi as psi;
#[cfg(test)]
#[path = "../../../../../machines/body_slab/cold_fixtures.rs"]
mod cold_fixtures;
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

wire_record! {
    BlockRow: Block {
        id: Id,
        parameters: crate::columns::RangeField<ValueDeclarationField>,
        erased_scalar_formals: List<ValueDeclarationField>,
        erased_proof_formals: ProofFormalsField,
        structural_parameters: crate::columns::RangeField<StructuralParameter>,
        operations: crate::columns::RangeField<OperationRow>,
        terminator: TerminatorField,
        assembly_exit: Optional<AssemblyExit>,
    }
}

pub(crate) use body_slab::{read_block_row, write_block_row};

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

macro_rules! operation_field {
    (put $writer:ident, $field:ident, $widths:ident, $kind:ty) => {
        <$kind as Field<_>>::write($writer, $field)
    };
    (put $writer:ident, $field:ident, $widths:ident, $kind:ty, $column:ident) => {
        id_widths::$column::write($writer, $field, $widths)
    };
    (get $reader:ident, $columns:ident, $kind:ty) => {
        <$kind as Field<_>>::read($reader)
    };
    (get $reader:ident, $columns:ident, $kind:ty, $column:ident) => {
        id_widths::$column::read($reader, $columns.as_deref_mut())
    };
}

macro_rules! operation_wire {
    (
        rows { $($tag:literal => $variant:ident $([$($input:ident),+])? { $($field:ident: $kind:ty $(as $column:ident)?),* $(,)? }),* $(,)? }
        encode($writer:ident,$widths:ident) { $($encode_pattern:pat => $encode_body:expr),* $(,)? }
        decode($reader:ident,$columns:ident) { $($decode_tag:pat => $decode_body:expr),* $(,)? }
    ) => {
        fn observe_inputs(widths: &mut id_widths::Widths, kind: &OperationKind) {
            #[allow(unused_variables)]
            match kind {
                $(OperationKind::$variant { $($($input,)+)? $($field),* } => {
                    $($(widths.observe(Family::Value, $input.get());)+)?
                    $($(id_widths::$column::observe(widths,$field);)?)*
                })*
                $($encode_pattern => {
                    widths.observe_custom(kind);
                })*
            }
        }

        fn encode_operation_kind_ref(writer: &mut Writer, kind: &OperationKind) -> Result<(), CodecError> {
            write_kind(writer, kind, None)
        }

        fn write_kind(
            $writer: &mut Writer,
            kind: &OperationKind,
            $widths: Option<id_widths::Widths>,
        ) -> Result<(), CodecError> {
            use wire_fields::*;
            match kind {
                $(OperationKind::$variant { $($($input,)+)? $($field),* } => {
                    $writer.u8($tag);
                    $($(match $widths {
                        Some(directory) => directory.put($writer, Family::Value, $input.get()),
                        None => $writer.id(*$input),
                    })+)?
                    $(operation_field!(put $writer,$field,$widths,$kind $(,$column)?)?;)*
                })*
                $($encode_pattern => {
                    $encode_body;
                })*
            }
            Ok(())
        }

        pub(crate) fn decode_operation_kind($reader: &mut Reader<'_>) -> Result<OperationKind, CodecError> {
            read_kind($reader, None)
        }

        fn read_kind($reader: &mut Reader<'_>, mut $columns: Option<&mut BodyColumns>) -> Result<OperationKind, CodecError> {
            use wire_fields::*;
            Ok(match $reader.u8()? {
                $($tag => OperationKind::$variant {
                    $($($input: match $columns.as_deref_mut() {
                        Some(directory) => directory.value($reader)?,
                        None => $reader.id("ValueId")?,
                    },)+)?
                    $($field: operation_field!(get $reader,$columns,$kind $(,$column)?)?),*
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
        3 => WrappingIntegerAdd [left, right] {  },
        4 => SaturatingIntegerAdd [left, right] {  },
        5 => WrappingIntegerSubtract [left, right] {  },
        6 => SaturatingIntegerSubtract [left, right] {  },
        7 => WrappingIntegerMultiply [left, right] {  },
        8 => SaturatingIntegerMultiply [left, right] {  },
        9 => BooleanNot [operand] {  },
        10 => BooleanEqual [left, right] {  },
        11 => IntegerEqual [left, right] {  },
        12 => IntegerLessThan [left, right] {  },
        13 => IntegerLessOrEqual [left, right] {  },
        14 => IntegerBitwiseAnd [left, right] {  },
        15 => IntegerBitwiseOr [left, right] {  },
        16 => IntegerBitwiseXor [left, right] {  },
        17 => WrappingIntegerShiftLeft [value, count] {  },
        18 => WrappingIntegerShiftRight [value, count] {  },
        19 => IntegerBitwiseNot [operand] {  },
        20 => IntegerWiden [operand] {  },
        21 => IntegerExactCast [operand] { obligation: Id },
        22 => ExactIntegerShiftRight [value, count] { obligation: Id },
        23 => ExactIntegerShiftLeft [value, count] { obligation: Id },
        24 => ExactIntegerAdd [left, right] { obligation: Id },
        25 => ExactIntegerSubtract [left, right] { obligation: Id },
        26 => ExactIntegerMultiply [left, right] { obligation: Id },
        27 => ExactIntegerDivide [left, right] { obligation: Id },
        28 => ExactIntegerRemainder [left, right] { obligation: Id },
        29 => WrappingIntegerDivide [left, right] { obligation: Id },
        30 => WrappingIntegerRemainder [left, right] { obligation: Id },
        31 => SaturatingIntegerDivide [left, right] { obligation: Id },
        32 => SaturatingIntegerRemainder [left, right] { obligation: Id },
        35 => BoundaryCall {
            boundary: Id,
            arguments: Ids as Inputs,
            structural_arguments: Arguments as Places,
            completion_receipts: CompletionReceipts,
            requirement_obligations: Ids,
        },
        36 => PortWrite { service: Id, port: U16, value: U8 },
        37 => EstablishTrivialAffineLocal { destination: Id },
        40 => EstablishByteSequenceLiteral { destination: Id, bytes: Bytes, qualifications: Ids },
        42 => EstablishScalarCase { result_case: Id, fields: ScalarCaseFields },
        43 => WriteOnlyPrimitiveStore {
            destination: Id, path: Path, value: Id, range_obligation: OptionalId,
        },
        44 => IeeeFloatConstant { value: Float },
        45 => NearestIeeeFloatFusedMultiplyAdd [left, right, addend] {  },
        46 => StructuralScalarFieldStore {
            destination: Id, path: Path, field: Id, value: Id, range_obligation: OptionalId,
        },
        47 => ScalarStructuralField { source: Id, path: FieldPath, field: Id },
        58 => StructuralByteSequenceFieldStore {
            destination: Id, path: Path, field: Id, source: Id, length: Id, obligation: Id,
        },
        59 => StructuralByteSequenceFieldLength { source: Id, path: Path, field: Id },
        60 => StructuralByteSequenceFieldByteStore {
            destination: Id, path: Path, field: Id, index: Id, value: Id, length: Id, obligation: Id,
        },
        62 => PrimitiveScalarRead { source: Id, path: Path },
        64 => EstablishScalarArray { elements: Ids as Inputs },
        65 => IeeeFloatCompare { comparison: FloatComparison, left: Id, right: Id },
        66 => StructuralCaseMembership { source: Id, path: Path, case: Id },
        68 => EstablishRecord { fields: RecordFields },
        70 => ReleaseReference { source: Id, path: Path },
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
        100 => StructuralByteViewFieldStore {
            destination: Id, path: Path, field: OptionalField, source: Id, predicate_obligation: OptionalId,
        },
        101 => ScalarRepresentationView [operand] { landing_obligation: OptionalId },
        103 => EstablishStructuralLocal {},
        104 => ByteSequencePredicate { operand: ByteOperand, predicate: Predicate },
        105 => ByteSequenceEqual { left: ByteOperand, right: ByteOperand },
        107 => EstablishStructuralArray { elements: Arguments as Places },
        112 => ElementViewLength { source: Argument },
        113 => ByteSequenceSubslice { source: Argument, start: Id, end: Id, length: Id, obligation: Id },
        114 => ElementViewSubslice { source: Argument, start: Id, end: Id, length: Id, obligation: Id },
        115 => ByteSequenceLength { source: Argument },
        117 => EstablishPrimitiveLocal [value] { range_obligation: OptionalId },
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
            arguments: Ids as Inputs,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            structural_arguments: Arguments as Places,
            claim_transfers: ClaimTransfers,
            requirement_obligations: Ids,
            crash_continuations: CrashRoutes,
        },
        140 => DecomposeStructuralValue { subject: Argument },
        141 => StorageAlignment { source: Argument },
        142 => PackedIntegerBinary { operation: PackedIntegerBinary, left: Argument, right: Argument },
        143 => PackedIntegerUnary { operation: PackedIntegerUnary, source: Argument },
        144 => ElementViewFixedArray { source: Argument, length: Id, extent: U64, obligation: Id },
        145 => BorrowAt { address: Id, element_count: OptionalId },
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
        161 => ScalarSelect [condition, when_true, when_false] {  },
        162 => ScalarClassify [value] {  },
        163 => ScalarDeclassify [value] { service: OptionalId },
        164 => ReclassifyStorage { source: Argument },
    }
    encode(writer,widths) {
        OperationKind::Call {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            requirement_obligations,
            crash_continuations,
        } => call_operations::encode_direct_call(
            widths,
            writer,
            call_operations::DirectCall::Scalar {
                callee: *callee,
                arguments,
                erased_arguments,
                erased_proof_arguments,
                requirement_obligations,
                crash_continuations,
            },
        )?,
        OperationKind::CallUnit {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        } => call_operations::encode_direct_call(
            widths,
            writer,
            call_operations::DirectCall::Unit {
                callee: *callee,
                arguments,
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
            },
        )?,
        OperationKind::CallStructuralScalar {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        } => call_operations::encode_direct_call(
            widths,
            writer,
            call_operations::DirectCall::StructuralScalar {
                callee: *callee,
                arguments,
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
            },
        )?,
        OperationKind::CallStructural {
            callee,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
        } => call_operations::encode_direct_call(
            widths,
            writer,
            call_operations::DirectCall::Structural {
                callee: *callee,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
                selected_evidence,
            },
        )?,
        OperationKind::CallStructuralWithScalarArguments {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
        } => call_operations::encode_direct_call(
            widths,
            writer,
            call_operations::DirectCall::StructuralWithScalarArguments {
                callee: *callee,
                arguments,
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
                selected_evidence,
            },
        )?,
        OperationKind::EstablishReference { source, storage } => {
            storage_operations::encode_establish_reference(writer, source, *storage)?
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
    decode(reader,columns) {
        33 => call_operations::decode_direct_call(columns,reader)?,
        69 => storage_operations::decode_establish_reference(reader)?,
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
        78 => storage_operations::decode_store_structural_field(reader)?,
        160 => storage_operations::decode_element_view_read(reader)?,
        121 => call_operations::decode_register_access(reader)?,
        93 => atomic_operations::decode_atomic_access(reader)?,
    }
}

use crate::columns::{OPERATIONS, Tables};
use crate::packed::{get, put};

use terminal_psi::machines::body_slab::{OperationHeader, ResultFields};
fn write_operation_row(
    tables: &mut Tables<Writer>,
    operation: &Operation,
    columns: &mut BodyColumns,
) -> Result<(), CodecError> {
    write_operation_fields(
        &mut tables[OPERATIONS],
        operation.into(),
        &operation.kind,
        columns,
    )
}

fn write_operation_fields(
    writer: &mut Writer,
    header: OperationHeader<'_>,
    kind: &OperationKind,
    columns: &mut BodyColumns,
) -> Result<(), CodecError> {
    let OperationHeader {
        id,
        static_reach_binding,
        required_contract,
        result,
        suspension_crossing,
    } = header;
    columns.widths.put(writer, Family::Operation, id.get());
    let tag = match &result {
        ResultFields::Unit => 0,
        ResultFields::Scalar(_) => 1,
        ResultFields::Structural(_) => 2,
    };
    let secret_result_bit = match &result {
        ResultFields::Scalar(value) if value.secrecy.is_secret() => 1u8 << 5,
        ResultFields::Unit | ResultFields::Scalar(_) | ResultFields::Structural(_) => 0,
    };
    writer.u8(tag
        | (u8::from(static_reach_binding.is_some()) << 2)
        | (u8::from(required_contract.is_some()) << 3)
        | (u8::from(suspension_crossing.is_some()) << 4)
        | secret_result_bit);
    if let Some(binding) = static_reach_binding {
        put(writer, u64::from(binding));
    }
    if let Some(contract) = required_contract {
        columns.widths.put(writer, Family::Contract, contract.get());
    }
    if let Some(crossing) = suspension_crossing {
        columns.widths.put(writer, Family::Crossing, crossing.get());
    }
    match result {
        ResultFields::Unit => Ok(()),
        ResultFields::Scalar(value) => {
            columns.widths.put(writer, Family::Value, value.id.get());
            crate::scalar_wire::encode_scalar_type(writer, value.scalar_type)?;
            columns
                .widths
                .put(writer, Family::Qualification, value.qualifications.get());
            Ok(())
        }
        ResultFields::Structural(value) => {
            columns.projections.write(writer, &value, columns.widths)
        }
    }?;
    write_kind(writer, kind, Some(columns.widths))
}

fn read_operation_row(
    tables: &mut Tables<Reader<'_>>,
    columns: &mut BodyColumns,
) -> Result<Operation, CodecError> {
    let (header, kind) = read_operation_fields(&mut tables[OPERATIONS], columns)?;
    Ok(header.into_operation(kind))
}

fn read_operation_fields(
    reader: &mut Reader<'_>,
    columns: &mut BodyColumns,
) -> Result<(OperationHeader<'static>, OperationKind), CodecError> {
    use semantic_vocabulary::{ContractId, OperationId, SuspensionCrossingId};

    let id = OperationId::new(columns.widths.read(
        reader,
        &mut columns.observed,
        Family::Operation,
    )?)
    .ok_or(CodecError::ZeroIdentity("operation"))?;
    let flags = reader.u8()?;
    if flags >= 64 || flags & 3 == 3 || (flags & 32 != 0 && flags & 3 != 1) {
        return Err(CodecError::InvalidTag("OperationFlags", flags));
    }
    let static_reach_binding = if flags & 4 != 0 {
        Some(u32::try_from(get(reader)?).map_err(|_| CodecError::NonCanonicalEncoding)?)
    } else {
        None
    };
    let required_contract = if flags & 8 != 0 {
        Some(
            ContractId::new(columns.widths.read(
                reader,
                &mut columns.observed,
                Family::Contract,
            )?)
            .ok_or(CodecError::ZeroIdentity("required contract"))?,
        )
    } else {
        None
    };
    let suspension_crossing = if flags & 16 != 0 {
        Some(
            SuspensionCrossingId::new(columns.widths.read(
                reader,
                &mut columns.observed,
                Family::Crossing,
            )?)
            .ok_or(CodecError::ZeroIdentity("suspension crossing"))?,
        )
    } else {
        None
    };
    let result = match flags & 3 {
        0 => ResultFields::Unit,
        1 => ResultFields::Scalar(terminal_psi::ValueDeclaration {
            id: semantic_vocabulary::ValueId::new(columns.widths.read(
                reader,
                &mut columns.observed,
                Family::Value,
            )?)
            .ok_or(CodecError::ZeroIdentity("value"))?,
            scalar_type: crate::scalar_wire::decode_scalar_type(reader)?,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::new(
                columns
                    .widths
                    .read(reader, &mut columns.observed, Family::Qualification)?,
            ),
            secrecy: if flags & 32 != 0 {
                semantic_vocabulary::ScalarSecrecy::Secret
            } else {
                semantic_vocabulary::ScalarSecrecy::Public
            },
        }),
        2 => ResultFields::Structural(std::borrow::Cow::Owned(columns.projections.read(
            reader,
            columns.widths,
            &mut columns.observed,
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
        read_kind(reader, Some(columns))?,
    ))
}
