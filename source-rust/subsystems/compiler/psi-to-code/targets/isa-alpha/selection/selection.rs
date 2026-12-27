// Entry point for lowering `LegalizedScalarFunction` graphs into symbolic
// Alpha instructions (`SelectedFunction`).
//
// `select_with_descriptors` runs a pre-pass over function parameters, block
// structural parameters, and instructions to reserve contiguous 8-byte frame
// word slices (locals, call descriptor scratch, owned-binding swap scratch,
// indirect call-copy scratch, and optional `sret` slot) and populate sorted
// metadata tables for binary-search lookup during block emission. Scalar values
// remain sign- or zero-extended to 64 bits, including after narrow wrapping.
//
// Domain submodules under `selection/`:
// - `layout`: calling-convention placement and structural metadata/layout helpers
// - `operations`: main instruction dispatch (`Selector::operation`)
// - `control_flow`: terminators, returns, structural bindings, parallel copies, and calls
// - `memory`: low-level memory, byte/word copies, storage observation, atomics, and accessors
// - `structural`: local slots, projected paths, scalar arrays, records, and sum/case dispatch
// - `byte_sequences`: byte sequence literals, views, buffers, slices, concat, and predicates
// - `element_views`: structural arrays and local/projected element views
// - `references`: scalar/structural references, raw borrows, byte runs, and activation claims
// - `integer` / `float`: integer and IEEE 754 floating-point lowering
// - `operands`: operand analysis for shared register placement
//
// Provenance: selection unit tests live in `selection/tests.rs`.

#[path = "storage/byte_sequences.rs"]
mod byte_sequences;
#[path = "dispatch/control_flow.rs"]
mod control_flow;
#[path = "storage/element_views.rs"]
mod element_views;
#[path = "scalars/float.rs"]
mod float;
#[path = "scalars/integer.rs"]
mod integer;
#[path = "storage/layout.rs"]
mod layout;
#[path = "storage/memory.rs"]
mod memory;
#[path = "dispatch/operands.rs"]
mod operands;
#[path = "dispatch/operations.rs"]
mod operations;
#[path = "scalars/packed.rs"]
mod packed;
#[path = "dispatch/references.rs"]
mod references;
#[path = "storage/structural.rs"]
mod structural;
#[path = "scalars/wide_integer.rs"]
mod wide_integer;

#[cfg(test)]
use layout::resolve_local_element_view;
use layout::{
    alpha_result_passing, argument, borrowed_argument, byte_sequence_access_width,
    collect_record_fields, collect_sum_fields, owned_argument, register_local_structural_metadata,
    resolve_local_element_view_with_access, resolve_record_field, resolve_structural_array_layout,
    resolve_sum_field, scalar_codec_for_closed, scalar_storage_byte_size,
};

use abstract_operations::StructuralCopyPath;
use calling_conventions::{
    CallingPolicy, ConventionalSumLayout, SumDiscriminantEncoding, ValueClass,
    terminal_layout::{ScalarArrayStorage, StructuralLayoutResolver, StructuralLayouts},
};
use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedRuntimeIndexOperand,
    LegalizedScalarArgument as Argument, LegalizedScalarCall, LegalizedScalarFunction,
    LegalizedScalarInstruction, LegalizedScalarInstructionKind as Operation,
    LegalizedScalarReturnValue as Returned, LegalizedScalarSuccessor,
    LegalizedScalarTerminator as Terminator, LegalizedStructuralBinding,
    LegalizedStructuralCaseSuccessor, native_geometry::NativeGeometry,
};
use semantic_vocabulary::{
    BlockId, ClosedIntegerType, ClosedScalarType, IntegerSign, IntegerType, IntegerValue,
    MachineDescriptorId, PlaceId, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use target_vocabulary::{BoundaryExecutionBinding, NativeCallTarget};
use terminal_psi::{
    AtomicAccessEvent, AtomicReadModifyWrite, ByteSequenceCarrier, ByteSequencePredicate,
    CrashCause, ElementViewRegion, RecordFieldInitializer, RecordFieldValue, StorageLocationQuery,
    StructuralAccess, StructuralPathSegment, StructuralTypeShape,
    control_flow::ByteSequenceOperand,
};

use super::{
    ALPHA_ARGUMENT_REGISTERS, AlphaRuntimeHelper, FIRST_STAGING, FRAME, Instruction, Label,
    MachineId, RESULT, Register, Register::Fixed, Register::Value, STRIDE, ValueId, WORD_BYTES,
};

pub(super) const SCRATCH: Register = Fixed(3);
const RIGHT_SCRATCH: Register = Fixed(4);
pub(super) const AUXILIARY: Register = Fixed(5);
const TEMP1: Register = Fixed(9);
const TEMP2: Register = Fixed(10);
const TEMP3: Register = Fixed(11);
const TEMP4: Register = Fixed(12);
const TEMP5: Register = Fixed(13);
const TEMP6: Register = Fixed(14);
const TEMP7: Register = Fixed(15);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FieldLayout {
    offset: u32,
    byte_size: u32,
    scalar_type: Option<ClosedScalarType>,
}

type FieldKey = (PlaceId, Option<StructuralCaseId>, StructuralFieldId);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CasePayloadLoad {
    field_byte_offset: u32,
    destination: ValueId,
    scalar_type: ClosedScalarType,
}

struct CaseBranch<'a> {
    target: BlockId,
    case_tag: u64,
    payloads: Vec<CasePayloadLoad>,
    structural_bindings: &'a [LegalizedStructuralBinding],
    cleanup_calls: &'a [(target_vocabulary::CallSiteOwner, LegalizedScalarCall)],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockParamKind {
    Borrowed {
        access: StructuralAccess,
        structural_type: StructuralTypeId,
    },
    BorrowedScalar {
        access: StructuralAccess,
    },
    Owned {
        byte_size: u32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LocalByteSequence {
    BoundedOwned { capacity: u64 },
    ViewSlot { writable: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LocalElementView {
    stride: u32,
    element_width: Option<u8>,
    element_scalar: Option<ClosedScalarType>,
    writable: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StructuralArrayLayout {
    stride: u32,
    element_byte_size: u32,
    length: u64,
}

#[derive(Clone, Copy, Debug)]
struct ProjectedPath {
    leaf_type: Option<StructuralTypeId>,
    leaf_scalar: Option<ClosedScalarType>,
    leaf_byte_carrier: Option<ByteSequenceCarrier>,
    leaf_byte_size: u32,
    static_offset: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AlphaResultPassing {
    NoneOrZeroSized,
    DirectWord { byte_size: u32 },
    IndirectSret { byte_size: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArgHome {
    Register(Register),
    Stack(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OwnedArgPassing {
    ZeroSized,
    DirectWord { home: ArgHome, byte_size: u32 },
    IndirectCopy { home: ArgHome, byte_size: u32 },
}

#[derive(Clone, Copy, Debug)]
struct PlaceMeta {
    place: PlaceId,
    slot: Option<usize>,
    structural_type: Option<StructuralTypeId>,
    param_pointer: bool,
    readonly_param: bool,
    scalar_ref_descriptor: bool,
    primitive_scalar: Option<ClosedScalarType>,
    block_param: Option<BlockParamKind>,
    array_local: Option<ScalarArrayStorage>,
    structural_array: Option<StructuralArrayLayout>,
    element_view: Option<LocalElementView>,
    byte_local: Option<LocalByteSequence>,
}

#[derive(Clone, Copy, Debug)]
struct ValueMeta {
    id: ValueId,
    scalar_type: Option<ClosedScalarType>,
    wide_slot: Option<usize>,
}

struct Selector<'a> {
    machine: MachineId,
    descriptors: &'a [(MachineDescriptorId, MachineId)],
    known_constants: &'a [(ValueId, u64)],
    resolver: Option<StructuralLayoutResolver<'a>>,
    native_geometry: Option<NativeGeometry<'a>>,
    result_passing: AlphaResultPassing,
    sret_slot: Option<usize>,
    places: Vec<PlaceMeta>,
    call_descriptor_base: usize,
    call_descriptor_count: usize,
    call_copy_base: usize,
    call_copy_words: usize,
    owned_binding_scratch_base: usize,
    owned_binding_scratch_words: usize,
    record_fields: Vec<(FieldKey, FieldLayout)>,
    sum_cases: Vec<((PlaceId, StructuralCaseId), usize)>,
    values: Vec<ValueMeta>,
    indirect_targets: Vec<MachineId>,
    uses_indirect_dispatch: bool,
    code: Vec<Instruction>,
    next_label: usize,
}

struct Block {
    id: BlockId,
    parameters: Vec<ValueId>,
    has_structural_parameters: bool,
    code: Vec<Instruction>,
}

pub(crate) struct SelectedFunction {
    pub(crate) machine: MachineId,
    pub(crate) locals: usize, // Total 8-byte frame words reserved (locals + scratch + optional sret).
    pub(crate) indirect_targets: Vec<MachineId>, // Address-taken callees referenced by this function.
    pub(crate) uses_indirect_dispatch: bool,
    entry: BlockId,
    prologue: Vec<Instruction>,
    blocks: Vec<Block>,
}

impl SelectedFunction {
    pub(crate) fn instruction_count(&self) -> usize {
        self.prologue.len()
            + self
                .blocks
                .iter()
                .map(|block| block.code.len())
                .sum::<usize>()
    }

    // Threads trivial jump-only blocks (excluding entry and blocks with scalar
    // or structural parameters) so binding/encoding do not emit dead jump chains.
    pub(crate) fn optimize(&mut self) {
        let mut jumps: Vec<(BlockId, BlockId)> = Vec::new();
        for block in &self.blocks {
            if block.id != self.entry
                && block.parameters.is_empty()
                && !block.has_structural_parameters
                && let [
                    Instruction::Label(_),
                    Instruction::Jump(Label::Block(_, next)),
                ] = block.code.as_slice()
                && *next != block.id
            {
                jumps.push((block.id, *next));
            }
        }
        if jumps.is_empty() {
            return;
        }
        sort_by_key_if_needed(&mut jumps, |&(id, _)| id);
        let mut visited: Vec<BlockId> = Vec::new();
        for block in &mut self.blocks {
            for instruction in &mut block.code {
                if let Instruction::Jump(Label::Block(_, target)) = instruction {
                    visited.clear();
                    *target = selected_rewrites::follow_trivial_jumps(
                        *target,
                        |id| {
                            jumps
                                .binary_search_by_key(&id, |&(src, _)| src)
                                .ok()
                                .map(|index| jumps[index].1)
                        },
                        |id| match visited.binary_search(&id) {
                            Ok(_) => false,
                            Err(position) => {
                                visited.insert(position, id);
                                true
                            }
                        },
                    );
                }
            }
        }
    }

    pub(crate) fn into_allocation_input(self) -> (Vec<Instruction>, Vec<allocation::ScalarBlock>) {
        let mut code = self.prologue;
        let blocks = self
            .blocks
            .into_iter()
            .map(|block| {
                let access = operands::block(block.id, block.parameters, &block.code);
                code.extend(block.code);
                access
            })
            .collect();
        (code, blocks)
    }
}

pub(crate) fn select_with_descriptors(
    function: &LegalizedScalarFunction,
    descriptors: &[(MachineDescriptorId, MachineId)],
) -> Result<SelectedFunction, String> {
    if function.call_plan.policy != CallingPolicy::Alpha {
        return Err("invalid Alpha function calling convention".into());
    }
    let result_passing = alpha_result_passing(function.call_plan.result.as_ref())?;
    let mut valid = Ok(());
    function.visit_closed_types(|kind| {
        if valid.is_ok() {
            valid = match kind {
                ClosedScalarType::BooleanBits(_)
                | ClosedScalarType::Callable(_)
                | ClosedScalarType::IeeeFloat(_) => Ok(()),
                ClosedScalarType::Integer(integer) => {
                    integer::width(integer.as_checking()).map(|_| ())
                }
            };
        }
    });
    valid?;
    let mut values: Vec<ValueMeta> = Vec::new();
    let mut known_constants: Vec<(ValueId, u64)> = Vec::new();
    for parameter in &function.parameters {
        values.push(ValueMeta {
            id: parameter.value,
            scalar_type: Some(parameter.scalar_type),
            wide_slot: None,
        });
    }
    for block in &function.blocks {
        for parameter in &block.parameters {
            values.push(ValueMeta {
                id: parameter.value,
                scalar_type: Some(parameter.scalar_type),
                wide_slot: None,
            });
        }
        for instruction in &block.instructions {
            if let Some(result) = &instruction.result {
                values.push(ValueMeta {
                    id: result.value,
                    scalar_type: Some(result.scalar_type),
                    wide_slot: None,
                });
                if !integer::is_wide_integer(result.scalar_type)
                    && let Operation::Constant(value) = &instruction.kind
                {
                    let bits = match *value {
                        IntegerValue::Signed(signed_val) => {
                            i64::try_from(signed_val).ok().map(|v| v as u64)
                        }
                        IntegerValue::Unsigned(unsigned_val) => u64::try_from(unsigned_val).ok(),
                    };
                    if let Some(bits) = bits {
                        known_constants.push((result.value, bits));
                    }
                }
            }
        }
    }
    sort_by_key_if_needed(&mut values, |entry| entry.id);
    values.dedup_by_key(|entry| entry.id);
    sort_by_key_if_needed(&mut known_constants, |&(id, _)| id);
    known_constants.dedup_by_key(|(id, _)| *id);
    let native_geometry = function
        .structural
        .as_ref()
        .map(|contract| -> Result<_, String> {
            let decls = contract.structural_types.as_slice();
            let inputs = contract.structural_types.storage_inputs();
            NativeGeometry::with_storage_inputs(
                decls,
                inputs,
                target::NativeTarget::alpha_bootstrap(),
            )
            .map_err(|error| format!("invalid Alpha native geometry: {error:?}"))
        })
        .transpose()?;
    let structural_geometry = function
        .structural
        .as_ref()
        .map(|contract| -> Result<_, String> {
            let decls = contract.structural_types.as_slice();
            let inputs = contract.structural_types.storage_inputs();
            let resolver = StructuralLayoutResolver::with_storage_inputs(decls, inputs)
                .map_err(|error| format!("invalid Alpha structural type catalog: {error:?}"))?;
            let layouts = StructuralLayouts::with_storage_inputs(decls, inputs)
                .map_err(|error| format!("invalid Alpha structural layouts: {error:?}"))?;
            Ok((resolver, layouts))
        })
        .transpose()?;

    let is_primitive_scalar_type = |ty: StructuralTypeId| -> bool {
        structural_geometry.as_ref().is_some_and(|(resolver, _)| {
            resolver
                .declaration(ty)
                .ok()
                .is_some_and(|decl| matches!(decl.shape, StructuralTypeShape::PrimitiveScalar(_)))
        })
    };
    let is_scalar_reference_type = |ty: StructuralTypeId| -> bool {
        structural_geometry.as_ref().is_some_and(|(resolver, _)| {
            resolver.declaration(ty).ok().is_some_and(|decl| {
                matches!(
                    decl.shape,
                    StructuralTypeShape::Reference { referent, .. }
                        if is_primitive_scalar_type(referent)
                )
            })
        })
    };

    let mut places: Vec<PlaceMeta> = Vec::new();
    let mut structural_param_moves: Vec<(PlaceId, ArgHome)> = Vec::new();
    let mut record_fields: Vec<(FieldKey, FieldLayout)> = Vec::new();
    let mut sum_cases: Vec<((PlaceId, StructuralCaseId), usize)> = Vec::new();
    let mut next_local_word = 0usize;
    if let Some(contract) = &function.structural {
        for parameter in &contract.parameters {
            let meta = match parameter.target.access {
                StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
                    if matches!(
                        parameter.target.shape.class,
                        ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference
                    ) =>
                {
                    let home = borrowed_argument(&parameter.target.placement)?;
                    let meta = reserve_place(
                        &mut places,
                        &mut next_local_word,
                        parameter.target.place,
                        parameter.target.structural_type,
                        WORD_BYTES as usize,
                    )?;
                    meta.param_pointer = true;
                    if parameter.target.shape.class == ValueClass::BorrowedScalarReference {
                        meta.scalar_ref_descriptor = true;
                    }
                    if parameter.target.access == StructuralAccess::SharedBorrow {
                        meta.readonly_param = true;
                    }
                    structural_param_moves.push((parameter.target.place, home));
                    meta
                }
                StructuralAccess::Owned if parameter.target.shape.class == ValueClass::Integer => {
                    let meta = match owned_argument(&parameter.target.placement)? {
                        OwnedArgPassing::ZeroSized => reserve_place(
                            &mut places,
                            &mut next_local_word,
                            parameter.target.place,
                            parameter.target.structural_type,
                            0,
                        )?,
                        OwnedArgPassing::DirectWord { home, .. } => {
                            let meta = reserve_place(
                                &mut places,
                                &mut next_local_word,
                                parameter.target.place,
                                parameter.target.structural_type,
                                WORD_BYTES as usize,
                            )?;
                            structural_param_moves.push((parameter.target.place, home));
                            meta
                        }
                        OwnedArgPassing::IndirectCopy { home, .. } => {
                            let meta = reserve_place(
                                &mut places,
                                &mut next_local_word,
                                parameter.target.place,
                                parameter.target.structural_type,
                                WORD_BYTES as usize,
                            )?;
                            meta.param_pointer = true;
                            structural_param_moves.push((parameter.target.place, home));
                            meta
                        }
                    };
                    if is_scalar_reference_type(parameter.target.structural_type) {
                        meta.scalar_ref_descriptor = true;
                    }
                    meta
                }
                StructuralAccess::Owned
                | StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow => {
                    return Err(format!(
                        "Alpha does not support {:?} ({:?}) structural parameter {:?}",
                        parameter.target.access,
                        parameter.target.shape.class,
                        parameter.target.place
                    ));
                }
            };
            register_local_structural_metadata(
                meta,
                Some(parameter.target.access),
                structural_geometry.as_ref(),
                &mut record_fields,
                &mut sum_cases,
            )?;
        }
    }
    for param in function.block_structural_parameters() {
        let meta = match param.access {
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
                if is_primitive_scalar_type(param.structural_type) =>
            {
                // Store borrowed scalar block descriptors inline as 2 words `{ address, codec }`
                // so edge bindings and swaps never alias across iterations.
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    param.place,
                    param.structural_type,
                    (WORD_BYTES as usize) * 2,
                )?;
                meta.scalar_ref_descriptor = true;
                if param.access == StructuralAccess::SharedBorrow {
                    meta.readonly_param = true;
                }
                meta.block_param = Some(BlockParamKind::BorrowedScalar {
                    access: param.access,
                });
                meta
            }
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow => {
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    param.place,
                    param.structural_type,
                    WORD_BYTES as usize,
                )?;
                meta.param_pointer = true;
                if param.access == StructuralAccess::SharedBorrow {
                    meta.readonly_param = true;
                }
                meta.block_param = Some(BlockParamKind::Borrowed {
                    access: param.access,
                    structural_type: param.structural_type,
                });
                meta
            }
            StructuralAccess::Owned => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha owned block parameter")?;
                let shape = resolver
                    .shape(param.structural_type)
                    .map_err(|error| format!("invalid Alpha block parameter shape: {error:?}"))?;
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha owned block parameter exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    param.place,
                    param.structural_type,
                    byte_size,
                )?;
                if is_scalar_reference_type(param.structural_type) {
                    meta.scalar_ref_descriptor = true;
                }
                meta.block_param = Some(BlockParamKind::Owned {
                    byte_size: shape.byte_size,
                });
                meta
            }
        };
        register_local_structural_metadata(
            meta,
            Some(param.access),
            structural_geometry.as_ref(),
            &mut record_fields,
            &mut sum_cases,
        )?;
    }
    let mut max_call_descriptors = 0usize;
    let mut max_call_copy_words = 0usize;
    let count_call_descriptors = |call: &LegalizedScalarCall| -> usize {
        call.arguments
            .iter()
            .filter(|arg| {
                matches!(
                    arg,
                    Argument::Structural { target, .. }
                        if target.fixed_array_length.is_some()
                            || target.shape.class == ValueClass::BorrowedScalarReference
                )
            })
            .count()
    };
    let count_call_copy_words = |call: &LegalizedScalarCall| -> Result<usize, String> {
        let mut total = 0usize;
        for arg in call.arguments.iter() {
            match arg {
                Argument::Structural { target, .. } if target.access == StructuralAccess::Owned => {
                    if let Ok(OwnedArgPassing::IndirectCopy { byte_size, .. }) =
                        owned_argument(&target.destination)
                    {
                        let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
                        total = total
                            .checked_add(words)
                            .ok_or("Alpha owned call copy scratch overflow")?;
                    }
                }
                Argument::Scalar { placement, .. } => {
                    if let Ok(OwnedArgPassing::IndirectCopy { byte_size, .. }) =
                        owned_argument(placement)
                    {
                        let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
                        total = total
                            .checked_add(words)
                            .ok_or("Alpha wide scalar call copy scratch overflow")?;
                    }
                }
                _ => {}
            }
        }
        Ok(total)
    };
    for instruction in function.instructions() {
        match &instruction.kind {
            Operation::EstablishPrimitiveLocal { result, value, .. } => {
                let closed = ClosedScalarType::try_from(value.scalar_type)
                    .map_err(|_| "unclosed Alpha primitive local scalar type")?;
                let bytes = if integer::is_wide_integer(closed) {
                    16
                } else {
                    WORD_BYTES as usize
                };
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    bytes,
                )?;
                meta.primitive_scalar = Some(closed);
            }
            Operation::PackedIntegerUnary { result, .. }
            | Operation::PackedIntegerBinary { result, .. }
            | Operation::PackedIntegerTernary { result, .. }
            | Operation::PackedFloatUnary { result, .. }
            | Operation::PackedFloatBinary { result, .. }
            | Operation::PackedFloatTernary { result, .. } => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha packed integer operation")?;
                let shape = resolver.shape(result.structural_type).map_err(|error| {
                    format!("invalid Alpha packed integer result shape: {error:?}")
                })?;
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha packed integer result exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                register_local_structural_metadata(
                    meta,
                    None,
                    structural_geometry.as_ref(),
                    &mut record_fields,
                    &mut sum_cases,
                )?;
            }
            Operation::EstablishScalarArray {
                result, storage, ..
            } => {
                let byte_size = usize::try_from(storage.shape().byte_size)
                    .map_err(|_| "Alpha local array exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                meta.array_local = Some(*storage);
            }
            Operation::EstablishStructuralArray { result, shape, .. } => {
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha local structural array exceeds frame geometry")?;
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha structural array")?;
                let layout = resolve_structural_array_layout(resolver, result.structural_type)?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                meta.structural_array = Some(layout);
            }
            Operation::EstablishRecord { result, shape, .. } => {
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha local record exceeds frame geometry")?;
                reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha local record")?;
                collect_record_fields(
                    resolver,
                    result.place,
                    result.structural_type,
                    &mut record_fields,
                )?;
            }
            Operation::EstablishCase { result, layout, .. }
            | Operation::AtomicAccess {
                outcome: Some((result, layout)),
                ..
            } => {
                let byte_size = usize::try_from(layout.shape.byte_size)
                    .map_err(|_| "Alpha local sum exceeds frame geometry")?;
                reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha local sum")?;
                collect_sum_fields(
                    resolver,
                    result.place,
                    result.structural_type,
                    layout,
                    &mut record_fields,
                    &mut sum_cases,
                )?;
            }
            Operation::EstablishZeroedStructural { result, shape }
            | Operation::EstablishStructuralLocal { result, shape }
            | Operation::StructuralLeafCopy { result, shape, .. } => {
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha local structural slot exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                register_local_structural_metadata(
                    meta,
                    None,
                    structural_geometry.as_ref(),
                    &mut record_fields,
                    &mut sum_cases,
                )?;
            }
            Operation::EstablishByteSequenceLiteral {
                destination,
                structural_type,
                ..
            } => {
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    destination.id,
                    structural_type.id,
                    16,
                )?;
                meta.byte_local = Some(LocalByteSequence::ViewSlot { writable: false });
            }
            Operation::ByteSequenceSubslice { result, .. } => {
                let writable = structural_geometry.as_ref().is_some_and(|(resolver, _)| {
                    resolver
                        .declaration(result.structural_type)
                        .ok()
                        .is_some_and(|decl| {
                            matches!(
                                decl.shape,
                                StructuralTypeShape::ByteSequence(
                                    ByteSequenceCarrier::BorrowedView {
                                        access: Some(StructuralAccess::MutableBorrow),
                                    }
                                )
                            )
                        })
                });
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    16,
                )?;
                meta.byte_local = Some(LocalByteSequence::ViewSlot { writable });
            }
            Operation::EstablishByteSequenceConcatenation { result, .. } => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha byte concatenation")?;
                let shape = resolver.shape(result.structural_type).map_err(|error| {
                    format!("invalid Alpha byte concatenation shape: {error:?}")
                })?;
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha byte concatenation exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                register_local_structural_metadata(
                    meta,
                    None,
                    structural_geometry.as_ref(),
                    &mut record_fields,
                    &mut sum_cases,
                )?;
            }
            Operation::ElementViewFixedArray { result, source, .. }
            | Operation::ElementViewSubslice { result, source, .. } => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha element view")?;
                let decl = resolver
                    .declaration(result.structural_type)
                    .map_err(|error| format!("unknown Alpha element view type: {error:?}"))?;
                if let StructuralTypeShape::Reference { access, .. } = decl.shape {
                    let meta = reserve_place(
                        &mut places,
                        &mut next_local_word,
                        result.place,
                        result.structural_type,
                        WORD_BYTES as usize,
                    )?;
                    if access == StructuralAccess::SharedBorrow {
                        meta.readonly_param = true;
                    }
                } else {
                    let view = resolve_local_element_view_with_access(
                        resolver,
                        result.structural_type,
                        Some(source.access),
                    )?;
                    let meta = reserve_place(
                        &mut places,
                        &mut next_local_word,
                        result.place,
                        result.structural_type,
                        16,
                    )?;
                    if matches!(
                        decl.shape,
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                    ) {
                        meta.byte_local = Some(LocalByteSequence::ViewSlot {
                            writable: view.writable,
                        });
                    }
                    meta.element_view = Some(view);
                }
            }
            Operation::EstablishElementView { result, source, .. } => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha element view")?;
                let decl = resolver
                    .declaration(result.structural_type)
                    .map_err(|error| format!("unknown Alpha element view type: {error:?}"))?;
                match decl.shape {
                    StructuralTypeShape::ElementView { .. } => {
                        let view = resolve_local_element_view_with_access(
                            resolver,
                            result.structural_type,
                            Some(source.access),
                        )?;
                        let meta = reserve_place(
                            &mut places,
                            &mut next_local_word,
                            result.place,
                            result.structural_type,
                            16,
                        )?;
                        meta.element_view = Some(view);
                    }
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        access,
                    }) => {
                        let meta = reserve_place(
                            &mut places,
                            &mut next_local_word,
                            result.place,
                            result.structural_type,
                            16,
                        )?;
                        meta.byte_local = Some(LocalByteSequence::ViewSlot {
                            writable: access == Some(StructuralAccess::MutableBorrow),
                        });
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => {
                        return Err(format!(
                            "unsupported Alpha EstablishElementView result type {:?}",
                            result.structural_type
                        ));
                    }
                }
            }
            Operation::EstablishReference { result, .. }
            | Operation::EstablishAccessReference { result, .. } => {
                let byte_size = if let Some((resolver, _)) = &structural_geometry {
                    usize::try_from(
                        resolver
                            .shape(result.structural_type)
                            .map_err(|error| format!("invalid Alpha reference shape: {error:?}"))?
                            .byte_size,
                    )
                    .map_err(|_| "Alpha reference exceeds frame geometry")?
                } else {
                    WORD_BYTES as usize
                };
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                if is_scalar_reference_type(result.structural_type) {
                    meta.scalar_ref_descriptor = true;
                }
            }
            Operation::UpgradeMutability { result, .. } => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha UpgradeMutability")?;
                let decl = resolver
                    .declaration(result.structural_type)
                    .map_err(|error| format!("unknown Alpha UpgradeMutability type: {error:?}"))?;
                match decl.shape {
                    StructuralTypeShape::ElementView { .. } => {
                        let view = resolve_local_element_view_with_access(
                            resolver,
                            result.structural_type,
                            Some(StructuralAccess::MutableBorrow),
                        )?;
                        let meta = reserve_place(
                            &mut places,
                            &mut next_local_word,
                            result.place,
                            result.structural_type,
                            16,
                        )?;
                        meta.element_view = Some(view);
                    }
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        ..
                    }) => {
                        let meta = reserve_place(
                            &mut places,
                            &mut next_local_word,
                            result.place,
                            result.structural_type,
                            16,
                        )?;
                        meta.byte_local = Some(LocalByteSequence::ViewSlot { writable: true });
                    }
                    StructuralTypeShape::Reference { .. } => {
                        let byte_size = usize::try_from(
                            resolver
                                .shape(result.structural_type)
                                .map_err(|error| {
                                    format!("invalid Alpha reference shape: {error:?}")
                                })?
                                .byte_size,
                        )
                        .map_err(|_| "Alpha reference exceeds frame geometry")?;
                        let meta = reserve_place(
                            &mut places,
                            &mut next_local_word,
                            result.place,
                            result.structural_type,
                            byte_size,
                        )?;
                        if is_scalar_reference_type(result.structural_type) {
                            meta.scalar_ref_descriptor = true;
                        }
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => {
                        return Err(format!(
                            "unsupported Alpha UpgradeMutability result type {:?}",
                            result.structural_type
                        ));
                    }
                }
            }
            Operation::BorrowAt {
                result,
                element_count,
                ..
            } => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha BorrowAt")?;
                let decl = resolver
                    .declaration(result.structural_type)
                    .map_err(|error| format!("unknown Alpha BorrowAt type: {error:?}"))?;
                if element_count.is_some() {
                    match decl.shape {
                        StructuralTypeShape::ElementView { .. } => {
                            let view = resolve_local_element_view_with_access(
                                resolver,
                                result.structural_type,
                                Some(StructuralAccess::SharedBorrow),
                            )?;
                            let meta = reserve_place(
                                &mut places,
                                &mut next_local_word,
                                result.place,
                                result.structural_type,
                                16,
                            )?;
                            meta.element_view = Some(view);
                        }
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            access,
                        }) => {
                            let meta = reserve_place(
                                &mut places,
                                &mut next_local_word,
                                result.place,
                                result.structural_type,
                                16,
                            )?;
                            meta.byte_local = Some(LocalByteSequence::ViewSlot {
                                writable: access == Some(StructuralAccess::MutableBorrow),
                            });
                        }
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => {
                            return Err(format!(
                                "unsupported Alpha slice BorrowAt result type {:?}",
                                result.structural_type
                            ));
                        }
                    }
                } else {
                    let StructuralTypeShape::Reference { access, .. } = decl.shape else {
                        return Err(format!(
                            "unsupported Alpha BorrowAt result type {:?}",
                            result.structural_type
                        ));
                    };
                    if !matches!(
                        access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    ) {
                        return Err(format!(
                            "unsupported Alpha BorrowAt access {access:?} for {:?}",
                            result.structural_type
                        ));
                    }
                    let byte_size = usize::try_from(
                        resolver
                            .shape(result.structural_type)
                            .map_err(|error| format!("invalid Alpha BorrowAt shape: {error:?}"))?
                            .byte_size,
                    )
                    .map_err(|_| "Alpha BorrowAt reference exceeds frame geometry")?;
                    let meta = reserve_place(
                        &mut places,
                        &mut next_local_word,
                        result.place,
                        result.structural_type,
                        byte_size,
                    )?;
                    if is_scalar_reference_type(result.structural_type) {
                        meta.scalar_ref_descriptor = true;
                    }
                    if access == StructuralAccess::SharedBorrow {
                        meta.readonly_param = true;
                    }
                }
            }
            Operation::CoreResidentStore {
                result,
                result_byte_size,
                ..
            }
            | Operation::CoreResidentLoad {
                result,
                result_byte_size,
                ..
            } => {
                let slot_size = usize::try_from((*result_byte_size).max(1))
                    .map_err(|_| "Alpha core::memory::resident result exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    slot_size,
                )?;
                if is_scalar_reference_type(result.structural_type) {
                    meta.scalar_ref_descriptor = true;
                }
                register_local_structural_metadata(
                    meta,
                    None,
                    structural_geometry.as_ref(),
                    &mut record_fields,
                    &mut sum_cases,
                )?;
            }
            Operation::CoreResidentProject {
                result,
                address_source,
                ..
            } => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha CoreResidentProject")?;
                let decl = resolver
                    .declaration(result.structural_type)
                    .map_err(|error| {
                        format!("unknown Alpha CoreResidentProject type: {error:?}")
                    })?;
                if matches!(
                    address_source,
                    target_vocabulary::CoreResidentAddressSource::Slice { .. }
                ) {
                    match decl.shape {
                        StructuralTypeShape::ElementView { .. } => {
                            let view = resolve_local_element_view_with_access(
                                resolver,
                                result.structural_type,
                                Some(StructuralAccess::SharedBorrow),
                            )?;
                            let meta = reserve_place(
                                &mut places,
                                &mut next_local_word,
                                result.place,
                                result.structural_type,
                                16,
                            )?;
                            meta.element_view = Some(view);
                        }
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            access,
                        }) => {
                            let meta = reserve_place(
                                &mut places,
                                &mut next_local_word,
                                result.place,
                                result.structural_type,
                                16,
                            )?;
                            meta.byte_local = Some(LocalByteSequence::ViewSlot {
                                writable: access == Some(StructuralAccess::MutableBorrow),
                            });
                        }
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => {
                            return Err(format!(
                                "unsupported Alpha slice CoreResidentProject result type {:?}",
                                result.structural_type
                            ));
                        }
                    }
                } else {
                    let StructuralTypeShape::Reference { access, .. } = decl.shape else {
                        return Err(format!(
                            "unsupported Alpha CoreResidentProject result type {:?}",
                            result.structural_type
                        ));
                    };
                    if !matches!(
                        access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    ) {
                        return Err(format!(
                            "unsupported Alpha CoreResidentProject access {access:?} for {:?}",
                            result.structural_type
                        ));
                    }
                    let byte_size = usize::try_from(
                        resolver
                            .shape(result.structural_type)
                            .map_err(|error| {
                                format!("invalid Alpha CoreResidentProject shape: {error:?}")
                            })?
                            .byte_size,
                    )
                    .map_err(|_| "Alpha CoreResidentProject reference exceeds frame geometry")?;
                    let meta = reserve_place(
                        &mut places,
                        &mut next_local_word,
                        result.place,
                        result.structural_type,
                        byte_size,
                    )?;
                    if is_scalar_reference_type(result.structural_type) {
                        meta.scalar_ref_descriptor = true;
                    }
                    if access == StructuralAccess::SharedBorrow {
                        meta.readonly_param = true;
                    }
                }
            }
            Operation::EstablishActivationClaim {
                result,
                bound,
                layout,
                ..
            } => {
                let bound_bytes = u32::try_from(*bound)
                    .map_err(|_| "Alpha activation claim bound exceeds frame geometry")?;
                let backing_offset = layout
                    .shape
                    .byte_size
                    .checked_add(7)
                    .map(|size| size & !7)
                    .ok_or("Alpha activation claim backing offset overflow")?;
                let total = backing_offset
                    .checked_add(8)
                    .and_then(|offset| offset.checked_add(bound_bytes))
                    .ok_or("Alpha activation claim total size overflow")?;
                let byte_size = usize::try_from(total)
                    .map_err(|_| "Alpha activation claim exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                register_local_structural_metadata(
                    meta,
                    None,
                    structural_geometry.as_ref(),
                    &mut record_fields,
                    &mut sum_cases,
                )?;
            }
            Operation::SplitActivationClaim { result, layout, .. }
            | Operation::MergeActivationClaim { result, layout, .. }
            | Operation::IeeeFloatClassify { result, layout, .. } => {
                let byte_size = usize::try_from(layout.shape.byte_size)
                    .map_err(|_| "Alpha structural sum exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                register_local_structural_metadata(
                    meta,
                    None,
                    structural_geometry.as_ref(),
                    &mut record_fields,
                    &mut sum_cases,
                )?;
            }
            Operation::Call(call) => {
                if let Some(result) = &call.structural_result {
                    let (resolver, _) = structural_geometry
                        .as_ref()
                        .ok_or("missing structural contract for Alpha structural call result")?;
                    let shape = resolver.shape(result.structural_type).map_err(|error| {
                        format!("invalid Alpha structural call result shape: {error:?}")
                    })?;
                    let byte_size = usize::try_from(shape.byte_size)
                        .map_err(|_| "Alpha structural call result exceeds frame geometry")?;
                    let meta = reserve_place(
                        &mut places,
                        &mut next_local_word,
                        result.place,
                        result.structural_type,
                        byte_size,
                    )?;
                    if is_scalar_reference_type(result.structural_type) {
                        meta.scalar_ref_descriptor = true;
                    }
                    register_local_structural_metadata(
                        meta,
                        None,
                        structural_geometry.as_ref(),
                        &mut record_fields,
                        &mut sum_cases,
                    )?;
                }
                max_call_descriptors = max_call_descriptors.max(count_call_descriptors(call));
                max_call_copy_words = max_call_copy_words.max(count_call_copy_words(call)?);
            }
            Operation::AccessorScalarAccess {
                transfer:
                    target_vocabulary::storage::AccessorTransfer::Structural {
                        displaced: Some(result),
                        shape,
                        ..
                    },
                ..
            } => {
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha accessor displaced value exceeds frame geometry")?;
                let meta = reserve_place(
                    &mut places,
                    &mut next_local_word,
                    result.place,
                    result.structural_type,
                    byte_size,
                )?;
                register_local_structural_metadata(
                    meta,
                    None,
                    structural_geometry.as_ref(),
                    &mut record_fields,
                    &mut sum_cases,
                )?;
            }
            Operation::EstablishTrivialAffineLocal {
                place,
                structural_type,
            } => {
                reserve_place(
                    &mut places,
                    &mut next_local_word,
                    place.id,
                    structural_type.id,
                    0,
                )?;
            }
            Operation::InstallStaticInterrupt { .. }
            | Operation::StaticInterrupt { .. }
            | Operation::AccessLifecycle { .. }
            | Operation::ReleaseActivationClaim { .. }
            | Operation::EstablishNativeCodeLayout { .. }
            | Operation::ProgramImageAddress { .. }
            | Operation::MachineAddress { .. }
            | Operation::ObserveStorageLocation { .. }
            | Operation::ActivateTaskRegister { .. }
            | Operation::ReloadSegmentDescriptors { .. }
            | Operation::ReadSegmentSelector { .. }
            | Operation::ReadTaskRegister { .. }
            | Operation::GlobalDescriptorTable { .. }
            | Operation::FxState { .. }
            | Operation::RegisterAccess { .. }
            | Operation::PortWrite { .. }
            | Operation::AccessorScalarAccess { .. }
            | Operation::AtomicFence { .. }
            | Operation::SelectMachine { .. }
            | Operation::FloatResultPolicy { .. }
            | Operation::AtomicAccess { .. }
            | Operation::IeeeFloatCompare { .. }
            | Operation::NearestIeeeFloatArithmetic { .. }
            | Operation::ReleaseReference { .. }
            | Operation::PrimitiveLocalStore { .. }
            | Operation::PrimitiveScalarRead { .. }
            | Operation::StructuralScalarFieldRead { .. }
            | Operation::StructuralByteSequenceFieldRead { .. }
            | Operation::StructuralByteSequenceFieldLength { .. }
            | Operation::ByteSequenceStore { .. }
            | Operation::StructuralByteSequenceFieldStore { .. }
            | Operation::StructuralByteViewFieldStore { .. }
            | Operation::StructuralByteSequenceFieldByteStore { .. }
            | Operation::StructuralCaseMembership { .. }
            | Operation::StoreStructuralField { .. }
            | Operation::DecomposeStructuralValue { .. }
            | Operation::WriteOnlyPrimitiveStore { .. }
            | Operation::HostedWriteByteI32 { .. }
            | Operation::AlphaConsoleReadByte { .. }
            | Operation::AlphaConsoleWriteByte { .. }
            | Operation::StructuralScalarFieldStore { .. }
            | Operation::ByteSequenceWrite { .. }
            | Operation::ByteSequenceRead { .. }
            | Operation::ByteSequenceLength { .. }
            | Operation::ByteSequencePredicate { .. }
            | Operation::ByteSequenceEqual { .. }
            | Operation::ElementViewWrite { .. }
            | Operation::ElementViewRead { .. }
            | Operation::ElementViewLength { .. }
            | Operation::Constant(_)
            | Operation::BooleanNot { .. }
            | Operation::IntegerWiden { .. }
            | Operation::ScalarRepresentationView { .. }
            | Operation::IntegerExactCast { .. }
            | Operation::BoundarySettlement(_)
            | Operation::NormalizedForeignCall(_)
            | Operation::SaturatingBinary { .. }
            | Operation::TrappingBinary { .. }
            | Operation::TrappingConvert { .. }
            | Operation::WrappingRemainder { .. }
            | Operation::WrappingDivide { .. }
            | Operation::WrappingAdd { .. }
            | Operation::WrappingSubtract { .. }
            | Operation::WrappingMultiply { .. }
            | Operation::WrappingShiftLeft { .. }
            | Operation::WrappingShiftRight { .. }
            | Operation::ExactShiftLeft { .. }
            | Operation::ExactShiftRight { .. }
            | Operation::ExactBinary { .. }
            | Operation::BitwiseAnd { .. }
            | Operation::BitwiseOr { .. }
            | Operation::BitwiseXor { .. }
            | Operation::BitwiseNot { .. }
            | Operation::BitOp { .. }
            | Operation::Compare { .. } => {}
        }
    }
    sort_by_key_if_needed(&mut places, |entry| entry.place);
    if places.windows(2).any(|pair| pair[0].place == pair[1].place) {
        return Err("duplicate Alpha local place establishment".into());
    }
    let mut max_owned_binding_scratch_words = 0usize;
    let mut record_edge_bindings = |bindings: &[LegalizedStructuralBinding]| -> Result<(), String> {
        let mut owned_count = 0usize;
        let mut owned_words = 0usize;
        for binding in bindings {
            if let Ok(position) =
                places.binary_search_by_key(&binding.semantic.parameter, |entry| entry.place)
                && let Some(BlockParamKind::Owned { byte_size }) = places[position].block_param
            {
                owned_count += 1;
                let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
                owned_words = owned_words
                    .checked_add(words)
                    .ok_or("Alpha owned structural binding scratch overflow")?;
            }
        }
        if owned_count >= 2 {
            max_owned_binding_scratch_words = max_owned_binding_scratch_words.max(owned_words);
        }
        Ok(())
    };
    for block in &function.blocks {
        match &block.terminator {
            Terminator::Jump { successor, .. } => {
                for (_, cleanup) in successor.cleanup_calls.iter() {
                    max_call_descriptors =
                        max_call_descriptors.max(count_call_descriptors(cleanup));
                    max_call_copy_words = max_call_copy_words.max(count_call_copy_words(cleanup)?);
                }
                record_edge_bindings(&successor.structural_bindings)?;
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for successor in [when_true, when_false] {
                    for (_, cleanup) in successor.cleanup_calls.iter() {
                        max_call_descriptors =
                            max_call_descriptors.max(count_call_descriptors(cleanup));
                        max_call_copy_words =
                            max_call_copy_words.max(count_call_copy_words(cleanup)?);
                    }
                    record_edge_bindings(&successor.structural_bindings)?;
                }
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases.iter() {
                    for (_, cleanup) in case.cleanup_calls.iter() {
                        max_call_descriptors =
                            max_call_descriptors.max(count_call_descriptors(cleanup));
                        max_call_copy_words =
                            max_call_copy_words.max(count_call_copy_words(cleanup)?);
                    }
                    record_edge_bindings(&case.structural_bindings)?;
                }
            }
            Terminator::ReturnCleanup { calls, .. } => {
                for (_, cleanup) in calls.iter() {
                    max_call_descriptors =
                        max_call_descriptors.max(count_call_descriptors(cleanup));
                    max_call_copy_words = max_call_copy_words.max(count_call_copy_words(cleanup)?);
                }
            }
            Terminator::InvokeNoNormal { call, .. } => {
                max_call_descriptors = max_call_descriptors.max(count_call_descriptors(call));
                max_call_copy_words = max_call_copy_words.max(count_call_copy_words(call)?);
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::Return(_) => {}
        }
    }
    let call_descriptor_base = next_local_word;
    let descriptor_words = max_call_descriptors
        .checked_mul(2)
        .ok_or("Alpha call descriptor slot count overflow")?;
    next_local_word = next_local_word
        .checked_add(descriptor_words)
        .ok_or("Alpha local frame slot count overflow")?;
    let owned_binding_scratch_base = next_local_word;
    next_local_word = next_local_word
        .checked_add(max_owned_binding_scratch_words)
        .ok_or("Alpha local frame slot count overflow")?;
    let call_copy_base = next_local_word;
    next_local_word = next_local_word
        .checked_add(max_call_copy_words)
        .ok_or("Alpha local frame slot count overflow")?;
    let sret_slot = match result_passing {
        AlphaResultPassing::IndirectSret { .. } => {
            let slot = next_local_word;
            next_local_word = next_local_word
                .checked_add(1)
                .ok_or("Alpha local frame slot count overflow")?;
            Some(slot)
        }
        AlphaResultPassing::NoneOrZeroSized | AlphaResultPassing::DirectWord { .. } => None,
    };
    sort_by_key_if_needed(&mut record_fields, |&(key, _)| key);
    sort_by_key_if_needed(&mut sum_cases, |&(key, _)| key);
    for entry in &mut values {
        if entry.scalar_type.is_some_and(integer::is_wide_integer) {
            let slot = next_local_word;
            next_local_word = next_local_word
                .checked_add(2)
                .ok_or("Alpha 128-bit value frame slot overflow")?;
            entry.wide_slot = Some(slot);
        }
    }
    let mut selector = Selector {
        machine: function.machine,
        descriptors,
        known_constants: &known_constants,
        resolver: structural_geometry.map(|(resolver, _)| resolver),
        native_geometry,
        result_passing,
        sret_slot,
        places,
        call_descriptor_base,
        call_descriptor_count: max_call_descriptors,
        call_copy_base,
        call_copy_words: max_call_copy_words,
        owned_binding_scratch_base,
        owned_binding_scratch_words: max_owned_binding_scratch_words,
        record_fields,
        sum_cases,
        values,
        indirect_targets: Vec::new(),
        uses_indirect_dispatch: false,
        code: vec![
            Instruction::Label(Label::Function(function.machine)),
            Instruction::EnterFrame,
        ],
        next_label: 0,
    };
    if let Some(slot) = sret_slot {
        selector.code.extend([
            Instruction::LocalAddress(slot),
            Instruction::Store(SCRATCH, RESULT),
        ]);
    }
    for (place, home) in structural_param_moves {
        match home {
            ArgHome::Register(reg) => {
                selector.raw_local_slot_address(place)?;
                selector.code.push(Instruction::Store(SCRATCH, reg));
            }
            ArgHome::Stack(offset) => {
                selector.code.extend([
                    Instruction::IncomingStackAddress(u64::from(offset)),
                    Instruction::Load(TEMP1, SCRATCH),
                ]);
                selector.raw_local_slot_address(place)?;
                selector.code.push(Instruction::Store(SCRATCH, TEMP1));
            }
        }
    }
    let mut reg_param_copies = Vec::new();
    let mut stack_param_loads = Vec::new();
    for parameter in &function.parameters {
        if selector.is_wide_value(parameter.value) {
            let OwnedArgPassing::IndirectCopy {
                home,
                byte_size: 16,
            } = owned_argument(&parameter.placement)?
            else {
                return Err("Alpha 128-bit parameter requires 16-byte indirect passing".into());
            };
            match home {
                ArgHome::Register(reg) => {
                    selector.code.push(Instruction::Mov(SCRATCH, reg));
                }
                ArgHome::Stack(offset) => {
                    selector.code.extend([
                        Instruction::IncomingStackAddress(u64::from(offset)),
                        Instruction::Load(SCRATCH, SCRATCH),
                    ]);
                }
            }
            selector.load_wide_from_scratch(parameter.value)?;
        } else {
            match argument(&parameter.placement)? {
                ArgHome::Register(reg) => reg_param_copies.push((Value(parameter.value), reg)),
                ArgHome::Stack(offset) => stack_param_loads.push((parameter.value, offset)),
            }
        }
    }
    selector.parallel_copy(reg_param_copies.into_iter().map(Ok))?;
    for (value, offset) in stack_param_loads {
        selector.code.extend([
            Instruction::IncomingStackAddress(u64::from(offset)),
            Instruction::Load(Value(value), SCRATCH),
        ]);
    }
    if function
        .blocks
        .first()
        .is_none_or(|block| block.id != function.entry_block)
    {
        selector.code.push(Instruction::Jump(Label::Block(
            function.machine,
            function.entry_block,
        )));
    }
    let prologue = std::mem::take(&mut selector.code);
    let mut blocks = Vec::with_capacity(function.blocks.len());
    for block in &function.blocks {
        let mut parameters = Vec::new();
        let mut has_wide_parameters = false;
        if block.id == function.entry_block {
            for parameter in &function.parameters {
                if selector.is_wide_value(parameter.value) {
                    has_wide_parameters = true;
                } else {
                    parameters.push(parameter.value);
                }
            }
        }
        for parameter in &block.parameters {
            if selector.is_wide_value(parameter.value) {
                has_wide_parameters = true;
            } else {
                parameters.push(parameter.value);
            }
        }
        selector
            .code
            .push(Instruction::Label(Label::Block(function.machine, block.id)));
        for (index, instruction) in block.instructions.iter().enumerate() {
            let next = (index + 1 == block.instructions.len()).then_some(&block.terminator);
            selector.operation(instruction, next)?;
        }
        if !matches!(
            selector.code.last(),
            Some(Instruction::Jump(Label::Function(_)))
        ) {
            selector.terminator(&block.terminator)?;
        }
        blocks.push(Block {
            id: block.id,
            parameters,
            has_structural_parameters: !block.structural_parameters.is_empty()
                || has_wide_parameters,
            code: std::mem::take(&mut selector.code),
        });
    }
    Ok(SelectedFunction {
        machine: function.machine,
        locals: next_local_word,
        indirect_targets: selector.indirect_targets,
        uses_indirect_dispatch: selector.uses_indirect_dispatch,
        entry: function.entry_block,
        prologue,
        blocks,
    })
}

impl<'a> Selector<'a> {
    fn label(&mut self) -> Label {
        let label = Label::Local(self.machine, self.next_label);
        self.next_label += 1;
        label
    }

    pub(super) fn call_helper(&mut self, helper: AlphaRuntimeHelper) {
        self.code
            .push(Instruction::Call(Label::RuntimeHelper(helper)));
    }

    pub(super) fn place_meta(&self, place: PlaceId) -> Option<&PlaceMeta> {
        self.places
            .binary_search_by_key(&place, |entry| entry.place)
            .ok()
            .map(|position| &self.places[position])
    }

    pub(super) fn is_param_pointer(&self, place: PlaceId) -> bool {
        self.place_meta(place)
            .is_some_and(|meta| meta.param_pointer)
    }

    pub(super) fn is_readonly_param(&self, place: PlaceId) -> bool {
        self.place_meta(place)
            .is_some_and(|meta| meta.readonly_param)
    }

    pub(super) fn value_meta(&self, value: ValueId) -> Option<&ValueMeta> {
        self.values
            .binary_search_by_key(&value, |entry| entry.id)
            .ok()
            .map(|position| &self.values[position])
    }

    pub(super) fn value_type(&self, value: ValueId) -> Option<ClosedScalarType> {
        self.value_meta(value).and_then(|meta| meta.scalar_type)
    }
}

fn reserve_place<'p>(
    places: &'p mut Vec<PlaceMeta>,
    next_local_word: &mut usize,
    place: PlaceId,
    structural_type: StructuralTypeId,
    byte_size: usize,
) -> Result<&'p mut PlaceMeta, String> {
    let words = byte_size.div_ceil(WORD_BYTES as usize).max(1);
    let slot = *next_local_word;
    *next_local_word = next_local_word
        .checked_add(words)
        .ok_or("Alpha local frame slot count overflow")?;
    places.push(PlaceMeta {
        place,
        slot: Some(slot),
        structural_type: Some(structural_type),
        param_pointer: false,
        readonly_param: false,
        scalar_ref_descriptor: false,
        primitive_scalar: None,
        block_param: None,
        array_local: None,
        structural_array: None,
        element_view: None,
        byte_local: None,
    });
    Ok(places.last_mut().expect("just pushed PlaceMeta"))
}

fn sort_by_key_if_needed<T, K: Ord>(items: &mut [T], mut key_of: impl FnMut(&T) -> K) {
    if items.len() > 1 && !items.is_sorted_by_key(&mut key_of) {
        items.sort_unstable_by_key(key_of);
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
