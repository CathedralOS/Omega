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

struct Selector<'a> {
    machine: MachineId,
    descriptors: &'a [(MachineDescriptorId, MachineId)],
    known_constants: &'a [(ValueId, u64)],
    resolver: Option<StructuralLayoutResolver<'a>>,
    native_geometry: Option<NativeGeometry<'a>>,
    result_passing: AlphaResultPassing,
    sret_slot: Option<usize>,
    locals: Vec<(PlaceId, usize)>,
    param_pointers: Vec<PlaceId>,
    readonly_param_places: Vec<PlaceId>,
    scalar_ref_descriptors: Vec<PlaceId>,
    primitive_locals: Vec<(PlaceId, ClosedScalarType)>,
    block_structural_params: Vec<(PlaceId, BlockParamKind)>,
    call_descriptor_base: usize,
    call_descriptor_count: usize,
    call_copy_base: usize,
    call_copy_words: usize,
    owned_binding_scratch_base: usize,
    owned_binding_scratch_words: usize,
    place_types: Vec<(PlaceId, StructuralTypeId)>,
    array_locals: Vec<(PlaceId, ScalarArrayStorage)>,
    structural_arrays: Vec<(PlaceId, StructuralArrayLayout)>,
    element_views: Vec<(PlaceId, LocalElementView)>,
    record_fields: Vec<(FieldKey, FieldLayout)>,
    sum_cases: Vec<((PlaceId, StructuralCaseId), usize)>,
    byte_locals: Vec<(PlaceId, LocalByteSequence)>,
    value_types: Vec<(ValueId, ClosedScalarType)>,
    wide_values: Vec<(ValueId, usize)>,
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
    let mut value_types = Vec::new();
    let mut known_constants: Vec<(ValueId, u64)> = Vec::new();
    for parameter in &function.parameters {
        value_types.push((parameter.value, parameter.scalar_type));
    }
    for block in &function.blocks {
        for parameter in &block.parameters {
            value_types.push((parameter.value, parameter.scalar_type));
        }
        for instruction in &block.instructions {
            if let Some(result) = &instruction.result {
                value_types.push((result.value, result.scalar_type));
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
    sort_by_key_if_needed(&mut value_types, |&(id, _)| id);
    value_types.dedup_by_key(|(id, _)| *id);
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

    let mut locals: Vec<(PlaceId, usize)> = Vec::new();
    let mut param_pointers: Vec<PlaceId> = Vec::new();
    let mut readonly_param_places: Vec<PlaceId> = Vec::new();
    let mut scalar_ref_descriptors: Vec<PlaceId> = Vec::new();
    let mut primitive_locals: Vec<(PlaceId, ClosedScalarType)> = Vec::new();
    let mut block_structural_params: Vec<(PlaceId, BlockParamKind)> = Vec::new();
    let mut structural_param_moves: Vec<(PlaceId, ArgHome)> = Vec::new();
    let mut place_types: Vec<(PlaceId, StructuralTypeId)> = Vec::new();
    let mut array_locals: Vec<(PlaceId, ScalarArrayStorage)> = Vec::new();
    let mut structural_arrays: Vec<(PlaceId, StructuralArrayLayout)> = Vec::new();
    let mut element_views: Vec<(PlaceId, LocalElementView)> = Vec::new();
    let mut record_fields: Vec<(FieldKey, FieldLayout)> = Vec::new();
    let mut sum_cases: Vec<((PlaceId, StructuralCaseId), usize)> = Vec::new();
    let mut byte_locals: Vec<(PlaceId, LocalByteSequence)> = Vec::new();
    let mut next_local_word = 0usize;
    let mut reserve_words = |place: PlaceId, byte_size: usize| -> Result<(), String> {
        let words = byte_size.div_ceil(WORD_BYTES as usize).max(1);
        locals.push((place, next_local_word));
        next_local_word = next_local_word
            .checked_add(words)
            .ok_or("Alpha local frame slot count overflow")?;
        Ok(())
    };
    if let Some(contract) = &function.structural {
        for parameter in &contract.parameters {
            match parameter.target.access {
                StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
                    if matches!(
                        parameter.target.shape.class,
                        ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference
                    ) =>
                {
                    let home = borrowed_argument(&parameter.target.placement)?;
                    reserve_words(parameter.target.place, WORD_BYTES as usize)?;
                    param_pointers.push(parameter.target.place);
                    if parameter.target.shape.class == ValueClass::BorrowedScalarReference {
                        scalar_ref_descriptors.push(parameter.target.place);
                    }
                    if parameter.target.access == StructuralAccess::SharedBorrow {
                        readonly_param_places.push(parameter.target.place);
                    }
                    structural_param_moves.push((parameter.target.place, home));
                }
                StructuralAccess::Owned if parameter.target.shape.class == ValueClass::Integer => {
                    match owned_argument(&parameter.target.placement)? {
                        OwnedArgPassing::ZeroSized => {
                            reserve_words(parameter.target.place, 0)?;
                        }
                        OwnedArgPassing::DirectWord { home, .. } => {
                            reserve_words(parameter.target.place, WORD_BYTES as usize)?;
                            structural_param_moves.push((parameter.target.place, home));
                        }
                        OwnedArgPassing::IndirectCopy { home, .. } => {
                            reserve_words(parameter.target.place, WORD_BYTES as usize)?;
                            param_pointers.push(parameter.target.place);
                            structural_param_moves.push((parameter.target.place, home));
                        }
                    }
                    if is_scalar_reference_type(parameter.target.structural_type) {
                        scalar_ref_descriptors.push(parameter.target.place);
                    }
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
            }
            place_types.push((parameter.target.place, parameter.target.structural_type));
            register_local_structural_metadata(
                parameter.target.place,
                parameter.target.structural_type,
                Some(parameter.target.access),
                structural_geometry.as_ref(),
                &mut array_locals,
                &mut structural_arrays,
                &mut element_views,
                &mut record_fields,
                &mut sum_cases,
                &mut byte_locals,
            )?;
        }
    }
    for param in function.block_structural_parameters() {
        match param.access {
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
                if is_primitive_scalar_type(param.structural_type) =>
            {
                // Store borrowed scalar block descriptors inline as 2 words `{ address, codec }`
                // so edge bindings and swaps never alias across iterations.
                reserve_words(param.place, (WORD_BYTES as usize) * 2)?;
                scalar_ref_descriptors.push(param.place);
                if param.access == StructuralAccess::SharedBorrow {
                    readonly_param_places.push(param.place);
                }
                block_structural_params.push((
                    param.place,
                    BlockParamKind::BorrowedScalar {
                        access: param.access,
                    },
                ));
            }
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow => {
                reserve_words(param.place, WORD_BYTES as usize)?;
                param_pointers.push(param.place);
                if param.access == StructuralAccess::SharedBorrow {
                    readonly_param_places.push(param.place);
                }
                block_structural_params.push((
                    param.place,
                    BlockParamKind::Borrowed {
                        access: param.access,
                        structural_type: param.structural_type,
                    },
                ));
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
                reserve_words(param.place, byte_size)?;
                if is_scalar_reference_type(param.structural_type) {
                    scalar_ref_descriptors.push(param.place);
                }
                block_structural_params.push((
                    param.place,
                    BlockParamKind::Owned {
                        byte_size: shape.byte_size,
                    },
                ));
            }
        }
        place_types.push((param.place, param.structural_type));
        register_local_structural_metadata(
            param.place,
            param.structural_type,
            Some(param.access),
            structural_geometry.as_ref(),
            &mut array_locals,
            &mut structural_arrays,
            &mut element_views,
            &mut record_fields,
            &mut sum_cases,
            &mut byte_locals,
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
        for arg in &call.arguments {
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
                reserve_words(result.place, bytes)?;
                place_types.push((result.place, result.structural_type));
                primitive_locals.push((result.place, closed));
            }
            Operation::PackedIntegerUnary { result, .. }
            | Operation::PackedIntegerBinary { result, .. } => {
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha packed integer operation")?;
                let shape = resolver.shape(result.structural_type).map_err(|error| {
                    format!("invalid Alpha packed integer result shape: {error:?}")
                })?;
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha packed integer result exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                register_local_structural_metadata(
                    result.place,
                    result.structural_type,
                    None,
                    structural_geometry.as_ref(),
                    &mut array_locals,
                    &mut structural_arrays,
                    &mut element_views,
                    &mut record_fields,
                    &mut sum_cases,
                    &mut byte_locals,
                )?;
            }
            Operation::EstablishScalarArray {
                result, storage, ..
            } => {
                let byte_size = usize::try_from(storage.shape().byte_size)
                    .map_err(|_| "Alpha local array exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                array_locals.push((result.place, *storage));
            }
            Operation::EstablishStructuralArray { result, shape, .. } => {
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha local structural array exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha structural array")?;
                let layout = resolve_structural_array_layout(resolver, result.structural_type)?;
                structural_arrays.push((result.place, layout));
            }
            Operation::EstablishRecord { result, shape, .. } => {
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha local record exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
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
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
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
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                register_local_structural_metadata(
                    result.place,
                    result.structural_type,
                    None,
                    structural_geometry.as_ref(),
                    &mut array_locals,
                    &mut structural_arrays,
                    &mut element_views,
                    &mut record_fields,
                    &mut sum_cases,
                    &mut byte_locals,
                )?;
            }
            Operation::EstablishByteSequenceLiteral {
                destination,
                structural_type,
                ..
            } => {
                reserve_words(destination.id, 16)?;
                place_types.push((destination.id, structural_type.id));
                byte_locals.push((
                    destination.id,
                    LocalByteSequence::ViewSlot { writable: false },
                ));
            }
            Operation::ByteSequenceSubslice { result, .. } => {
                reserve_words(result.place, 16)?;
                place_types.push((result.place, result.structural_type));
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
                byte_locals.push((result.place, LocalByteSequence::ViewSlot { writable }));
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
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                register_local_structural_metadata(
                    result.place,
                    result.structural_type,
                    None,
                    structural_geometry.as_ref(),
                    &mut array_locals,
                    &mut structural_arrays,
                    &mut element_views,
                    &mut record_fields,
                    &mut sum_cases,
                    &mut byte_locals,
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
                    reserve_words(result.place, WORD_BYTES as usize)?;
                    place_types.push((result.place, result.structural_type));
                    if access == StructuralAccess::SharedBorrow {
                        readonly_param_places.push(result.place);
                    }
                } else {
                    reserve_words(result.place, 16)?;
                    place_types.push((result.place, result.structural_type));
                    let view = resolve_local_element_view_with_access(
                        resolver,
                        result.structural_type,
                        Some(source.access),
                    )?;
                    if matches!(
                        decl.shape,
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                    ) {
                        byte_locals.push((
                            result.place,
                            LocalByteSequence::ViewSlot {
                                writable: view.writable,
                            },
                        ));
                    }
                    element_views.push((result.place, view));
                }
            }
            Operation::EstablishElementView { result, source, .. } => {
                reserve_words(result.place, 16)?;
                place_types.push((result.place, result.structural_type));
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
                        element_views.push((result.place, view));
                    }
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        access,
                    }) => {
                        byte_locals.push((
                            result.place,
                            LocalByteSequence::ViewSlot {
                                writable: access == Some(StructuralAccess::MutableBorrow),
                            },
                        ));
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
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                if is_scalar_reference_type(result.structural_type) {
                    scalar_ref_descriptors.push(result.place);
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
                        reserve_words(result.place, 16)?;
                        place_types.push((result.place, result.structural_type));
                        let view = resolve_local_element_view_with_access(
                            resolver,
                            result.structural_type,
                            Some(StructuralAccess::MutableBorrow),
                        )?;
                        element_views.push((result.place, view));
                    }
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        ..
                    }) => {
                        reserve_words(result.place, 16)?;
                        place_types.push((result.place, result.structural_type));
                        byte_locals
                            .push((result.place, LocalByteSequence::ViewSlot { writable: true }));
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
                        reserve_words(result.place, byte_size)?;
                        place_types.push((result.place, result.structural_type));
                        if is_scalar_reference_type(result.structural_type) {
                            scalar_ref_descriptors.push(result.place);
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
                    reserve_words(result.place, 16)?;
                    place_types.push((result.place, result.structural_type));
                    match decl.shape {
                        StructuralTypeShape::ElementView { .. } => {
                            let view = resolve_local_element_view_with_access(
                                resolver,
                                result.structural_type,
                                Some(StructuralAccess::SharedBorrow),
                            )?;
                            element_views.push((result.place, view));
                        }
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            access,
                        }) => {
                            byte_locals.push((
                                result.place,
                                LocalByteSequence::ViewSlot {
                                    writable: access == Some(StructuralAccess::MutableBorrow),
                                },
                            ));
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
                    reserve_words(result.place, byte_size)?;
                    place_types.push((result.place, result.structural_type));
                    if is_scalar_reference_type(result.structural_type) {
                        scalar_ref_descriptors.push(result.place);
                    }
                    if access == StructuralAccess::SharedBorrow {
                        readonly_param_places.push(result.place);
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
                let byte_size = usize::try_from((*result_byte_size).max(1))
                    .map_err(|_| "Alpha CoreResident result exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                register_local_structural_metadata(
                    result.place,
                    result.structural_type,
                    None,
                    structural_geometry.as_ref(),
                    &mut array_locals,
                    &mut structural_arrays,
                    &mut element_views,
                    &mut record_fields,
                    &mut sum_cases,
                    &mut byte_locals,
                )?;
                if is_scalar_reference_type(result.structural_type) {
                    scalar_ref_descriptors.push(result.place);
                }
                if let Some((resolver, _)) = structural_geometry.as_ref()
                    && let Ok(decl) = resolver.declaration(result.structural_type)
                    && let StructuralTypeShape::PrimitiveScalar(scalar) = decl.shape
                    && let Ok(closed) = ClosedScalarType::try_from(scalar)
                {
                    primitive_locals.push((result.place, closed));
                }
            }
            Operation::CoreResidentProject {
                result,
                address_source,
                scalar_codec,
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
                    if scalar_codec.is_some() {
                        return Err(
                            "Alpha CoreResidentProject slice cannot also carry a scalar codec"
                                .into(),
                        );
                    }
                    reserve_words(result.place, 16)?;
                    place_types.push((result.place, result.structural_type));
                    match decl.shape {
                        StructuralTypeShape::ElementView { .. } => {
                            let view = resolve_local_element_view_with_access(
                                resolver,
                                result.structural_type,
                                Some(StructuralAccess::SharedBorrow),
                            )?;
                            element_views.push((result.place, view));
                        }
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            access,
                        }) => {
                            byte_locals.push((
                                result.place,
                                LocalByteSequence::ViewSlot {
                                    writable: access == Some(StructuralAccess::MutableBorrow),
                                },
                            ));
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
                    let byte_size = usize::try_from(
                        resolver
                            .shape(result.structural_type)
                            .map_err(|error| {
                                format!("invalid Alpha CoreResidentProject shape: {error:?}")
                            })?
                            .byte_size,
                    )
                    .map_err(|_| "Alpha CoreResidentProject result exceeds frame geometry")?;
                    let min_bytes = if scalar_codec.is_some() { 16 } else { 8 };
                    if byte_size < min_bytes {
                        return Err(format!(
                            "Alpha CoreResidentProject result {:?} byte size {byte_size} is smaller than descriptor width {min_bytes}",
                            result.structural_type
                        ));
                    }
                    reserve_words(result.place, byte_size)?;
                    place_types.push((result.place, result.structural_type));
                    register_local_structural_metadata(
                        result.place,
                        result.structural_type,
                        None,
                        structural_geometry.as_ref(),
                        &mut array_locals,
                        &mut structural_arrays,
                        &mut element_views,
                        &mut record_fields,
                        &mut sum_cases,
                        &mut byte_locals,
                    )?;
                    if scalar_codec.is_some() || is_scalar_reference_type(result.structural_type) {
                        scalar_ref_descriptors.push(result.place);
                    }
                    if matches!(
                        decl.shape,
                        StructuralTypeShape::Reference {
                            access: StructuralAccess::SharedBorrow,
                            ..
                        }
                    ) {
                        readonly_param_places.push(result.place);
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
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                register_local_structural_metadata(
                    result.place,
                    result.structural_type,
                    None,
                    structural_geometry.as_ref(),
                    &mut array_locals,
                    &mut structural_arrays,
                    &mut element_views,
                    &mut record_fields,
                    &mut sum_cases,
                    &mut byte_locals,
                )?;
            }
            Operation::SplitActivationClaim { result, layout, .. }
            | Operation::MergeActivationClaim { result, layout, .. }
            | Operation::IeeeFloatClassify { result, layout, .. } => {
                let byte_size = usize::try_from(layout.shape.byte_size)
                    .map_err(|_| "Alpha structural sum exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                register_local_structural_metadata(
                    result.place,
                    result.structural_type,
                    None,
                    structural_geometry.as_ref(),
                    &mut array_locals,
                    &mut structural_arrays,
                    &mut element_views,
                    &mut record_fields,
                    &mut sum_cases,
                    &mut byte_locals,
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
                    reserve_words(result.place, byte_size)?;
                    place_types.push((result.place, result.structural_type));
                    if is_scalar_reference_type(result.structural_type) {
                        scalar_ref_descriptors.push(result.place);
                    }
                    register_local_structural_metadata(
                        result.place,
                        result.structural_type,
                        None,
                        structural_geometry.as_ref(),
                        &mut array_locals,
                        &mut structural_arrays,
                        &mut element_views,
                        &mut record_fields,
                        &mut sum_cases,
                        &mut byte_locals,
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
                reserve_words(result.place, byte_size)?;
                place_types.push((result.place, result.structural_type));
                register_local_structural_metadata(
                    result.place,
                    result.structural_type,
                    None,
                    structural_geometry.as_ref(),
                    &mut array_locals,
                    &mut structural_arrays,
                    &mut element_views,
                    &mut record_fields,
                    &mut sum_cases,
                    &mut byte_locals,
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
            | Operation::PackedFloatUnary { .. }
            | Operation::PackedFloatBinary { .. }
            | Operation::PackedIntegerTernary { .. }
            | Operation::PackedFloatTernary { .. }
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
            | Operation::EstablishTrivialAffineLocal { .. }
            | Operation::WriteOnlyPrimitiveStore { .. }
            | Operation::HostedWriteByteI32 { .. }
            | Operation::AlphaConsoleReadByte { .. }
            | Operation::AlphaConsoleWriteByte { .. }
            | Operation::AlphaHeapAllocate { .. }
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
    sort_by_key_if_needed(&mut block_structural_params, |&(place, _)| place);
    let mut max_owned_binding_scratch_words = 0usize;
    let mut record_edge_bindings = |bindings: &[LegalizedStructuralBinding]| -> Result<(), String> {
        let mut owned_count = 0usize;
        let mut owned_words = 0usize;
        for binding in bindings {
            if let Ok(position) = block_structural_params
                .binary_search_by_key(&binding.semantic.parameter, |&(place, _)| place)
                && let BlockParamKind::Owned { byte_size } = block_structural_params[position].1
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
                for (_, cleanup) in &successor.cleanup_calls {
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
                    for (_, cleanup) in &successor.cleanup_calls {
                        max_call_descriptors =
                            max_call_descriptors.max(count_call_descriptors(cleanup));
                        max_call_copy_words =
                            max_call_copy_words.max(count_call_copy_words(cleanup)?);
                    }
                    record_edge_bindings(&successor.structural_bindings)?;
                }
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    for (_, cleanup) in &case.cleanup_calls {
                        max_call_descriptors =
                            max_call_descriptors.max(count_call_descriptors(cleanup));
                        max_call_copy_words =
                            max_call_copy_words.max(count_call_copy_words(cleanup)?);
                    }
                    record_edge_bindings(&case.structural_bindings)?;
                }
            }
            Terminator::ReturnCleanup { calls, .. } => {
                for (_, cleanup) in calls {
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
    sort_by_key_if_needed(&mut locals, |&(place, _)| place);
    if locals.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("duplicate Alpha local place establishment".into());
    }
    sort_if_needed(&mut param_pointers);
    sort_if_needed(&mut readonly_param_places);
    sort_if_needed(&mut scalar_ref_descriptors);
    scalar_ref_descriptors.dedup();
    sort_by_key_if_needed(&mut primitive_locals, |&(place, _)| place);
    sort_by_key_if_needed(&mut place_types, |&(place, _)| place);
    sort_by_key_if_needed(&mut array_locals, |&(place, _)| place);
    sort_by_key_if_needed(&mut structural_arrays, |&(place, _)| place);
    sort_by_key_if_needed(&mut element_views, |&(place, _)| place);
    sort_by_key_if_needed(&mut record_fields, |&(key, _)| key);
    sort_by_key_if_needed(&mut sum_cases, |&(key, _)| key);
    sort_by_key_if_needed(&mut byte_locals, |&(place, _)| place);
    let mut wide_values: Vec<(ValueId, usize)> = Vec::new();
    for &(id, scalar_type) in &value_types {
        if integer::is_wide_integer(scalar_type) {
            let slot = next_local_word;
            next_local_word = next_local_word
                .checked_add(2)
                .ok_or("Alpha 128-bit value frame slot overflow")?;
            wide_values.push((id, slot));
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
        locals,
        param_pointers,
        readonly_param_places,
        scalar_ref_descriptors,
        primitive_locals,
        block_structural_params,
        call_descriptor_base,
        call_descriptor_count: max_call_descriptors,
        call_copy_base,
        call_copy_words: max_call_copy_words,
        owned_binding_scratch_base,
        owned_binding_scratch_words: max_owned_binding_scratch_words,
        place_types,
        array_locals,
        structural_arrays,
        element_views,
        record_fields,
        sum_cases,
        byte_locals,
        value_types,
        wide_values,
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
}

fn sort_if_needed<T: Ord>(items: &mut [T]) {
    if items.len() > 1 && !items.is_sorted() {
        items.sort_unstable();
    }
}

fn sort_by_key_if_needed<T, K: Ord>(items: &mut [T], mut key_of: impl FnMut(&T) -> K) {
    if items.len() > 1 && !items.is_sorted_by_key(&mut key_of) {
        items.sort_unstable_by_key(key_of);
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
