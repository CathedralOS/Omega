//! Select legalized scalar graphs into symbolic Alpha instructions. Values
//! remain sign- or zero-extended to 64 bits, including after narrow wrapping.

mod integer;
mod operands;

use abstract_operations::StructuralCopyPath;
use calling_conventions::{
    CallingPolicy, ConventionalSumLayout, IndirectPointerLocation, MachineRegister,
    SumDiscriminantEncoding, ValueClass, ValueLocation, ValuePlacement,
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
    StructuralAccess, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralRecordStorage, StructuralTypeShape, control_flow::ByteSequenceOperand,
};

use super::{
    ALPHA_ARGUMENT_REGISTERS, FIRST_STAGING, FRAME, Instruction, Label, MachineId, RESULT,
    Register, Register::Fixed, Register::Value, STRIDE, ValueId, WORD_BYTES,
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
    pub(crate) locals: usize,
    pub(crate) indirect_targets: Vec<MachineId>,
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
        jumps.sort_unstable_by_key(|&(id, _)| id);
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
                        |id| {
                            if visited.contains(&id) {
                                false
                            } else {
                                visited.push(id);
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

fn argument(placement: &ValuePlacement) -> Result<ArgHome, String> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Register {
                register: MachineRegister::Alpha(number),
                value_byte_offset: 0,
                ..
            },
        ] if ALPHA_ARGUMENT_REGISTERS.contains(number) => Ok(ArgHome::Register(Fixed(*number))),
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) => Ok(ArgHome::Stack(*stack_byte_offset)),
        _ => Err("Alpha argument outside the ABI register bank or stack area".into()),
    }
}

fn borrowed_argument(placement: &ValuePlacement) -> Result<ArgHome, String> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(number)),
                copy_stack_byte_offset: None,
                ..
            },
        ] if ALPHA_ARGUMENT_REGISTERS.contains(number) => Ok(ArgHome::Register(Fixed(*number))),
        [
            ValueLocation::Indirect {
                pointer:
                    IndirectPointerLocation::Stack {
                        stack_byte_offset, ..
                    },
                copy_stack_byte_offset: None,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) => Ok(ArgHome::Stack(*stack_byte_offset)),
        _ => Err("Alpha borrowed argument requires an ABI pointer register or stack slot".into()),
    }
}

fn owned_argument(placement: &ValuePlacement) -> Result<OwnedArgPassing, String> {
    match placement.locations.as_slice() {
        [] => Ok(OwnedArgPassing::ZeroSized),
        [
            ValueLocation::Register {
                register: MachineRegister::Alpha(number),
                value_byte_offset: 0,
                byte_size,
            },
        ] if ALPHA_ARGUMENT_REGISTERS.contains(number) && (1..=8).contains(byte_size) => {
            Ok(OwnedArgPassing::DirectWord {
                home: ArgHome::Register(Fixed(*number)),
                byte_size: *byte_size,
            })
        }
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) && (1..=8).contains(byte_size) => {
            Ok(OwnedArgPassing::DirectWord {
                home: ArgHome::Stack(*stack_byte_offset),
                byte_size: *byte_size,
            })
        }
        [
            ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(number)),
                copy_stack_byte_offset: Some(_),
                byte_size,
                ..
            },
        ] if ALPHA_ARGUMENT_REGISTERS.contains(number) => Ok(OwnedArgPassing::IndirectCopy {
            home: ArgHome::Register(Fixed(*number)),
            byte_size: *byte_size,
        }),
        [
            ValueLocation::Indirect {
                pointer:
                    IndirectPointerLocation::Stack {
                        stack_byte_offset, ..
                    },
                copy_stack_byte_offset: Some(_),
                byte_size,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) => Ok(OwnedArgPassing::IndirectCopy {
            home: ArgHome::Stack(*stack_byte_offset),
            byte_size: *byte_size,
        }),
        _ => Err(
            "Alpha owned structural argument requires an ABI register, stack slot, or indirect copy"
                .into(),
        ),
    }
}

fn alpha_result_passing(placement: Option<&ValuePlacement>) -> Result<AlphaResultPassing, String> {
    let Some(placement) = placement else {
        return Ok(AlphaResultPassing::NoneOrZeroSized);
    };
    match placement.locations.as_slice() {
        [] => Ok(AlphaResultPassing::NoneOrZeroSized),
        [
            ValueLocation::Register {
                register: MachineRegister::Alpha(0),
                value_byte_offset: 0,
                byte_size,
            },
        ] if (1..=8).contains(byte_size) => Ok(AlphaResultPassing::DirectWord {
            byte_size: *byte_size,
        }),
        [
            ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(0)),
                copy_stack_byte_offset: None,
                byte_size,
                ..
            },
        ] => Ok(AlphaResultPassing::IndirectSret {
            byte_size: *byte_size,
        }),
        _ => Err("invalid Alpha function calling convention".into()),
    }
}

fn plain_scalar_type(field: &StructuralFieldDeclaration) -> Option<ClosedScalarType> {
    let is_plain_scalar = matches!(
        field.field_type,
        StructuralFieldType::Scalar(_)
            | StructuralFieldType::BoundedInteger(_)
            | StructuralFieldType::RefinedScalar(_)
            | StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
    );
    if !is_plain_scalar {
        return None;
    }
    if field.storage.as_ref().is_some_and(|authored| {
        matches!(
            authored,
            semantic_vocabulary::AuthoredFieldStorage::Fragmented(_)
        ) || authored.stored_scalar().is_some()
    }) {
        return None;
    }
    let closed = ClosedScalarType::try_from(field.field_type.scalar_type()?).ok()?;
    let supported = match closed {
        ClosedScalarType::Boolean
        | ClosedScalarType::Callable(_)
        | ClosedScalarType::IeeeFloat(_) => true,
        ClosedScalarType::Integer(int) => integer::width(int.as_checking()).is_ok(),
    };
    supported.then_some(closed)
}

fn collect_record_fields(
    resolver: &StructuralLayoutResolver<'_>,
    place: PlaceId,
    record_type: StructuralTypeId,
    out: &mut Vec<(FieldKey, FieldLayout)>,
) -> Result<(), String> {
    let decl = resolver
        .declaration(record_type)
        .map_err(|err| format!("unknown Alpha local record type {record_type:?}: {err:?}"))?;
    let StructuralTypeShape::Record { fields, storage } = &decl.shape else {
        return Err(format!(
            "expected record shape for Alpha local {record_type:?}"
        ));
    };
    if !matches!(
        storage,
        StructuralRecordStorage::Packed | StructuralRecordStorage::Authored(_)
    ) {
        return Err(format!(
            "unsupported Alpha local record storage {storage:?}"
        ));
    }
    let mut conventional_offset = 0u32;
    for field in fields {
        if field.relevance.is_erased()
            || matches!(field.field_type, StructuralFieldType::Erased { .. })
        {
            continue;
        }
        let field_shape = resolver
            .field_shape(&field.field_type, record_type)
            .map_err(|err| format!("invalid Alpha record field shape: {err:?}"))?;
        let next_conventional = calling_conventions::terminal_layout::checked_align_up_u32(
            conventional_offset,
            u32::from(field_shape.alignment),
        )
        .and_then(|aligned| aligned.checked_add(field_shape.byte_size))
        .ok_or("Alpha record field offset overflow")?;
        if let Ok(placement) = resolver.field_placement(field, record_type, conventional_offset) {
            if let Some(closed) = plain_scalar_type(field)
                && matches!(placement.shape.byte_size, 1 | 2 | 4 | 8)
            {
                out.push((
                    (place, None, field.id),
                    FieldLayout {
                        offset: placement.byte_offset,
                        byte_size: placement.shape.byte_size,
                        scalar_type: Some(closed),
                    },
                ));
            } else if matches!(
                field.field_type,
                StructuralFieldType::Structural(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
            ) && field.storage.is_none()
            {
                out.push((
                    (place, None, field.id),
                    FieldLayout {
                        offset: placement.byte_offset,
                        byte_size: placement.shape.byte_size,
                        scalar_type: None,
                    },
                ));
            }
        }
        conventional_offset = next_conventional;
    }
    Ok(())
}

fn collect_sum_fields(
    resolver: &StructuralLayoutResolver<'_>,
    place: PlaceId,
    sum_type: StructuralTypeId,
    layout: &ConventionalSumLayout,
    fields_out: &mut Vec<(FieldKey, FieldLayout)>,
    cases_out: &mut Vec<((PlaceId, StructuralCaseId), usize)>,
) -> Result<(), String> {
    let decl = resolver
        .declaration(sum_type)
        .map_err(|err| format!("unknown Alpha local sum type {sum_type:?}: {err:?}"))?;
    let (common_decls, case_decls) = decl
        .shape
        .sum_members()
        .ok_or_else(|| format!("expected sum shape for Alpha local {sum_type:?}"))?;
    if case_decls.len() != layout.cases.len() {
        return Err("Alpha local sum case count mismatch".into());
    }
    let relevant_common: Vec<_> = common_decls
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .collect();
    if relevant_common.len() != layout.common_fields.len() {
        return Err("Alpha local sum common field count mismatch".into());
    }
    for (field, packed) in relevant_common.into_iter().zip(&layout.common_fields) {
        let scalar_type =
            plain_scalar_type(field).filter(|_| matches!(packed.shape.byte_size, 1 | 2 | 4 | 8));
        if scalar_type.is_some()
            || (matches!(
                field.field_type,
                StructuralFieldType::Structural(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
            ) && field.storage.is_none())
        {
            fields_out.push((
                (place, None, field.id),
                FieldLayout {
                    offset: packed.byte_offset,
                    byte_size: packed.shape.byte_size,
                    scalar_type,
                },
            ));
        }
    }
    for (ordinal, (case_decl, case_layout)) in case_decls.iter().zip(&layout.cases).enumerate() {
        cases_out.push(((place, case_decl.id), ordinal));
        let relevant_case: Vec<_> = case_decl
            .fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .collect();
        if relevant_case.len() != case_layout.fields.len() {
            return Err("Alpha local sum payload field count mismatch".into());
        }
        for (field, packed) in relevant_case.into_iter().zip(&case_layout.fields) {
            let scalar_type = plain_scalar_type(field)
                .filter(|_| matches!(packed.shape.byte_size, 1 | 2 | 4 | 8));
            if scalar_type.is_some()
                || (matches!(
                    field.field_type,
                    StructuralFieldType::Structural(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                ) && field.storage.is_none())
            {
                fields_out.push((
                    (place, Some(case_decl.id), field.id),
                    FieldLayout {
                        offset: packed.byte_offset,
                        byte_size: packed.shape.byte_size,
                        scalar_type,
                    },
                ));
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug)]
struct ResolvedField {
    offset: u32,
    byte_size: u32,
    scalar_type: Option<ClosedScalarType>,
    structural_type: Option<StructuralTypeId>,
    byte_carrier: Option<ByteSequenceCarrier>,
}

fn resolve_record_field(
    resolver: &StructuralLayoutResolver<'_>,
    record_type: StructuralTypeId,
    matcher: impl Fn(&StructuralFieldDeclaration) -> bool,
) -> Result<ResolvedField, String> {
    let decl = resolver
        .declaration(record_type)
        .map_err(|err| format!("unknown Alpha record type {record_type:?}: {err:?}"))?;
    let StructuralTypeShape::Record { fields, storage } = &decl.shape else {
        return Err(format!("expected record shape for Alpha {record_type:?}"));
    };
    if !matches!(
        storage,
        StructuralRecordStorage::Packed | StructuralRecordStorage::Authored(_)
    ) {
        return Err(format!("unsupported Alpha record storage {storage:?}"));
    }
    let mut conventional_offset = 0u32;
    for field in fields {
        if field.relevance.is_erased()
            || matches!(field.field_type, StructuralFieldType::Erased { .. })
        {
            continue;
        }
        let field_shape = resolver
            .field_shape(&field.field_type, record_type)
            .map_err(|err| format!("invalid Alpha record field shape: {err:?}"))?;
        let next_conventional = calling_conventions::terminal_layout::checked_align_up_u32(
            conventional_offset,
            u32::from(field_shape.alignment),
        )
        .and_then(|aligned| aligned.checked_add(field_shape.byte_size))
        .ok_or("Alpha record field offset overflow")?;
        if matcher(field) {
            let placement = resolver
                .field_placement(field, record_type, conventional_offset)
                .map_err(|err| format!("invalid Alpha record field placement: {err:?}"))?;
            let scalar_type = plain_scalar_type(field)
                .filter(|_| matches!(placement.shape.byte_size, 1 | 2 | 4 | 8));
            let structural_type = match field.field_type {
                StructuralFieldType::Structural(ty) if field.storage.is_none() => Some(ty),
                _ => None,
            };
            let byte_carrier = match field.field_type {
                StructuralFieldType::ByteSequence(carrier)
                | StructuralFieldType::PredicateByteSequence { carrier, .. }
                    if field.storage.is_none() =>
                {
                    Some(carrier)
                }
                _ => None,
            };
            if scalar_type.is_none() && structural_type.is_none() && byte_carrier.is_none() {
                return Err(format!("unsupported Alpha record field {:?}", field.id));
            }
            return Ok(ResolvedField {
                offset: placement.byte_offset,
                byte_size: placement.shape.byte_size,
                scalar_type,
                structural_type,
                byte_carrier,
            });
        }
        conventional_offset = next_conventional;
    }
    Err(format!("unknown Alpha record field in {record_type:?}"))
}

fn resolve_sum_field(
    resolver: &StructuralLayoutResolver<'_>,
    sum_type: StructuralTypeId,
    case: Option<StructuralCaseId>,
    matcher: impl Fn(&StructuralFieldDeclaration) -> bool,
) -> Result<ResolvedField, String> {
    let decl = resolver
        .declaration(sum_type)
        .map_err(|err| format!("unknown Alpha sum type {sum_type:?}: {err:?}"))?;
    let (common_decls, case_decls) = decl
        .shape
        .sum_members()
        .ok_or_else(|| format!("expected sum shape for Alpha {sum_type:?}"))?;
    let layout = resolver
        .sum_layout(sum_type)
        .map_err(|err| format!("invalid Alpha sum layout for {sum_type:?}: {err:?}"))?;
    let (field_decls, packed_fields): (
        Vec<&StructuralFieldDeclaration>,
        &[calling_conventions::PackedFieldLayout],
    ) = match case {
        None => (
            common_decls
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .collect(),
            layout.common_fields.as_slice(),
        ),
        Some(case_id) => {
            let index = case_decls
                .iter()
                .position(|entry| entry.id == case_id)
                .ok_or_else(|| format!("unknown Alpha sum case {case_id:?} in {sum_type:?}"))?;
            (
                case_decls[index]
                    .fields
                    .iter()
                    .filter(|field| !field.relevance.is_erased())
                    .collect(),
                layout.cases[index].fields.as_slice(),
            )
        }
    };
    if field_decls.len() != packed_fields.len() {
        return Err("Alpha sum field count mismatch".into());
    }
    for (field, packed) in field_decls.into_iter().zip(packed_fields) {
        if matcher(field) {
            let scalar_type = plain_scalar_type(field)
                .filter(|_| matches!(packed.shape.byte_size, 1 | 2 | 4 | 8));
            let structural_type = match field.field_type {
                StructuralFieldType::Structural(ty) if field.storage.is_none() => Some(ty),
                _ => None,
            };
            let byte_carrier = match field.field_type {
                StructuralFieldType::ByteSequence(carrier)
                | StructuralFieldType::PredicateByteSequence { carrier, .. }
                    if field.storage.is_none() =>
                {
                    Some(carrier)
                }
                _ => None,
            };
            if scalar_type.is_none() && structural_type.is_none() && byte_carrier.is_none() {
                return Err(format!("unsupported Alpha sum field {:?}", field.id));
            }
            return Ok(ResolvedField {
                offset: packed.byte_offset,
                byte_size: packed.shape.byte_size,
                scalar_type,
                structural_type,
                byte_carrier,
            });
        }
    }
    Err(format!("unknown Alpha sum field in {sum_type:?}"))
}

#[allow(clippy::too_many_arguments)]
fn register_local_structural_metadata(
    place: PlaceId,
    structural_type: StructuralTypeId,
    fallback_access: Option<StructuralAccess>,
    structural_geometry: Option<&(StructuralLayoutResolver<'_>, StructuralLayouts<'_>)>,
    array_locals: &mut Vec<(PlaceId, ScalarArrayStorage)>,
    structural_arrays: &mut Vec<(PlaceId, StructuralArrayLayout)>,
    element_views: &mut Vec<(PlaceId, LocalElementView)>,
    record_fields: &mut Vec<(FieldKey, FieldLayout)>,
    sum_cases: &mut Vec<((PlaceId, StructuralCaseId), usize)>,
    byte_locals: &mut Vec<(PlaceId, LocalByteSequence)>,
) -> Result<(), String> {
    let Some((resolver, layouts)) = structural_geometry else {
        return Ok(());
    };
    if let Some(storage) = layouts.scalar_array_storage(structural_type) {
        array_locals.push((place, storage));
    } else if let Ok(decl) = resolver.declaration(structural_type) {
        if decl.shape.sum_members().is_some() {
            if let Ok(layout) = resolver.sum_layout(structural_type) {
                collect_sum_fields(
                    resolver,
                    place,
                    structural_type,
                    &layout,
                    record_fields,
                    sum_cases,
                )?;
            }
        } else {
            match decl.shape {
                StructuralTypeShape::Record { .. } => {
                    collect_record_fields(resolver, place, structural_type, record_fields)?;
                }
                StructuralTypeShape::FixedArray { .. } => {
                    if let Ok(layout) = resolve_structural_array_layout(resolver, structural_type) {
                        structural_arrays.push((place, layout));
                    }
                }
                StructuralTypeShape::ElementView { .. } => {
                    if let Ok(view) = resolve_local_element_view_with_access(
                        resolver,
                        structural_type,
                        fallback_access,
                    ) {
                        element_views.push((place, view));
                    }
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                    capacity,
                }) => {
                    byte_locals.push((place, LocalByteSequence::BoundedOwned { capacity }));
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                    byte_locals.push((
                        place,
                        LocalByteSequence::ViewSlot {
                            writable: access.or(fallback_access)
                                == Some(StructuralAccess::MutableBorrow),
                        },
                    ));
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn byte_sequence_access_width(scalar_type: ClosedScalarType) -> Result<u8, String> {
    match scalar_type {
        ClosedScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned => {
            match integer.bits() {
                8 => Ok(1),
                32 => Ok(4),
                64 => Ok(8),
                bits => Err(format!("unsupported Alpha byte sequence width {bits}")),
            }
        }
        other => Err(format!("unsupported Alpha byte sequence scalar {other:?}")),
    }
}

fn resolve_local_element_view(
    resolver: &StructuralLayoutResolver<'_>,
    view_type: StructuralTypeId,
) -> Result<LocalElementView, String> {
    resolve_local_element_view_with_access(resolver, view_type, None)
}

fn resolve_local_element_view_with_access(
    resolver: &StructuralLayoutResolver<'_>,
    view_type: StructuralTypeId,
    fallback_access: Option<StructuralAccess>,
) -> Result<LocalElementView, String> {
    let decl = resolver
        .declaration(view_type)
        .map_err(|err| format!("unknown Alpha element view type {view_type:?}: {err:?}"))?;
    let StructuralTypeShape::ElementView { element, access } = decl.shape else {
        return Err(format!(
            "unsupported Alpha element view shape {view_type:?}"
        ));
    };
    let access = access
        .or(fallback_access)
        .ok_or_else(|| format!("unsupported Alpha element view shape {view_type:?}"))?;
    let elem_decl = resolver
        .declaration(element)
        .map_err(|err| format!("unknown Alpha element view element {element:?}: {err:?}"))?;
    let elem_shape = resolver
        .shape(element)
        .map_err(|err| format!("invalid Alpha element view element shape: {err:?}"))?;
    let (element_width, element_scalar) =
        if let StructuralTypeShape::PrimitiveScalar(scalar) = elem_decl.shape {
            let closed = ClosedScalarType::try_from(scalar)
                .map_err(|_| format!("unclosed Alpha element view scalar {scalar:?}"))?;
            let supported = match closed {
                ClosedScalarType::Boolean
                | ClosedScalarType::Callable(_)
                | ClosedScalarType::IeeeFloat(_) => true,
                ClosedScalarType::Integer(int) => integer::width(int.as_checking()).is_ok(),
            };
            if !supported {
                return Err(format!("unsupported Alpha element view scalar {closed:?}"));
            }
            let width = u8::try_from(elem_shape.byte_size)
                .ok()
                .filter(|w| matches!(w, 1 | 2 | 4 | 8))
                .ok_or("unsupported Alpha element view width")?;
            (Some(width), Some(closed))
        } else {
            (None, None)
        };
    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
        elem_shape.byte_size,
        u32::from(elem_shape.alignment),
    )
    .filter(|&stride| stride != 0)
    .ok_or("invalid Alpha element view stride")?;
    Ok(LocalElementView {
        stride,
        element_width,
        element_scalar,
        writable: access == StructuralAccess::MutableBorrow,
    })
}

fn resolve_structural_array_layout(
    resolver: &StructuralLayoutResolver<'_>,
    array_type: StructuralTypeId,
) -> Result<StructuralArrayLayout, String> {
    let decl = resolver
        .declaration(array_type)
        .map_err(|err| format!("unknown Alpha structural array type {array_type:?}: {err:?}"))?;
    let StructuralTypeShape::FixedArray { element, length } = decl.shape else {
        return Err(format!(
            "unsupported Alpha non-fixed structural array {array_type:?}"
        ));
    };
    let length = length
        .literal()
        .ok_or("unclosed Alpha structural array extent")?;
    let elem_shape = resolver
        .shape(element)
        .map_err(|err| format!("invalid Alpha structural array element shape: {err:?}"))?;
    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
        elem_shape.byte_size,
        u32::from(elem_shape.alignment),
    )
    .ok_or("Alpha structural array stride overflow")?;
    Ok(StructuralArrayLayout {
        stride,
        element_byte_size: elem_shape.byte_size,
        length,
    })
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
                ClosedScalarType::Boolean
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
            }
        }
    }
    value_types.sort_unstable_by_key(|&(id, _)| id);
    value_types.dedup_by_key(|(id, _)| *id);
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
            .map_err(|err| format!("invalid Alpha native geometry: {err:?}"))
        })
        .transpose()?;
    let structural_geometry = function
        .structural
        .as_ref()
        .map(|contract| -> Result<_, String> {
            let decls = contract.structural_types.as_slice();
            let inputs = contract.structural_types.storage_inputs();
            let resolver = StructuralLayoutResolver::with_storage_inputs(decls, inputs)
                .map_err(|err| format!("invalid Alpha structural type catalog: {err:?}"))?;
            let layouts = StructuralLayouts::with_storage_inputs(decls, inputs)
                .map_err(|err| format!("invalid Alpha structural layouts: {err:?}"))?;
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
                _ => {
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
                    .map_err(|err| format!("invalid Alpha block parameter shape: {err:?}"))?;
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
            if let Argument::Structural { target, .. } = arg
                && target.access == StructuralAccess::Owned
                && let Ok(OwnedArgPassing::IndirectCopy { byte_size, .. }) =
                    owned_argument(&target.destination)
            {
                let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
                total = total
                    .checked_add(words)
                    .ok_or("Alpha owned call copy scratch overflow")?;
            }
        }
        Ok(total)
    };
    for instruction in function.instructions() {
        match &instruction.kind {
            Operation::EstablishPrimitiveLocal { result, value, .. } => {
                let closed = ClosedScalarType::try_from(value.scalar_type)
                    .map_err(|_| "unclosed Alpha primitive local scalar type")?;
                reserve_words(result.place, WORD_BYTES as usize)?;
                place_types.push((result.place, result.structural_type));
                primitive_locals.push((result.place, closed));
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
                bytes,
            } => {
                let total_bytes = bytes
                    .len()
                    .checked_add(16)
                    .ok_or("Alpha byte literal exceeds frame geometry")?;
                reserve_words(destination.id, total_bytes)?;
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
                let shape = resolver
                    .shape(result.structural_type)
                    .map_err(|err| format!("invalid Alpha byte concatenation shape: {err:?}"))?;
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
            Operation::ElementViewFixedArray { result, .. }
            | Operation::ElementViewSubslice { result, .. } => {
                reserve_words(result.place, 16)?;
                place_types.push((result.place, result.structural_type));
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha element view")?;
                let view = resolve_local_element_view(resolver, result.structural_type)?;
                element_views.push((result.place, view));
            }
            Operation::EstablishElementView { result, .. } => {
                reserve_words(result.place, 16)?;
                place_types.push((result.place, result.structural_type));
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha element view")?;
                let decl = resolver
                    .declaration(result.structural_type)
                    .map_err(|err| format!("unknown Alpha element view type: {err:?}"))?;
                match decl.shape {
                    StructuralTypeShape::ElementView { .. } => {
                        let view = resolve_local_element_view(resolver, result.structural_type)?;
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
                    _ => {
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
                            .map_err(|err| format!("invalid Alpha reference shape: {err:?}"))?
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
                    .map_err(|err| format!("unknown Alpha UpgradeMutability type: {err:?}"))?;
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
                                .map_err(|err| format!("invalid Alpha reference shape: {err:?}"))?
                                .byte_size,
                        )
                        .map_err(|_| "Alpha reference exceeds frame geometry")?;
                        reserve_words(result.place, byte_size)?;
                        place_types.push((result.place, result.structural_type));
                        if is_scalar_reference_type(result.structural_type) {
                            scalar_ref_descriptors.push(result.place);
                        }
                    }
                    _ => {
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
                    .map_err(|err| format!("unknown Alpha BorrowAt type: {err:?}"))?;
                if element_count.is_some() {
                    reserve_words(result.place, 16)?;
                    place_types.push((result.place, result.structural_type));
                    match decl.shape {
                        StructuralTypeShape::ElementView { .. } => {
                            let view =
                                resolve_local_element_view(resolver, result.structural_type)?;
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
                        _ => {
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
                            .map_err(|err| format!("invalid Alpha BorrowAt shape: {err:?}"))?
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
            Operation::InitializeByteRun {
                result,
                result_byte_size,
                ..
            }
            | Operation::SplitRun {
                result,
                result_byte_size,
                ..
            }
            | Operation::MergeRun {
                result,
                result_byte_size,
                ..
            } => {
                let byte_size = usize::try_from(*result_byte_size)
                    .map_err(|_| "Alpha byte run result exceeds frame geometry")?;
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
            Operation::EstablishRunSlice {
                result,
                result_byte_size,
                ..
            } => {
                let byte_size = usize::try_from(*result_byte_size)
                    .map_err(|_| "Alpha run slice exceeds frame geometry")?;
                reserve_words(result.place, byte_size.max(16))?;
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
                    let shape = resolver.shape(result.structural_type).map_err(|err| {
                        format!("invalid Alpha structural call result shape: {err:?}")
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
            _ => {}
        }
    }
    block_structural_params.sort_unstable_by_key(|&(place, _)| place);
    let mut max_owned_binding_scratch_words = 0usize;
    let mut record_edge_bindings = |bindings: &[LegalizedStructuralBinding]| -> Result<(), String> {
        let mut owned_count = 0usize;
        let mut owned_words = 0usize;
        for binding in bindings {
            if let Ok(pos) = block_structural_params
                .binary_search_by_key(&binding.semantic.parameter, |&(place, _)| place)
                && let BlockParamKind::Owned { byte_size } = block_structural_params[pos].1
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
            _ => {}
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
    locals.sort_unstable_by_key(|&(place, _)| place);
    if locals.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("duplicate Alpha local place establishment".into());
    }
    param_pointers.sort_unstable();
    readonly_param_places.sort_unstable();
    scalar_ref_descriptors.sort_unstable();
    scalar_ref_descriptors.dedup();
    primitive_locals.sort_unstable_by_key(|&(place, _)| place);
    place_types.sort_unstable_by_key(|&(place, _)| place);
    array_locals.sort_unstable_by_key(|&(place, _)| place);
    structural_arrays.sort_unstable_by_key(|&(place, _)| place);
    element_views.sort_unstable_by_key(|&(place, _)| place);
    record_fields.sort_unstable_by_key(|&(key, _)| key);
    sum_cases.sort_unstable_by_key(|&(key, _)| key);
    byte_locals.sort_unstable_by_key(|&(place, _)| place);
    let mut selector = Selector {
        machine: function.machine,
        descriptors,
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
        match argument(&parameter.placement)? {
            ArgHome::Register(reg) => reg_param_copies.push((Value(parameter.value), reg)),
            ArgHome::Stack(offset) => stack_param_loads.push((parameter.value, offset)),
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
        if block.id == function.entry_block {
            parameters.extend(function.parameters.iter().map(|parameter| parameter.value));
        }
        parameters.extend(block.parameters.iter().map(|parameter| parameter.value));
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
            has_structural_parameters: !block.structural_parameters.is_empty(),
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

    fn operation(
        &mut self,
        instruction: &LegalizedScalarInstruction,
        next: Option<&Terminator>,
    ) -> Result<(), String> {
        let definition = || {
            instruction
                .result
                .as_ref()
                .ok_or("missing Alpha scalar result")
        };
        let result = || definition().map(|result| result.value);
        match &instruction.kind {
            Operation::Constant(value) => {
                let bits = match *value {
                    IntegerValue::Signed(value) => i64::try_from(value).map(|signed| signed as u64),
                    IntegerValue::Unsigned(value) => u64::try_from(value),
                }
                .map_err(|_| "integer constant exceeds an Alpha register")?;
                self.code.push(Instruction::Imm(Value(result()?), bits));
            }
            Operation::MachineAddress { machine } => {
                self.indirect_targets.push(*machine);
                self.code
                    .push(Instruction::Imm(Value(result()?), machine.get()));
            }
            Operation::SelectMachine { descriptor } => {
                let pos = self
                    .descriptors
                    .binary_search_by_key(descriptor, |&(id, _)| id)
                    .map_err(|_| format!("unknown Alpha machine descriptor {descriptor:?}"))?;
                let machine = self.descriptors[pos].1;
                self.indirect_targets.push(machine);
                self.code
                    .push(Instruction::Imm(Value(result()?), machine.get()));
            }
            Operation::BooleanNot { operand } => {
                self.code.extend([
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Sub(SCRATCH, Value(*operand)),
                    Instruction::Mov(Value(result()?), SCRATCH),
                ]);
            }
            Operation::BitwiseNot { operand } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bitwise complement requires an integer result".into());
                };
                self.bitwise_not(integer.as_checking(), result()?, *operand)?;
            }
            Operation::BitwiseAnd { left, right } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bitwise AND requires an integer result".into());
                };
                self.bitwise(
                    integer::BitwiseOp::And,
                    integer.as_checking(),
                    result()?,
                    *left,
                    *right,
                )?;
            }
            Operation::BitwiseOr { left, right } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bitwise OR requires an integer result".into());
                };
                self.bitwise(
                    integer::BitwiseOp::Or,
                    integer.as_checking(),
                    result()?,
                    *left,
                    *right,
                )?;
            }
            Operation::BitwiseXor { left, right } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bitwise XOR requires an integer result".into());
                };
                self.bitwise(
                    integer::BitwiseOp::Xor,
                    integer.as_checking(),
                    result()?,
                    *left,
                    *right,
                )?;
            }
            Operation::WrappingShiftLeft { value, count }
            | Operation::WrappingShiftRight { value, count }
            | Operation::ExactShiftLeft { value, count, .. }
            | Operation::ExactShiftRight { value, count, .. } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha shift requires an integer result".into());
                };
                let count_signed = match self
                    .value_types
                    .binary_search_by_key(count, |&(id, _)| id)
                    .ok()
                    .map(|idx| self.value_types[idx].1)
                {
                    Some(ClosedScalarType::Integer(count_type)) => {
                        count_type.as_checking().sign() == semantic_vocabulary::IntegerSign::Signed
                    }
                    _ => {
                        return Err(format!(
                            "Alpha shift count {count:?} has missing or non-integer type"
                        ));
                    }
                };
                let right = matches!(
                    instruction.kind,
                    Operation::WrappingShiftRight { .. } | Operation::ExactShiftRight { .. }
                );
                let wrapping = matches!(
                    instruction.kind,
                    Operation::WrappingShiftLeft { .. } | Operation::WrappingShiftRight { .. }
                );
                self.shift(
                    right,
                    wrapping,
                    integer.as_checking(),
                    count_signed,
                    result()?,
                    *value,
                    *count,
                )?;
            }
            Operation::IntegerWiden { operand, .. }
            | Operation::IntegerExactCast { operand, .. } => {
                self.code
                    .push(Instruction::Mov(Value(result()?), Value(*operand)));
            }
            Operation::ScalarRepresentationView {
                operand,
                source_type,
            } => {
                self.scalar_representation_view(
                    *source_type,
                    definition()?.scalar_type,
                    result()?,
                    *operand,
                )?;
            }
            Operation::Compare {
                predicate,
                operand_type,
                right_operand_type,
                left,
                right,
            } => {
                self.compare(
                    *predicate,
                    [*operand_type, *right_operand_type],
                    result()?,
                    *left,
                    *right,
                )?;
            }
            Operation::SaturatingBinary {
                operator,
                left,
                right,
            } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha saturating arithmetic requires an integer result".into());
                };
                self.saturating_binary(*operator, integer.as_checking(), result()?, *left, *right)?;
            }
            Operation::TrappingBinary { form, left, right } => {
                self.trapping_binary(*form, result()?, *left, *right)?;
            }
            Operation::TrappingConvert {
                form,
                source,
                operand,
            } => {
                self.trapping_convert(*form, *source, result()?, *operand)?;
            }
            Operation::BitOp { operation, operand } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bit operation requires an integer result".into());
                };
                self.bit_op(*operation, integer.as_checking(), result()?, *operand)?;
            }
            Operation::EstablishPrimitiveLocal { result, value, .. } => {
                self.local_address(result.place)?;
                self.code
                    .push(Instruction::Store(SCRATCH, Value(value.value)));
            }
            Operation::EstablishScalarArray {
                result,
                elements,
                storage,
            } => {
                self.establish_scalar_array(result.place, elements, *storage)?;
            }
            Operation::EstablishZeroedStructural { result, shape } => {
                self.zero_local_words(result.place, shape.byte_size)?;
            }
            Operation::EstablishStructuralLocal { .. } => {}
            Operation::EstablishRecord { result, fields, .. } => {
                self.establish_fields(result.place, None, fields)?;
            }
            Operation::EstablishCase {
                result,
                result_case,
                fields,
                layout,
            } => {
                self.establish_case(result.place, *result_case, fields, layout)?;
            }
            Operation::StructuralCaseMembership {
                source,
                path,
                case_tag,
                tag_byte_offset,
                tag_byte_size,
                discriminant,
                indices,
                pointer_slots,
                ..
            } if path.is_empty() && indices.is_empty() && pointer_slots.is_empty() => {
                self.case_membership(
                    *source,
                    *case_tag,
                    *tag_byte_offset,
                    *tag_byte_size,
                    *discriminant,
                    result()?,
                )?;
            }
            Operation::StructuralScalarFieldRead {
                source,
                case,
                field,
            } => {
                if source.path.is_empty() {
                    self.read_local_field(source.place, *case, *field, result()?)?;
                } else {
                    self.read_projected_field(
                        source.place,
                        &source.path,
                        *case,
                        *field,
                        result()?,
                    )?;
                }
            }
            Operation::StructuralScalarFieldStore {
                destination,
                path,
                field,
                value,
                byte_offset,
                byte_size,
                indices,
                ..
            } => {
                if path.is_empty() && indices.is_empty() {
                    self.store_local_field(
                        destination.place(),
                        *field,
                        value.value,
                        *byte_offset,
                        *byte_size,
                    )?;
                } else {
                    self.store_projected_field(
                        destination.place(),
                        path,
                        indices,
                        *field,
                        value.value,
                        *byte_offset,
                        *byte_size,
                    )?;
                }
            }
            Operation::StructuralLeafCopy {
                result,
                source,
                path: StructuralCopyPath::Ordinary(segs),
                byte_offset,
                shape,
                indices,
            } => {
                if segs.is_empty() && indices.is_empty() && *byte_offset == 0 {
                    self.copy_local_bytes(result.place, 0, *source, 0, shape.byte_size)?;
                } else {
                    self.copy_projected_leaf(
                        result.place,
                        *source,
                        segs,
                        indices,
                        *byte_offset,
                        shape.byte_size,
                    )?;
                }
            }
            Operation::StoreStructuralField {
                destination,
                path,
                field,
                value,
                byte_offset,
                shape,
                indices,
                ..
            } => {
                if path.is_empty() && indices.is_empty() {
                    self.store_local_structural_field(
                        destination.place(),
                        *field,
                        *value,
                        *byte_offset,
                        shape.byte_size,
                    )?;
                } else {
                    self.store_projected_structural_field(
                        destination.place(),
                        path,
                        indices,
                        *field,
                        *value,
                        *byte_offset,
                        shape.byte_size,
                    )?;
                }
            }
            Operation::EstablishByteSequenceLiteral {
                destination, bytes, ..
            } => {
                self.establish_byte_sequence_literal(destination.id, bytes)?;
            }
            Operation::ByteSequenceLength {
                source,
                indices,
                length_byte_offset,
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.byte_sequence_length(source.place, *length_byte_offset, result()?)?;
                } else {
                    self.structural_byte_sequence_field_length(source, None, indices, result()?)?;
                }
            }
            Operation::ByteSequenceRead {
                source,
                indices,
                index,
                ..
            } => {
                let scalar_type = definition()?.scalar_type;
                if source.path.is_empty() && indices.is_empty() {
                    self.byte_sequence_read(source.place, *index, scalar_type, result()?)?;
                } else {
                    self.structural_byte_sequence_field_read(
                        source,
                        None,
                        indices,
                        *index,
                        scalar_type,
                        result()?,
                    )?;
                }
            }
            Operation::ByteSequenceWrite {
                destination,
                indices,
                index,
                value,
                ..
            } => {
                if destination.path.is_empty() && indices.is_empty() {
                    self.byte_sequence_write(destination.place, *index, *value)?;
                } else {
                    self.structural_byte_sequence_field_write(
                        destination,
                        None,
                        indices,
                        *index,
                        *value,
                    )?;
                }
            }
            Operation::ByteSequenceStore {
                destination,
                source,
                length,
                ..
            } => {
                self.byte_sequence_store(*destination, *source, *length)?;
            }
            Operation::StructuralByteSequenceFieldLength {
                indices,
                source,
                field,
            } => {
                self.structural_byte_sequence_field_length(
                    source,
                    Some(*field),
                    indices,
                    result()?,
                )?;
            }
            Operation::StructuralByteSequenceFieldRead {
                indices,
                source,
                field,
                index,
                ..
            } => {
                let scalar_type = definition()?.scalar_type;
                self.structural_byte_sequence_field_read(
                    source,
                    Some(*field),
                    indices,
                    *index,
                    scalar_type,
                    result()?,
                )?;
            }
            Operation::StructuralByteSequenceFieldByteStore {
                destination,
                field,
                index,
                value,
                ..
            } => {
                self.structural_byte_sequence_field_write(
                    destination,
                    Some(*field),
                    &[],
                    *index,
                    *value,
                )?;
            }
            Operation::StructuralByteSequenceFieldStore {
                destination,
                field,
                source,
                length,
                ..
            } => {
                self.structural_byte_sequence_field_store(destination, *field, *source, *length)?;
            }
            Operation::StructuralByteViewFieldStore {
                indices,
                destination,
                field,
                source,
            } => {
                self.structural_byte_view_field_store(destination, *field, indices, *source)?;
            }
            Operation::ByteSequenceSubslice {
                result,
                source,
                indices,
                start,
                end,
                ..
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.byte_sequence_subslice(result.place, source.place, *start, *end)?;
                } else {
                    self.projected_byte_sequence_subslice(
                        result.place,
                        source,
                        indices,
                        *start,
                        *end,
                    )?;
                }
            }
            Operation::EstablishByteSequenceConcatenation {
                result,
                left,
                right,
                ..
            } => {
                self.byte_sequence_concat(result.place, left, right)?;
            }
            Operation::ByteSequenceEqual { left, right } => {
                self.byte_sequence_equal(left, right, result()?)?;
            }
            Operation::ByteSequencePredicate { operand, predicate } => {
                self.byte_sequence_predicate(operand, *predicate, result()?)?;
            }
            Operation::HostedWriteByteI32 {
                execution: BoundaryExecutionBinding::CompilerBuiltin(_),
                source,
                ..
            } => {
                self.hosted_write_byte_i32(instruction.result.is_some(), *source)?;
            }
            Operation::EstablishStructuralArray {
                result,
                elements,
                shape,
            } => {
                self.establish_structural_array(result.place, elements, shape.byte_size)?;
            }
            Operation::ElementViewFixedArray {
                result,
                source,
                indices,
                length,
                ..
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.element_view_fixed_array(result.place, source.place, *length)?;
                } else {
                    self.projected_element_view_fixed_array(
                        result.place,
                        source,
                        indices,
                        *length,
                    )?;
                }
            }
            Operation::EstablishElementView {
                result,
                destination,
                source,
                element,
                region,
                indices,
                ..
            } => {
                self.establish_element_view(
                    result.place,
                    result.structural_type,
                    *destination,
                    source,
                    *element,
                    *region,
                    indices,
                )?;
            }
            Operation::ElementViewSubslice {
                result,
                source,
                indices,
                start,
                end,
                ..
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.element_view_subslice(result.place, source.place, *start, *end)?;
                } else {
                    self.projected_element_view_subslice(
                        result.place,
                        source,
                        indices,
                        *start,
                        *end,
                    )?;
                }
            }
            Operation::ElementViewLength {
                source,
                indices,
                length_byte_offset,
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.element_view_length(source.place, *length_byte_offset, result()?)?;
                } else {
                    self.projected_element_view_length(
                        source,
                        indices,
                        *length_byte_offset,
                        result()?,
                    )?;
                }
            }
            Operation::ElementViewRead {
                source,
                index,
                path,
                indices,
                ..
            } => {
                let scalar_type = definition()?.scalar_type;
                if source.path.is_empty() {
                    if path.is_empty() && indices.is_empty() {
                        self.element_view_read(source.place, *index, scalar_type, result()?)?;
                    } else {
                        self.element_view_projected_read(
                            source.place,
                            *index,
                            path,
                            indices,
                            scalar_type,
                            result()?,
                        )?;
                    }
                } else {
                    self.projected_element_view_read(
                        source,
                        *index,
                        path,
                        indices,
                        scalar_type,
                        result()?,
                    )?;
                }
            }
            Operation::ElementViewWrite {
                path,
                destination,
                indices,
                index,
                value,
                ..
            } => {
                if destination.path.is_empty() {
                    if path.is_empty() && indices.is_empty() {
                        self.element_view_write(destination.place, *index, *value)?;
                    } else {
                        self.element_view_projected_write(
                            destination.place,
                            *index,
                            path,
                            indices,
                            *value,
                        )?;
                    }
                } else {
                    self.projected_element_view_write(destination, *index, path, indices, *value)?;
                }
            }
            Operation::EstablishReference {
                result,
                source,
                storage,
                indices,
                ..
            } => match storage {
                None => {
                    self.establish_reference(
                        result.place,
                        source.place,
                        &source.path,
                        indices,
                        false,
                    )?;
                }
                Some(storage) => {
                    self.establish_storage_reference(
                        result.place,
                        source.place,
                        &source.path,
                        *storage,
                        indices,
                    )?;
                }
            },
            Operation::EstablishAccessReference {
                result,
                source,
                correspondence,
                indices,
                ..
            } => {
                self.establish_access_reference(result.place, source, correspondence, indices)?;
            }
            Operation::UpgradeMutability {
                result,
                source,
                indices,
                ..
            } => {
                self.upgrade_mutability(result.place, source.place, &source.path, indices)?;
            }
            Operation::BorrowAt {
                result,
                address,
                element_count,
                ..
            } => {
                self.borrow_at(result.place, *address, *element_count)?;
            }
            Operation::InitializeByteRun {
                result,
                source,
                source_base_offset,
                source_length_offset,
                result_base_offset,
                result_length_offset,
                result_count_offset,
                element_layout,
                ..
            } => {
                self.initialize_byte_run(
                    result.place,
                    source.place,
                    *source_base_offset,
                    *source_length_offset,
                    *result_base_offset,
                    *result_length_offset,
                    *result_count_offset,
                    *element_layout,
                )?;
            }
            Operation::SplitRun {
                result,
                source,
                cut,
                source_base_offset,
                source_length_offset,
                source_count_offset,
                left_base_offset,
                left_length_offset,
                left_count_offset,
                right_base_offset,
                right_length_offset,
                right_count_offset,
                ..
            } => {
                self.split_run(
                    result.place,
                    source.place,
                    *cut,
                    (
                        *source_base_offset,
                        *source_length_offset,
                        *source_count_offset,
                    ),
                    (*left_base_offset, *left_length_offset, *left_count_offset),
                    (
                        *right_base_offset,
                        *right_length_offset,
                        *right_count_offset,
                    ),
                )?;
            }
            Operation::MergeRun {
                result,
                left,
                right,
                left_base_offset,
                left_length_offset,
                left_count_offset,
                right_base_offset,
                right_length_offset,
                right_count_offset,
                result_base_offset,
                result_length_offset,
                result_count_offset,
                ..
            } => {
                self.merge_run(
                    result.place,
                    left.place,
                    right.place,
                    (*left_base_offset, *left_length_offset, *left_count_offset),
                    (
                        *right_base_offset,
                        *right_length_offset,
                        *right_count_offset,
                    ),
                    (
                        *result_base_offset,
                        *result_length_offset,
                        *result_count_offset,
                    ),
                )?;
            }
            Operation::EstablishRunSlice {
                result,
                source,
                source_base_offset,
                source_count_offset,
                ..
            } => {
                self.establish_run_slice(
                    result.place,
                    source.place,
                    *source_base_offset,
                    *source_count_offset,
                )?;
            }
            Operation::EstablishActivationClaim {
                result,
                bound,
                committed,
                established_case,
                rejected_case,
                layout,
                ..
            } => {
                self.establish_activation_claim(
                    result.place,
                    result.structural_type,
                    *bound,
                    *committed,
                    *established_case,
                    *rejected_case,
                    layout,
                )?;
            }
            Operation::SplitActivationClaim {
                result,
                source,
                layout,
                ..
            } => {
                self.divide_activation_claim(result.place, source.place, layout, true)?;
            }
            Operation::MergeActivationClaim {
                result,
                lower,
                layout,
                ..
            } => {
                self.divide_activation_claim(result.place, lower.place, layout, false)?;
            }
            Operation::ReleaseActivationClaim { .. } | Operation::ReleaseReference { .. } => {}
            Operation::IeeeFloatCompare {
                comparison,
                format,
                left,
                right,
            } => {
                self.ieee_float_compare(result()?, *comparison, *format, *left, *right)?;
            }
            Operation::IeeeFloatClassify {
                format,
                argument,
                result,
                layout,
                ..
            } => {
                self.ieee_float_classify(
                    result.place,
                    result.structural_type,
                    *format,
                    *argument,
                    layout,
                )?;
            }
            Operation::FloatResultPolicy { format, policy } => {
                self.float_result_policy(result()?, *format, *policy)?;
            }
            Operation::NearestIeeeFloatArithmetic {
                realization,
                arguments,
                ..
            } => {
                self.nearest_ieee_float_arithmetic(result()?, *realization, arguments)?;
            }
            Operation::PrimitiveLocalStore { destination, value } => {
                if self
                    .readonly_param_places
                    .binary_search(destination)
                    .is_ok()
                {
                    return Err("Alpha cannot write through a shared scalar borrow".into());
                }
                self.local_address(*destination)?;
                if self.is_scalar_ref_descriptor(*destination) {
                    self.emit_store_encoded_scalar(Value(value.value));
                } else if let Some(closed) = self.primitive_local_scalar(*destination) {
                    self.store_le_bytes(Value(value.value), scalar_storage_byte_size(closed)?)?;
                } else {
                    self.code
                        .push(Instruction::Store(SCRATCH, Value(value.value)));
                }
            }
            Operation::PrimitiveScalarRead {
                storage_scalar,
                source,
                path,
                indices,
            } => {
                let destination = result()?;
                if path.is_empty() && indices.is_empty() {
                    self.local_address(*source)?;
                    if self.is_scalar_ref_descriptor(*source) {
                        self.emit_load_encoded_scalar(destination);
                    } else if let Some(closed) = self.primitive_local_scalar(*source) {
                        self.load_le_bytes(destination, scalar_storage_byte_size(closed)?, closed)?;
                    } else {
                        self.code
                            .push(Instruction::Load(Value(destination), SCRATCH));
                    }
                } else if self.try_resolve_scalar_ref_descriptor_prefix(*source, path, indices)? {
                    self.emit_load_encoded_scalar(destination);
                } else {
                    self.read_local_projected_scalar(
                        *source,
                        path,
                        indices,
                        *storage_scalar,
                        destination,
                    )?;
                }
            }
            Operation::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                byte_offset,
                byte_size,
                indices,
            } => {
                let target_place = destination.place();
                if self
                    .readonly_param_places
                    .binary_search(&target_place)
                    .is_ok()
                {
                    return Err("Alpha cannot write through a shared borrow".into());
                }
                if path.is_empty()
                    && indices.is_empty()
                    && self.is_scalar_ref_descriptor(target_place)
                {
                    self.local_address(target_place)?;
                    self.emit_store_encoded_scalar(Value(value.value));
                } else if self.try_resolve_scalar_ref_descriptor_prefix(
                    target_place,
                    path,
                    indices,
                )? {
                    self.emit_store_encoded_scalar(Value(value.value));
                } else {
                    self.store_local_projected_scalar(
                        target_place,
                        path,
                        indices,
                        value.value,
                        *byte_offset,
                        *byte_size,
                    )?;
                }
            }
            Operation::DecomposeStructuralValue { .. }
            | Operation::EstablishTrivialAffineLocal { .. } => {}
            Operation::Call(call) => {
                self.call(call, instruction.result.as_ref().map(|r| r.value), next)?
            }
            Operation::ObserveStorageLocation {
                query,
                source,
                path,
                indices,
            } => {
                let def = definition()?;
                self.observe_storage_location(
                    *query,
                    *source,
                    path,
                    indices,
                    def.value,
                    def.scalar_type,
                )?;
            }
            Operation::AtomicFence { .. } => {
                if instruction.result.is_some() {
                    return Err("Alpha atomic fence cannot produce a scalar result".into());
                }
                // AlphaBootstrapV5 is strictly single-threaded and sequentially consistent.
            }
            Operation::AtomicAccess {
                location,
                scalar_type,
                field_byte_offset,
                event,
                outcome,
            } => {
                self.atomic_access(
                    location,
                    *scalar_type,
                    *field_byte_offset,
                    *event,
                    outcome.as_ref(),
                    instruction.result.as_ref().map(|r| r.value),
                )?;
            }
            op => {
                let (operator, wrapping, left, right) = match op {
                    Operation::ExactBinary {
                        operator,
                        left,
                        right,
                        ..
                    } => (*operator, false, left, right),
                    Operation::WrappingAdd { left, right } => (Operator::Add, true, left, right),
                    Operation::WrappingSubtract { left, right } => {
                        (Operator::Subtract, true, left, right)
                    }
                    Operation::WrappingMultiply { left, right } => {
                        (Operator::Multiply, true, left, right)
                    }
                    Operation::WrappingDivide { left, right, .. } => {
                        (Operator::Divide, true, left, right)
                    }
                    Operation::WrappingRemainder { left, right, .. } => {
                        (Operator::Remainder, true, left, right)
                    }
                    _ => {
                        return Err(format!(
                            "unsupported Alpha operation in {:?}: {op:?}",
                            self.machine
                        ));
                    }
                };
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha arithmetic requires an integer result".into());
                };
                self.arithmetic(
                    operator,
                    wrapping,
                    integer.as_checking(),
                    result()?,
                    *left,
                    *right,
                )?;
            }
        }
        Ok(())
    }

    fn observe_storage_location(
        &mut self,
        query: StorageLocationQuery,
        source: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        result_value: ValueId,
        result_type: ClosedScalarType,
    ) -> Result<(), String> {
        if !query.admits_result(result_type.as_checking()) {
            return Err(format!(
                "invalid Alpha storage location query {query:?} result {result_type:?}"
            ));
        }
        if self.scalar_ref_descriptors.binary_search(&source).is_ok() {
            if !path.is_empty() || !indices.is_empty() {
                return Err(
                    "Alpha storage location query cannot project past a borrowed scalar reference"
                        .into(),
                );
            }
            self.local_address(source)?;
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
        } else {
            self.resolve_local_path(source, path, indices)?;
        }
        match query {
            StorageLocationQuery::Address => {
                self.code
                    .push(Instruction::Mov(Value(result_value), SCRATCH));
            }
            StorageLocationQuery::Alignment => {
                let root_type = self.place_type(source)?;
                let geometry = self
                    .native_geometry
                    .as_ref()
                    .ok_or("missing native geometry for Alpha alignment query")?;
                let limit = geometry
                    .location_alignment_limit(root_type, path)
                    .ok_or("missing Alpha storage location alignment limit")?;
                self.code.extend([
                    Instruction::Mov(TEMP7, SCRATCH),
                    Instruction::Imm(TEMP6, limit),
                ]);
                self.bitwise_regs(integer::BitwiseOp::Or, TEMP7, TEMP7, TEMP6);
                self.code
                    .extend([Instruction::Imm(TEMP6, 0), Instruction::Sub(TEMP6, TEMP7)]);
                self.bitwise_regs(integer::BitwiseOp::And, Value(result_value), TEMP7, TEMP6);
            }
        }
        Ok(())
    }

    fn atomic_access(
        &mut self,
        location: &terminal_psi::StructuralArgument,
        scalar_type: ClosedIntegerType,
        field_byte_offset: u32,
        event: AtomicAccessEvent,
        outcome: Option<&(
            terminal_psi::StructuralOperationResult,
            ConventionalSumLayout,
        )>,
        result_value: Option<ValueId>,
    ) -> Result<(), String> {
        let bits = integer::width(scalar_type.as_checking())?;
        let byte_size = match bits {
            8 => 1u8,
            16 => 2u8,
            32 => 4u8,
            64 => 8u8,
            _ => return Err(format!("unsupported Alpha atomic width {bits}")),
        };
        let signed = scalar_type.as_checking().sign() == IntegerSign::Signed;
        if event.observes_resident() && location.access == StructuralAccess::WriteOnlyBorrow {
            return Err("Alpha atomic observation cannot read a write-only borrow".into());
        }
        if result_value.is_some()
            != (event.observes_resident() && event.single_attempt_custody().is_none())
        {
            return Err("Alpha atomic access scalar result presence mismatch".into());
        }
        if event.single_attempt_custody().is_some() != outcome.is_some() {
            return Err("Alpha atomic access outcome presence mismatch".into());
        }
        let projected = self.resolve_local_path(location.place, &location.path, &[])?;
        if let Some(static_offset) = projected.static_offset
            && static_offset != field_byte_offset
        {
            return Err("Alpha atomic access field offset mismatch".into());
        }
        // Keep the resolved cell address in TEMP7 across load/store/bitwise helpers.
        self.code.push(Instruction::Mov(TEMP7, SCRATCH));
        match event {
            AtomicAccessEvent::Load { .. } => {
                let dst = result_value.ok_or("missing Alpha atomic load result")?;
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(Value(dst), byte_size, signed)?;
            }
            AtomicAccessEvent::Store { value, .. } => {
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.store_le_bytes(Value(value), byte_size)?;
            }
            AtomicAccessEvent::Swap { value, .. } => {
                let dst = result_value.ok_or("missing Alpha atomic swap result")?;
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(TEMP6, byte_size, signed)?;
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.store_le_bytes(Value(value), byte_size)?;
                self.code.push(Instruction::Mov(Value(dst), TEMP6));
            }
            AtomicAccessEvent::ReadModifyWrite {
                operation, operand, ..
            } => {
                let dst = result_value.ok_or("missing Alpha atomic RMW result")?;
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(TEMP6, byte_size, signed)?;
                match operation {
                    AtomicReadModifyWrite::FetchAdd => {
                        self.code.extend([
                            Instruction::Mov(SCRATCH, TEMP6),
                            Instruction::Add(SCRATCH, Value(operand)),
                        ]);
                        if bits < 64 {
                            self.wrap(bits, signed);
                        }
                        self.code.push(Instruction::Mov(TEMP5, SCRATCH));
                    }
                    AtomicReadModifyWrite::FetchSub => {
                        self.code.extend([
                            Instruction::Mov(SCRATCH, TEMP6),
                            Instruction::Sub(SCRATCH, Value(operand)),
                        ]);
                        if bits < 64 {
                            self.wrap(bits, signed);
                        }
                        self.code.push(Instruction::Mov(TEMP5, SCRATCH));
                    }
                    AtomicReadModifyWrite::FetchAnd => {
                        self.bitwise_regs(integer::BitwiseOp::And, TEMP5, TEMP6, Value(operand));
                    }
                    AtomicReadModifyWrite::FetchOr => {
                        self.bitwise_regs(integer::BitwiseOp::Or, TEMP5, TEMP6, Value(operand));
                    }
                    AtomicReadModifyWrite::FetchXor => {
                        self.bitwise_regs(integer::BitwiseOp::Xor, TEMP5, TEMP6, Value(operand));
                    }
                }
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.store_le_bytes(TEMP5, byte_size)?;
                self.code.push(Instruction::Mov(Value(dst), TEMP6));
            }
            AtomicAccessEvent::CompareExchange {
                expected,
                replacement,
                ..
            } => {
                let dst = result_value.ok_or("missing Alpha atomic compare_exchange result")?;
                let write = self.label();
                let done = self.label();
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(TEMP6, byte_size, signed)?;
                self.code.extend([
                    Instruction::Mov(SCRATCH, Value(expected)),
                    Instruction::JumpEqual(TEMP6, SCRATCH, write),
                    Instruction::Jump(done),
                    Instruction::Label(write),
                    Instruction::Mov(SCRATCH, TEMP7),
                ]);
                self.store_le_bytes(Value(replacement), byte_size)?;
                self.code.extend([
                    Instruction::Label(done),
                    Instruction::Mov(Value(dst), TEMP6),
                ]);
            }
            AtomicAccessEvent::CompareExchangeOnce {
                expected,
                replacement,
                ..
            } => {
                let Some((outcome_result, layout)) = outcome else {
                    return Err("missing Alpha compare_exchange_once outcome".into());
                };
                if layout.cases.len() < 3
                    || layout.cases[0].fields.is_empty()
                    || layout.cases[2].fields != layout.cases[0].fields
                {
                    return Err("invalid Alpha compare_exchange_once outcome layout".into());
                }
                let observing = layout.cases[1].fields.is_empty();
                if !observing && layout.cases[1].fields != layout.cases[0].fields {
                    return Err(
                        "invalid Alpha non-observing compare_exchange_once outcome layout".into(),
                    );
                }
                let payload = &layout.cases[0].fields[0];
                let payload_bytes = u8::try_from(payload.shape.byte_size)
                    .map_err(|_| "Alpha atomic outcome payload exceeds byte width")?;
                let tag_bytes = u8::try_from(layout.tag_shape.byte_size)
                    .map_err(|_| "Alpha atomic outcome tag exceeds byte width")?;
                let exchanged = self.label();
                let done = self.label();
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(TEMP6, byte_size, signed)?;
                self.code.extend([
                    Instruction::Mov(SCRATCH, Value(expected)),
                    Instruction::JumpEqual(TEMP6, SCRATCH, exchanged),
                    Instruction::Imm(TEMP5, 0),
                ]);
                if !observing {
                    self.code.push(Instruction::Mov(TEMP6, Value(replacement)));
                }
                self.code.extend([
                    Instruction::Jump(done),
                    Instruction::Label(exchanged),
                    Instruction::Mov(SCRATCH, TEMP7),
                ]);
                self.store_le_bytes(Value(replacement), byte_size)?;
                self.code
                    .extend([Instruction::Imm(TEMP5, 1), Instruction::Label(done)]);
                self.raw_local_slot_address(outcome_result.place)?;
                if payload.byte_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(payload.byte_offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                self.store_le_bytes(TEMP6, payload_bytes)?;
                self.raw_local_slot_address(outcome_result.place)?;
                if layout.tag_byte_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.tag_byte_offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                self.store_le_bytes(TEMP5, tag_bytes)?;
            }
        }
        Ok(())
    }

    fn scalar_representation_view(
        &mut self,
        source_type: ClosedScalarType,
        target_type: ClosedScalarType,
        result: ValueId,
        operand: ValueId,
    ) -> Result<(), String> {
        match terminal_semantics::ScalarRepresentationViewPair::classify(
            source_type.as_checking(),
            target_type.as_checking(),
        ) {
            Some(
                terminal_semantics::ScalarRepresentationViewPair::BooleanByte { .. }
                | terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. },
            ) => {
                self.code
                    .push(Instruction::Mov(Value(result), Value(operand)));
                Ok(())
            }
            _ => Err(format!(
                "unsupported Alpha scalar representation view {source_type:?} -> {target_type:?}"
            )),
        }
    }

    fn terminator(&mut self, terminator: &Terminator) -> Result<(), String> {
        match terminator {
            Terminator::Jump { successor, .. } => self.successor(successor)?,
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => {
                let otherwise = self.label();
                self.code
                    .push(Instruction::JumpZero(Value(*condition), otherwise));
                self.successor(when_true)?;
                self.code.push(Instruction::Label(otherwise));
                self.successor(when_false)?;
            }
            Terminator::StructuralCase {
                source,
                path,
                indices,
                byte_offset,
                layout,
                pointer_slots,
                cases,
                ..
            } if path.is_empty() && indices.is_empty() && pointer_slots.is_empty() => {
                self.structural_case_terminator(source.place(), *byte_offset, layout, cases)?;
            }
            Terminator::Return(returned) => {
                self.emit_return(&returned.value)?;
            }
            Terminator::ReturnCleanup { returned, calls } => {
                self.return_cleanup(&returned.value, calls)?;
            }
            Terminator::InvokeNoNormal { call, .. } => {
                self.invoke_no_normal(call)?;
            }
            Terminator::Crash {
                cause: CrashCause::Trap,
                ..
            }
            | Terminator::EliminateEmpty { .. } => self.code.push(Instruction::Trap),
            _ => {
                return Err(format!(
                    "unsupported Alpha terminator in {:?}: {terminator:?}",
                    self.machine
                ));
            }
        }
        Ok(())
    }

    fn return_cleanup(
        &mut self,
        value: &Returned,
        calls: &[(target_vocabulary::CallSiteOwner, LegalizedScalarCall)],
    ) -> Result<(), String> {
        for (_, cleanup) in calls {
            self.call(cleanup, None, None)?;
        }
        self.emit_return(value)
    }

    fn invoke_no_normal(&mut self, call: &LegalizedScalarCall) -> Result<(), String> {
        self.call(call, None, None)?;
        self.code.push(Instruction::Trap);
        Ok(())
    }

    fn emit_return(&mut self, value: &Returned) -> Result<(), String> {
        match value {
            Returned::Value { value, .. } => {
                self.code.extend([
                    Instruction::Mov(RESULT, Value(*value)),
                    Instruction::LeaveFrame,
                    Instruction::Return,
                ]);
            }
            Returned::Unit => {
                self.code.extend([
                    Instruction::Imm(RESULT, 0),
                    Instruction::LeaveFrame,
                    Instruction::Return,
                ]);
            }
            Returned::Structural { source } => {
                self.emit_structural_return(source.place())?;
            }
            Returned::StructuralParameter { place } | Returned::SharedDescriptor { place } => {
                self.emit_structural_return(*place)?;
            }
        }
        Ok(())
    }

    fn emit_structural_return(&mut self, place: PlaceId) -> Result<(), String> {
        match self.result_passing {
            AlphaResultPassing::NoneOrZeroSized => {
                self.code.extend([
                    Instruction::Imm(RESULT, 0),
                    Instruction::LeaveFrame,
                    Instruction::Return,
                ]);
            }
            AlphaResultPassing::DirectWord { byte_size } => {
                self.local_address(place)?;
                self.load_packed_bytes_to(RESULT, byte_size)?;
                self.code
                    .extend([Instruction::LeaveFrame, Instruction::Return]);
            }
            AlphaResultPassing::IndirectSret { byte_size } => {
                let sret_word = self
                    .sret_slot
                    .ok_or("missing Alpha sret slot for indirect structural return")?;
                self.local_address(place)?;
                self.code.extend([
                    Instruction::Mov(TEMP2, SCRATCH),
                    Instruction::LocalAddress(sret_word),
                    Instruction::Load(TEMP1, SCRATCH),
                ]);
                self.emit_copy_ptr_bytes(byte_size);
                self.code.extend([
                    Instruction::Imm(RESULT, 0),
                    Instruction::LeaveFrame,
                    Instruction::Return,
                ]);
            }
        }
        Ok(())
    }

    // Loads `byte_size` (0..=8) little-endian bytes from the address in `SCRATCH`
    // into `destination`, zero-extending the upper bits without reading past
    // `SCRATCH + byte_size`.
    fn load_packed_bytes_to(
        &mut self,
        destination: Register,
        byte_size: u32,
    ) -> Result<(), String> {
        match byte_size {
            0 => {
                self.code.push(Instruction::Imm(destination, 0));
            }
            1 => {
                self.code.push(Instruction::LoadByte(destination, SCRATCH));
            }
            8 => {
                self.code.push(Instruction::Load(destination, SCRATCH));
            }
            2..=7 => {
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::LoadByte(destination, TEMP1),
                    Instruction::Imm(TEMP2, 1),
                ]);
                for byte in 1..byte_size {
                    self.code.extend([
                        Instruction::Add(TEMP1, TEMP2),
                        Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                        Instruction::Imm(TEMP3, 1u64 << (byte * 8)),
                        Instruction::Mul(RIGHT_SCRATCH, TEMP3),
                        Instruction::Add(destination, RIGHT_SCRATCH),
                    ]);
                }
            }
            _ => {
                return Err(format!(
                    "Alpha direct word load supports 0..=8 bytes, got {byte_size}"
                ));
            }
        }
        Ok(())
    }

    fn raw_local_slot_address(&mut self, place: PlaceId) -> Result<(), String> {
        let index = self
            .locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.locals[pos].1)
            .map_err(|_| format!("unknown Alpha primitive local {place:?}"))?;
        self.code.push(Instruction::LocalAddress(index));
        Ok(())
    }

    fn local_address(&mut self, place: PlaceId) -> Result<(), String> {
        self.raw_local_slot_address(place)?;
        if self.param_pointers.binary_search(&place).is_ok() {
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
        }
        Ok(())
    }

    fn place_type(&self, place: PlaceId) -> Result<StructuralTypeId, String> {
        self.place_types
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.place_types[pos].1)
            .map_err(|_| format!("unknown Alpha structural place type {place:?}"))
    }

    fn resolve_local_path(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<ProjectedPath, String> {
        let root_type = self.place_type(place)?;
        self.local_address(place)?;
        self.resolve_path_from_address(root_type, path, indices)
    }

    fn resolve_path_from_address(
        &mut self,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<ProjectedPath, String> {
        let Some(resolver) = self.resolver.as_ref() else {
            return Err("missing structural contract for Alpha local path projection".into());
        };
        let mut current_type: Option<StructuralTypeId> = Some(root_type);
        let mut leaf_scalar: Option<ClosedScalarType> = None;
        let mut leaf_byte_carrier: Option<ByteSequenceCarrier> =
            resolver.declaration(root_type).ok().and_then(|decl| {
                let StructuralTypeShape::ByteSequence(carrier) = decl.shape else {
                    return None;
                };
                Some(carrier)
            });
        let mut leaf_byte_size = if resolver.declaration(root_type).ok().is_some_and(|decl| {
            matches!(
                decl.shape,
                StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
            )
        }) {
            16
        } else {
            resolver
                .shape(root_type)
                .map_err(|err| format!("invalid Alpha root shape for {root_type:?}: {err:?}"))?
                .byte_size
        };
        let mut pending_static: u32 = 0;
        let mut total_static: u32 = 0;
        let mut has_dynamic = false;
        let mut active_case: Option<StructuralCaseId> = None;
        let mut runtime_cursor = 0usize;

        for segment in path {
            let ty = current_type.ok_or("Alpha path continues past a scalar leaf")?;
            match segment {
                StructuralPathSegment::Case(case_id) => {
                    let decl = resolver
                        .declaration(ty)
                        .map_err(|err| format!("unknown Alpha sum type {ty:?}: {err:?}"))?;
                    if decl.shape.sum_members().is_none() {
                        return Err(format!("Alpha Case segment on non-sum type {ty:?}"));
                    }
                    active_case = Some(*case_id);
                }
                StructuralPathSegment::Field(identity) => {
                    let decl = resolver
                        .declaration(ty)
                        .map_err(|err| format!("unknown Alpha container type {ty:?}: {err:?}"))?;
                    let resolved = if decl.shape.sum_members().is_some() {
                        let case = active_case.take();
                        resolve_sum_field(resolver, ty, case, |f| f.identity == *identity)?
                    } else {
                        if active_case.is_some() {
                            return Err("Alpha Case segment followed by non-sum field".into());
                        }
                        resolve_record_field(resolver, ty, |f| f.identity == *identity)?
                    };
                    pending_static = pending_static
                        .checked_add(resolved.offset)
                        .ok_or("Alpha projected path static offset overflow")?;
                    total_static = total_static
                        .checked_add(resolved.offset)
                        .ok_or("Alpha projected path total offset overflow")?;
                    current_type = resolved.structural_type;
                    leaf_scalar = resolved.scalar_type;
                    leaf_byte_carrier = resolved.byte_carrier;
                    leaf_byte_size = resolved.byte_size;
                }
                StructuralPathSegment::FixedIndex(ordinal) => {
                    if active_case.is_some() {
                        return Err("Alpha Case segment followed by FixedIndex".into());
                    }
                    let decl = resolver
                        .declaration(ty)
                        .map_err(|err| format!("unknown Alpha array type {ty:?}: {err:?}"))?;
                    let (element, is_view) = match decl.shape {
                        StructuralTypeShape::FixedArray { element, length } => {
                            let extent = length
                                .literal()
                                .ok_or("unclosed Alpha fixed array extent in path")?;
                            if *ordinal >= extent {
                                return Err("Alpha FixedIndex out of bounds".into());
                            }
                            (element, false)
                        }
                        StructuralTypeShape::ElementView { element, .. } => (element, true),
                        _ => {
                            return Err(format!("Alpha FixedIndex on non-array type {ty:?}"));
                        }
                    };
                    let elem_shape = resolver
                        .shape(element)
                        .map_err(|err| format!("invalid Alpha array element shape: {err:?}"))?;
                    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
                        elem_shape.byte_size,
                        u32::from(elem_shape.alignment),
                    )
                    .ok_or("Alpha array stride overflow")?;
                    let delta = u32::try_from(*ordinal)
                        .ok()
                        .and_then(|idx| idx.checked_mul(stride))
                        .ok_or("Alpha FixedIndex byte offset overflow")?;
                    if is_view {
                        if pending_static != 0 {
                            self.code.extend([
                                Instruction::Imm(RIGHT_SCRATCH, u64::from(pending_static)),
                                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                            ]);
                        }
                        self.code.push(Instruction::Load(SCRATCH, SCRATCH));
                        has_dynamic = true;
                        pending_static = delta;
                    } else {
                        pending_static = pending_static
                            .checked_add(delta)
                            .ok_or("Alpha projected path static offset overflow")?;
                        total_static = total_static
                            .checked_add(delta)
                            .ok_or("Alpha projected path total offset overflow")?;
                    }
                    current_type = Some(element);
                    leaf_scalar = resolver.declaration(element).ok().and_then(|elem_decl| {
                        let StructuralTypeShape::PrimitiveScalar(scalar) = elem_decl.shape else {
                            return None;
                        };
                        ClosedScalarType::try_from(scalar).ok()
                    });
                    leaf_byte_carrier = resolver.declaration(element).ok().and_then(|elem_decl| {
                        let StructuralTypeShape::ByteSequence(carrier) = elem_decl.shape else {
                            return None;
                        };
                        Some(carrier)
                    });
                    leaf_byte_size = elem_shape.byte_size;
                }
                StructuralPathSegment::RuntimeIndex { index, .. } => {
                    if active_case.is_some() {
                        return Err("Alpha Case segment followed by RuntimeIndex".into());
                    }
                    let Some(runtime) = indices.get(runtime_cursor) else {
                        return Err("Alpha RuntimeIndex missing legalized index operand".into());
                    };
                    runtime_cursor += 1;
                    if runtime.operand.value != *index {
                        return Err("Alpha RuntimeIndex operand mismatch".into());
                    }
                    let decl = resolver
                        .declaration(ty)
                        .map_err(|err| format!("unknown Alpha array type {ty:?}: {err:?}"))?;
                    let (element, is_view) = match decl.shape {
                        StructuralTypeShape::FixedArray { element, .. } => (element, false),
                        StructuralTypeShape::ElementView { element, .. } => (element, true),
                        _ => {
                            return Err(format!("Alpha RuntimeIndex on non-array type {ty:?}"));
                        }
                    };
                    let elem_shape = resolver
                        .shape(element)
                        .map_err(|err| format!("invalid Alpha array element shape: {err:?}"))?;
                    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
                        elem_shape.byte_size,
                        u32::from(elem_shape.alignment),
                    )
                    .ok_or("Alpha array stride overflow")?;
                    if runtime.stride != stride {
                        return Err("Alpha RuntimeIndex stride mismatch".into());
                    }
                    if pending_static != 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, u64::from(pending_static)),
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                        ]);
                        pending_static = 0;
                    }
                    if is_view {
                        self.code.push(Instruction::Load(SCRATCH, SCRATCH));
                    }
                    self.code
                        .push(Instruction::Mov(RIGHT_SCRATCH, Value(*index)));
                    if runtime.stride != 1 {
                        self.code.extend([
                            Instruction::Imm(AUXILIARY, u64::from(runtime.stride)),
                            Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
                        ]);
                    }
                    self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
                    has_dynamic = true;
                    current_type = Some(element);
                    leaf_scalar = resolver.declaration(element).ok().and_then(|elem_decl| {
                        let StructuralTypeShape::PrimitiveScalar(scalar) = elem_decl.shape else {
                            return None;
                        };
                        ClosedScalarType::try_from(scalar).ok()
                    });
                    leaf_byte_carrier = resolver.declaration(element).ok().and_then(|elem_decl| {
                        let StructuralTypeShape::ByteSequence(carrier) = elem_decl.shape else {
                            return None;
                        };
                        Some(carrier)
                    });
                    leaf_byte_size = elem_shape.byte_size;
                }
                StructuralPathSegment::Referent => {
                    if active_case.is_some() {
                        return Err("Alpha Case segment followed by Referent".into());
                    }
                    let decl = resolver
                        .declaration(ty)
                        .map_err(|err| format!("unknown Alpha reference type {ty:?}: {err:?}"))?;
                    let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                        return Err(format!("Alpha Referent on non-reference type {ty:?}"));
                    };
                    if pending_static != 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, u64::from(pending_static)),
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                        ]);
                        pending_static = 0;
                    }
                    self.code.push(Instruction::Load(SCRATCH, SCRATCH));
                    has_dynamic = true;
                    current_type = Some(referent);
                    leaf_scalar = None;
                    leaf_byte_carrier = resolver.declaration(referent).ok().and_then(|ref_decl| {
                        let StructuralTypeShape::ByteSequence(carrier) = ref_decl.shape else {
                            return None;
                        };
                        Some(carrier)
                    });
                    leaf_byte_size = if resolver.declaration(referent).ok().is_some_and(|decl| {
                        matches!(
                            decl.shape,
                            StructuralTypeShape::ElementView { .. }
                                | StructuralTypeShape::ByteSequence(
                                    ByteSequenceCarrier::BorrowedView { .. }
                                )
                        )
                    }) {
                        16
                    } else {
                        resolver
                            .shape(referent)
                            .map_err(|err| format!("invalid Alpha referent shape: {err:?}"))?
                            .byte_size
                    };
                }
                other => {
                    return Err(format!("unsupported Alpha path segment {other:?}"));
                }
            }
        }
        if active_case.is_some() {
            return Err("Alpha trailing Case segment without Field".into());
        }
        if runtime_cursor != indices.len() {
            return Err("Alpha unused runtime index operand in projected path".into());
        }
        if pending_static != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(pending_static)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        if leaf_scalar.is_none()
            && let Some(ty) = current_type
            && let Ok(decl) = resolver.declaration(ty)
        {
            let scalar = match decl.shape {
                StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
                StructuralTypeShape::AtomicCell(cell) => Some(cell.scalar_type()),
                _ => None,
            };
            if let Some(scalar) = scalar
                && let Ok(closed) = ClosedScalarType::try_from(scalar)
            {
                leaf_scalar = Some(closed);
            }
        }
        Ok(ProjectedPath {
            leaf_type: current_type,
            leaf_scalar,
            leaf_byte_carrier,
            leaf_byte_size,
            static_offset: (!has_dynamic).then_some(total_static),
        })
    }

    fn read_local_projected_scalar(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        storage_scalar: semantic_vocabulary::ScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        if self.resolver.is_none() {
            return self.read_local_scalar_array(place, path, indices, destination);
        }
        let projected = self.resolve_local_path(place, path, indices)?;
        let closed = projected
            .leaf_scalar
            .ok_or_else(|| format!("Alpha projected scalar read landed on non-scalar {place:?}"))?;
        if closed.as_checking() != storage_scalar {
            return Err("Alpha projected scalar read storage type mismatch".into());
        }
        let width = u8::try_from(projected.leaf_byte_size)
            .ok()
            .filter(|w| matches!(w, 1 | 2 | 4 | 8))
            .ok_or("unsupported Alpha projected scalar read width")?;
        self.load_le_bytes(destination, width, closed)
    }

    fn store_local_projected_scalar(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        value: ValueId,
        byte_offset: u32,
        byte_size: u8,
    ) -> Result<(), String> {
        if self.resolver.is_none() {
            return self.store_local_scalar_array(
                place,
                path,
                indices,
                value,
                byte_offset,
                byte_size,
            );
        }
        let projected = self.resolve_local_path(place, path, indices)?;
        if projected.leaf_scalar.is_none()
            || projected.leaf_byte_size != u32::from(byte_size)
            || !matches!(byte_size, 1 | 2 | 4 | 8)
        {
            return Err("Alpha projected scalar store geometry mismatch".into());
        }
        if let Some(static_offset) = projected.static_offset
            && static_offset != byte_offset
        {
            return Err("Alpha projected scalar store offset mismatch".into());
        }
        self.store_le_bytes(Value(value), byte_size)
    }

    fn array_storage(&self, place: PlaceId) -> Result<ScalarArrayStorage, String> {
        self.array_locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.array_locals[pos].1)
            .map_err(|_| format!("unsupported Alpha non-local scalar array {place:?}"))
    }

    fn establish_scalar_array(
        &mut self,
        place: PlaceId,
        elements: &[ValueId],
        storage: ScalarArrayStorage,
    ) -> Result<(), String> {
        for (ordinal, &element) in elements.iter().enumerate() {
            let (offset, width) = storage
                .element_offset(ordinal)
                .ok_or("Alpha scalar array initializer element out of bounds")?;
            self.local_address(place)?;
            if offset != 0 {
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            self.store_le_bytes(Value(element), width)?;
        }
        Ok(())
    }

    fn array_element_address(
        &mut self,
        place: PlaceId,
        storage: ScalarArrayStorage,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(u32, u8), String> {
        self.local_address(place)?;
        match path {
            [StructuralPathSegment::FixedIndex(ordinal)] if indices.is_empty() => {
                let ordinal = usize::try_from(*ordinal)
                    .map_err(|_| "Alpha array fixed index exceeds addressable range")?;
                let (offset, width) = storage
                    .element_offset(ordinal)
                    .ok_or("Alpha array fixed index out of bounds")?;
                if offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                Ok((offset, width))
            }
            [StructuralPathSegment::RuntimeIndex { index, .. }] => {
                let [runtime] = indices else {
                    return Err("Alpha runtime array access requires one index operand".into());
                };
                if runtime.operand.value != *index {
                    return Err("Alpha runtime array index operand mismatch".into());
                }
                let (_, width) = storage
                    .element_offset(0)
                    .ok_or("Alpha runtime array access on empty scalar array")?;
                if let Some(expected_stride) = storage.element_byte_offset(1) {
                    if runtime.stride != expected_stride {
                        return Err("Alpha runtime array stride mismatch".into());
                    }
                } else if runtime.stride < u32::from(width) {
                    return Err("Alpha runtime array stride narrower than element".into());
                }
                self.code
                    .push(Instruction::Mov(RIGHT_SCRATCH, Value(*index)));
                if runtime.stride != 1 {
                    self.code.extend([
                        Instruction::Imm(AUXILIARY, u64::from(runtime.stride)),
                        Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
                    ]);
                }
                self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
                Ok((0, width))
            }
            _ => Err(format!("unsupported Alpha array access path: {path:?}")),
        }
    }

    fn read_local_scalar_array(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        destination: ValueId,
    ) -> Result<(), String> {
        let storage = self.array_storage(place)?;
        let (_, width) = self.array_element_address(place, storage, path, indices)?;
        self.load_le_bytes(destination, width, storage.element())
    }

    fn store_local_scalar_array(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        value: ValueId,
        byte_offset: u32,
        byte_size: u8,
    ) -> Result<(), String> {
        let storage = self.array_storage(place)?;
        let (resolved_offset, resolved_width) =
            self.array_element_address(place, storage, path, indices)?;
        if resolved_offset != byte_offset || resolved_width != byte_size {
            return Err("Alpha scalar array store geometry mismatch".into());
        }
        self.store_le_bytes(Value(value), byte_size)
    }

    fn zero_local_words(&mut self, place: PlaceId, byte_size: u32) -> Result<(), String> {
        let words = usize::try_from(byte_size)
            .map_err(|_| "Alpha zeroed local exceeds frame geometry")?
            .div_ceil(WORD_BYTES as usize)
            .max(1);
        self.local_address(place)?;
        self.code.push(Instruction::Imm(RIGHT_SCRATCH, 0));
        if words <= 8 {
            for word in 0..words {
                if word > 0 {
                    self.code.push(Instruction::Add(SCRATCH, STRIDE));
                }
                self.code.push(Instruction::Store(SCRATCH, RIGHT_SCRATCH));
            }
        } else {
            let loop_label = self.label();
            let done = self.label();
            self.code.extend([
                Instruction::Imm(TEMP1, words as u64),
                Instruction::Imm(TEMP2, 1),
                Instruction::Label(loop_label),
                Instruction::JumpZero(TEMP1, done),
                Instruction::Store(SCRATCH, RIGHT_SCRATCH),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Sub(TEMP1, TEMP2),
                Instruction::Jump(loop_label),
                Instruction::Label(done),
            ]);
        }
        Ok(())
    }

    fn field_layout(
        &self,
        place: PlaceId,
        case: Option<StructuralCaseId>,
        field: StructuralFieldId,
    ) -> Result<FieldLayout, String> {
        self.record_fields
            .binary_search_by_key(&(place, case, field), |&(key, _)| key)
            .map(|pos| self.record_fields[pos].1)
            .map_err(|_| {
                format!("unsupported Alpha local structural field ({place:?}, {case:?}, {field:?})")
            })
    }

    fn sum_case_ordinal(&self, place: PlaceId, case: StructuralCaseId) -> Result<usize, String> {
        self.sum_cases
            .binary_search_by_key(&(place, case), |&(key, _)| key)
            .map(|pos| self.sum_cases[pos].1)
            .map_err(|_| format!("unknown Alpha local sum case ({place:?}, {case:?})"))
    }

    fn establish_fields(
        &mut self,
        place: PlaceId,
        case: Option<StructuralCaseId>,
        fields: &[RecordFieldInitializer],
    ) -> Result<(), String> {
        for init in fields {
            if matches!(init.value, RecordFieldValue::Uninitialized) {
                continue;
            }
            let layout = self.field_layout(place, case, init.field).or_else(|err| {
                if case.is_some() {
                    self.field_layout(place, None, init.field)
                } else {
                    Err(err)
                }
            })?;
            match &init.value {
                RecordFieldValue::Uninitialized => unreachable!(),
                RecordFieldValue::Scalar { value, .. }
                | RecordFieldValue::PendingScalar { value } => {
                    if layout.scalar_type.is_none() {
                        return Err(format!(
                            "Alpha scalar initializer for non-scalar field {:?}",
                            init.field
                        ));
                    }
                    let width = u8::try_from(layout.byte_size)
                        .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
                    self.local_address(place)?;
                    if layout.offset != 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.offset)),
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                        ]);
                    }
                    self.store_le_bytes(Value(*value), width)?;
                }
                RecordFieldValue::Structural(arg) => {
                    if !arg.path.is_empty() {
                        return Err(format!(
                            "unsupported Alpha projected structural field initializer {:?}",
                            init.field
                        ));
                    }
                    self.copy_local_bytes(place, layout.offset, arg.place, 0, layout.byte_size)?;
                }
            }
        }
        Ok(())
    }

    fn establish_case(
        &mut self,
        place: PlaceId,
        result_case: StructuralCaseId,
        fields: &[RecordFieldInitializer],
        layout: &ConventionalSumLayout,
    ) -> Result<(), String> {
        self.zero_local_words(place, layout.shape.byte_size)?;
        let ordinal = self.sum_case_ordinal(place, result_case)?;
        match layout.discriminant {
            SumDiscriminantEncoding::Tagged => {
                let selector = layout
                    .case_selector(ordinal)
                    .ok_or("Alpha sum case selector out of range")?;
                let tag_width = u8::try_from(layout.tag_shape.byte_size)
                    .map_err(|_| "Alpha sum tag width exceeds 8 bytes")?;
                if !matches!(tag_width, 1 | 2 | 4 | 8) {
                    return Err(format!("unsupported Alpha sum tag width {tag_width}"));
                }
                self.local_address(place)?;
                if layout.tag_byte_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.tag_byte_offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                self.code.push(Instruction::Imm(TEMP5, selector));
                self.store_le_bytes(TEMP5, tag_width)?;
            }
            SumDiscriminantEncoding::ZeroSentinel => {
                if ordinal > 1 {
                    return Err("Alpha ZeroSentinel sum case ordinal exceeds 1".into());
                }
            }
        }
        self.establish_fields(place, Some(result_case), fields)
    }

    fn case_membership(
        &mut self,
        place: PlaceId,
        case_tag: u64,
        tag_byte_offset: u32,
        tag_byte_size: u8,
        discriminant: SumDiscriminantEncoding,
        destination: ValueId,
    ) -> Result<(), String> {
        if !matches!(tag_byte_size, 1 | 2 | 4 | 8) {
            return Err(format!("unsupported Alpha sum tag width {tag_byte_size}"));
        }
        self.local_address(place)?;
        if tag_byte_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(tag_byte_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.load_le_bytes_to(TEMP5, tag_byte_size, false)?;
        match discriminant {
            SumDiscriminantEncoding::Tagged => {
                let matched = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Imm(RIGHT_SCRATCH, case_tag),
                    Instruction::JumpEqual(TEMP5, RIGHT_SCRATCH, matched),
                    Instruction::Jump(done),
                    Instruction::Label(matched),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            SumDiscriminantEncoding::ZeroSentinel => match case_tag {
                0 => {
                    let matched = self.label();
                    let done = self.label();
                    self.code.extend([
                        Instruction::Imm(SCRATCH, 0),
                        Instruction::JumpZero(TEMP5, matched),
                        Instruction::Jump(done),
                        Instruction::Label(matched),
                        Instruction::Imm(SCRATCH, 1),
                        Instruction::Label(done),
                        Instruction::Mov(Value(destination), SCRATCH),
                    ]);
                    Ok(())
                }
                1 => {
                    let not_matched = self.label();
                    let done = self.label();
                    self.code.extend([
                        Instruction::Imm(SCRATCH, 1),
                        Instruction::JumpZero(TEMP5, not_matched),
                        Instruction::Jump(done),
                        Instruction::Label(not_matched),
                        Instruction::Imm(SCRATCH, 0),
                        Instruction::Label(done),
                        Instruction::Mov(Value(destination), SCRATCH),
                    ]);
                    Ok(())
                }
                _ => Err("Alpha ZeroSentinel case_tag must be 0 or 1".into()),
            },
        }
    }

    fn structural_case_terminator(
        &mut self,
        place: PlaceId,
        byte_offset: u32,
        layout: &ConventionalSumLayout,
        cases: &[LegalizedStructuralCaseSuccessor],
    ) -> Result<(), String> {
        let mut branches = Vec::with_capacity(cases.len());
        for case in cases {
            let payloads = case
                .payloads
                .iter()
                .map(|payload| CasePayloadLoad {
                    field_byte_offset: payload.field_byte_offset,
                    destination: payload.parameter.value,
                    scalar_type: payload.parameter.scalar_type,
                })
                .collect();
            branches.push(CaseBranch {
                target: case.target,
                case_tag: case.case_tag,
                payloads,
                structural_bindings: &case.structural_bindings,
                cleanup_calls: &case.cleanup_calls,
            });
        }
        self.emit_case_dispatch(place, byte_offset, layout, &branches)
    }

    fn emit_case_dispatch(
        &mut self,
        place: PlaceId,
        byte_offset: u32,
        layout: &ConventionalSumLayout,
        branches: &[CaseBranch<'_>],
    ) -> Result<(), String> {
        let tag_width = u8::try_from(layout.tag_shape.byte_size)
            .map_err(|_| "Alpha sum tag width exceeds 8 bytes")?;
        if !matches!(tag_width, 1 | 2 | 4 | 8) {
            return Err(format!("unsupported Alpha sum tag width {tag_width}"));
        }
        let tag_offset = byte_offset
            .checked_add(layout.tag_byte_offset)
            .ok_or("Alpha sum tag offset overflow")?;
        self.local_address(place)?;
        if tag_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(tag_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.load_le_bytes_to(TEMP6, tag_width, false)?;
        let arm_labels: Vec<Label> = (0..branches.len()).map(|_| self.label()).collect();
        for (case, &arm_label) in branches.iter().zip(&arm_labels) {
            match layout.discriminant {
                SumDiscriminantEncoding::Tagged => {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, case.case_tag),
                        Instruction::JumpEqual(TEMP6, RIGHT_SCRATCH, arm_label),
                    ]);
                }
                SumDiscriminantEncoding::ZeroSentinel => match case.case_tag {
                    0 => {
                        self.code.push(Instruction::JumpZero(TEMP6, arm_label));
                    }
                    1 => {
                        let skip = self.label();
                        self.code.extend([
                            Instruction::JumpZero(TEMP6, skip),
                            Instruction::Jump(arm_label),
                            Instruction::Label(skip),
                        ]);
                    }
                    _ => return Err("Alpha ZeroSentinel case_tag must be 0 or 1".into()),
                },
            }
        }
        self.code.push(Instruction::Trap);
        for (case, arm_label) in branches.iter().zip(arm_labels) {
            if case.payloads.len() > 256 - usize::from(FIRST_STAGING) {
                return Err("Alpha staging register bank exhausted".into());
            }
            self.code.push(Instruction::Label(arm_label));
            for (_, cleanup) in case.cleanup_calls {
                self.call(cleanup, None, None)?;
            }
            let mut writes = Vec::with_capacity(case.payloads.len());
            for (index, payload) in case.payloads.iter().enumerate() {
                let shape = calling_conventions::terminal_layout::scalar_shape(
                    payload.scalar_type.as_checking(),
                )
                .map_err(|err| format!("invalid Alpha case payload scalar shape: {err:?}"))?;
                let width = u8::try_from(shape.byte_size)
                    .map_err(|_| "Alpha case payload exceeds 8 bytes")?;
                let signed = matches!(
                    payload.scalar_type,
                    ClosedScalarType::Integer(integer)
                        if integer.as_checking().sign() == IntegerSign::Signed
                );
                self.local_address(place)?;
                if payload.field_byte_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(payload.field_byte_offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                let staging = Fixed(FIRST_STAGING + index as u8);
                self.load_le_bytes_to(staging, width, signed)?;
                writes.push(Instruction::Mov(Value(payload.destination), staging));
            }
            if !case.structural_bindings.is_empty() {
                self.emit_structural_bindings(case.structural_bindings, case.payloads.len() as u8)?;
            }
            self.code.extend(writes);
            self.code
                .push(Instruction::Jump(Label::Block(self.machine, case.target)));
        }
        Ok(())
    }

    fn read_local_field(
        &mut self,
        place: PlaceId,
        case: Option<StructuralCaseId>,
        field: StructuralFieldId,
        destination: ValueId,
    ) -> Result<(), String> {
        let layout = self.field_layout(place, case, field)?;
        let Some(scalar_type) = layout.scalar_type else {
            return Err(format!("Alpha scalar read on non-scalar field {field:?}"));
        };
        let width = u8::try_from(layout.byte_size)
            .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
        self.local_address(place)?;
        if layout.offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.load_le_bytes(destination, width, scalar_type)
    }

    fn store_local_field(
        &mut self,
        place: PlaceId,
        field: StructuralFieldId,
        value: ValueId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let layout = self.field_layout(place, None, field)?;
        if layout.scalar_type.is_none()
            || layout.offset != byte_offset
            || layout.byte_size != byte_size
        {
            return Err("Alpha local record field store geometry mismatch".into());
        }
        let width = u8::try_from(layout.byte_size)
            .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
        self.local_address(place)?;
        if layout.offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.store_le_bytes(Value(value), width)
    }

    fn store_local_structural_field(
        &mut self,
        destination: PlaceId,
        field: Option<StructuralFieldId>,
        value: PlaceId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        match field {
            None => {
                if byte_offset != 0 {
                    return Err("Alpha whole-local structural store requires zero offset".into());
                }
                self.copy_local_bytes(destination, 0, value, 0, byte_size)
            }
            Some(field_id) => {
                let layout = self.field_layout(destination, None, field_id)?;
                if layout.offset != byte_offset || layout.byte_size != byte_size {
                    return Err("Alpha local structural field store geometry mismatch".into());
                }
                self.copy_local_bytes(destination, byte_offset, value, 0, byte_size)
            }
        }
    }

    fn read_projected_field(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        case: Option<StructuralCaseId>,
        field: StructuralFieldId,
        destination: ValueId,
    ) -> Result<(), String> {
        let projected = self.resolve_local_path(place, path, &[])?;
        let container_type = projected
            .leaf_type
            .ok_or("Alpha projected field read requires a structural container")?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected field read")?;
        let decl = resolver
            .declaration(container_type)
            .map_err(|err| format!("unknown Alpha container type {container_type:?}: {err:?}"))?;
        let resolved = if decl.shape.sum_members().is_some() {
            resolve_sum_field(resolver, container_type, case, |f| f.id == field)?
        } else {
            if case.is_some() {
                return Err("Alpha case-qualified field read on non-sum container".into());
            }
            resolve_record_field(resolver, container_type, |f| f.id == field)?
        };
        let Some(scalar_type) = resolved.scalar_type else {
            return Err(format!("Alpha scalar read on non-scalar field {field:?}"));
        };
        let width = u8::try_from(resolved.byte_size)
            .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
        if resolved.offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(resolved.offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.load_le_bytes(destination, width, scalar_type)
    }

    #[allow(clippy::too_many_arguments)]
    fn store_projected_field(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        field: StructuralFieldId,
        value: ValueId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let projected = self.resolve_local_path(place, path, indices)?;
        let container_type = projected
            .leaf_type
            .ok_or("Alpha projected field store requires a structural container")?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected field store")?;
        let resolved = resolve_record_field(resolver, container_type, |f| f.id == field)?;
        if resolved.scalar_type.is_none() || resolved.byte_size != byte_size {
            return Err("Alpha projected field store geometry mismatch".into());
        }
        if let Some(static_offset) = projected.static_offset
            && static_offset.checked_add(resolved.offset) != Some(byte_offset)
        {
            return Err("Alpha projected field store offset mismatch".into());
        }
        let width = u8::try_from(resolved.byte_size)
            .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
        if resolved.offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(resolved.offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.store_le_bytes(Value(value), width)
    }

    fn copy_projected_leaf(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let projected = self.resolve_local_path(source, path, indices)?;
        if projected.leaf_byte_size != byte_size {
            return Err("Alpha projected leaf copy size mismatch".into());
        }
        if let Some(static_offset) = projected.static_offset
            && static_offset != byte_offset
        {
            return Err("Alpha projected leaf copy offset mismatch".into());
        }
        if byte_size == 0 {
            return Ok(());
        }
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.local_address(destination)?;
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.emit_copy_ptr_bytes(byte_size);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn store_projected_structural_field(
        &mut self,
        destination: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        field: Option<StructuralFieldId>,
        value: PlaceId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let projected = self.resolve_local_path(destination, path, indices)?;
        if let Some(field_id) = field {
            let container_type = projected
                .leaf_type
                .ok_or("Alpha projected structural field store requires a container")?;
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha projected structural store")?;
            let resolved = resolve_record_field(resolver, container_type, |f| f.id == field_id)?;
            if resolved.byte_size != byte_size {
                return Err("Alpha projected structural field store size mismatch".into());
            }
            if let Some(static_offset) = projected.static_offset
                && static_offset.checked_add(resolved.offset) != Some(byte_offset)
            {
                return Err("Alpha projected structural field store offset mismatch".into());
            }
            if resolved.offset != 0 {
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(resolved.offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
        } else {
            if projected.leaf_byte_size != byte_size {
                return Err("Alpha projected structural store size mismatch".into());
            }
            if let Some(static_offset) = projected.static_offset
                && static_offset != byte_offset
            {
                return Err("Alpha projected structural store offset mismatch".into());
            }
        }
        if byte_size == 0 {
            return Ok(());
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(value)?;
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.emit_copy_ptr_bytes(byte_size);
        Ok(())
    }

    fn copy_local_bytes(
        &mut self,
        dst_place: PlaceId,
        dst_offset: u32,
        src_place: PlaceId,
        src_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        if byte_size == 0 {
            return Ok(());
        }
        self.local_address(dst_place)?;
        if dst_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(dst_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(src_place)?;
        if src_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(src_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.emit_copy_ptr_bytes(byte_size);
        Ok(())
    }

    fn emit_copy_ptr_bytes(&mut self, byte_size: u32) {
        let full_words = byte_size / WORD_BYTES as u32;
        let tail_bytes = byte_size % WORD_BYTES as u32;
        if full_words > 0 {
            if full_words <= 4 {
                for word in 0..full_words {
                    if word > 0 {
                        self.code.extend([
                            Instruction::Add(TEMP1, STRIDE),
                            Instruction::Add(TEMP2, STRIDE),
                        ]);
                    }
                    self.code.extend([
                        Instruction::Load(RIGHT_SCRATCH, TEMP2),
                        Instruction::Store(TEMP1, RIGHT_SCRATCH),
                    ]);
                }
                if tail_bytes > 0 {
                    self.code.extend([
                        Instruction::Add(TEMP1, STRIDE),
                        Instruction::Add(TEMP2, STRIDE),
                    ]);
                }
            } else {
                let loop_label = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP3, u64::from(full_words)),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Label(loop_label),
                    Instruction::JumpZero(TEMP3, done),
                    Instruction::Load(RIGHT_SCRATCH, TEMP2),
                    Instruction::Store(TEMP1, RIGHT_SCRATCH),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Add(TEMP2, STRIDE),
                    Instruction::Sub(TEMP3, TEMP4),
                    Instruction::Jump(loop_label),
                    Instruction::Label(done),
                ]);
            }
        }
        if tail_bytes > 0 {
            if tail_bytes > 1 {
                self.code.push(Instruction::Imm(AUXILIARY, 1));
            }
            for byte in 0..tail_bytes {
                if byte > 0 {
                    self.code.extend([
                        Instruction::Add(TEMP1, AUXILIARY),
                        Instruction::Add(TEMP2, AUXILIARY),
                    ]);
                }
                self.code.extend([
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP2),
                    Instruction::StoreByte(TEMP1, RIGHT_SCRATCH),
                ]);
            }
        }
    }

    fn byte_sequence_kind(&self, place: PlaceId) -> Result<LocalByteSequence, String> {
        self.byte_locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.byte_locals[pos].1)
            .map_err(|_| format!("unsupported Alpha non-local byte sequence {place:?}"))
    }

    fn establish_byte_sequence_literal(
        &mut self,
        place: PlaceId,
        bytes: &[u8],
    ) -> Result<(), String> {
        self.local_address(place)?;
        self.code.extend([
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
            Instruction::Add(TEMP1, STRIDE),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Imm(RIGHT_SCRATCH, bytes.len() as u64),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
        ]);
        if bytes.is_empty() {
            return Ok(());
        }
        self.code.push(Instruction::Add(SCRATCH, STRIDE));
        let mut offset = 0usize;
        while offset + 8 <= bytes.len() {
            let mut chunk = [0u8; 8];
            chunk.copy_from_slice(&bytes[offset..offset + 8]);
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from_le_bytes(chunk)),
                Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            ]);
            offset += 8;
            if offset < bytes.len() {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
        }
        let tail = &bytes[offset..];
        if !tail.is_empty() {
            if tail.len() > 1 {
                self.code.push(Instruction::Imm(AUXILIARY, 1));
            }
            for (index, &byte) in tail.iter().enumerate() {
                if index > 0 {
                    self.code.push(Instruction::Add(SCRATCH, AUXILIARY));
                }
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(byte)),
                    Instruction::StoreByte(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
        }
        Ok(())
    }

    fn byte_sequence_backing_ptr(
        &mut self,
        place: PlaceId,
        target: Register,
    ) -> Result<LocalByteSequence, String> {
        let kind = self.byte_sequence_kind(place)?;
        self.local_address(place)?;
        match kind {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
                if target != SCRATCH {
                    self.code.push(Instruction::Mov(target, SCRATCH));
                }
            }
            LocalByteSequence::ViewSlot { .. } => {
                self.code.push(Instruction::Load(target, SCRATCH));
            }
        }
        Ok(kind)
    }

    fn whole_byte_operand(operand: &ByteSequenceOperand) -> Result<(PlaceId, ValueId), String> {
        match operand {
            ByteSequenceOperand::Whole { source, length } if source.path.is_empty() => {
                Ok((source.place, *length))
            }
            _ => Err(format!(
                "unsupported Alpha projected byte sequence operand {operand:?}"
            )),
        }
    }

    fn hosted_write_byte_i32(&mut self, has_result: bool, source: ValueId) -> Result<(), String> {
        if has_result {
            return Err("Alpha HostedWriteByteI32 must not produce a result".into());
        }
        let source_type = self
            .value_types
            .binary_search_by_key(&source, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1);
        if !matches!(
            source_type,
            Some(ClosedScalarType::Integer(integer))
                if integer.bits() == 32 && integer.sign() == IntegerSign::Signed
        ) {
            return Err(format!(
                "Alpha HostedWriteByteI32 expects an i32 source, found {source_type:?}"
            ));
        }
        self.code.push(Instruction::Write(Value(source)));
        Ok(())
    }

    fn byte_sequence_length(
        &mut self,
        place: PlaceId,
        length_byte_offset: u32,
        destination: ValueId,
    ) -> Result<(), String> {
        match self.byte_sequence_kind(place)? {
            LocalByteSequence::BoundedOwned { .. } => {
                if length_byte_offset != 0 {
                    return Err("Alpha bounded byte sequence length offset mismatch".into());
                }
                self.local_address(place)?;
                self.code
                    .push(Instruction::Load(Value(destination), SCRATCH));
                Ok(())
            }
            LocalByteSequence::ViewSlot { .. } => {
                if length_byte_offset != 8 {
                    return Err("Alpha byte view length offset mismatch".into());
                }
                self.local_address(place)?;
                self.code.extend([
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Load(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
        }
    }

    fn byte_sequence_read(
        &mut self,
        place: PlaceId,
        index: ValueId,
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let width = byte_sequence_access_width(scalar_type)?;
        self.byte_sequence_backing_ptr(place, SCRATCH)?;
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.load_le_bytes(destination, width, scalar_type)
    }

    fn byte_sequence_write(
        &mut self,
        place: PlaceId,
        index: ValueId,
        value: ValueId,
    ) -> Result<(), String> {
        let kind = self.byte_sequence_kind(place)?;
        if !matches!(
            kind,
            LocalByteSequence::BoundedOwned { .. } | LocalByteSequence::ViewSlot { writable: true }
        ) {
            return Err("Alpha cannot write to an immutable byte sequence".into());
        }
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1)
            .ok_or_else(|| format!("missing Alpha byte sequence write value type {value:?}"))?;
        let width = byte_sequence_access_width(value_type)?;
        self.byte_sequence_backing_ptr(place, SCRATCH)?;
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.store_le_bytes(Value(value), width)
    }

    fn emit_runtime_byte_copy_loop(&mut self, count: ValueId) {
        let loop_label = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Mov(TEMP3, Value(count)),
            Instruction::Imm(TEMP4, 1),
            Instruction::Label(loop_label),
            Instruction::JumpZero(TEMP3, done),
            Instruction::LoadByte(RIGHT_SCRATCH, TEMP2),
            Instruction::StoreByte(TEMP1, RIGHT_SCRATCH),
            Instruction::Add(TEMP1, TEMP4),
            Instruction::Add(TEMP2, TEMP4),
            Instruction::Sub(TEMP3, TEMP4),
            Instruction::Jump(loop_label),
            Instruction::Label(done),
        ]);
    }

    fn byte_sequence_store(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        length: ValueId,
    ) -> Result<(), String> {
        let LocalByteSequence::BoundedOwned { .. } = self.byte_sequence_kind(destination)? else {
            return Err(
                "Alpha ByteSequenceStore requires a local bounded owned destination".into(),
            );
        };
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, Value(length)),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
        ]);
        self.byte_sequence_backing_ptr(source, TEMP2)?;
        self.emit_runtime_byte_copy_loop(length);
        Ok(())
    }

    fn resolve_byte_field(
        &mut self,
        argument: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<LocalByteSequence, String> {
        if argument.path.is_empty() && indices.is_empty() && field.is_none() {
            let kind = self.byte_sequence_kind(argument.place)?;
            self.local_address(argument.place)?;
            return Ok(kind);
        }
        let (container_type, projected_carrier) =
            if !argument.path.is_empty() || !indices.is_empty() {
                let projected = self.resolve_local_path(argument.place, &argument.path, indices)?;
                (projected.leaf_type, projected.leaf_byte_carrier)
            } else {
                self.local_address(argument.place)?;
                (Some(self.place_type(argument.place)?), None)
            };
        let carrier = if let Some(field_id) = field {
            let container_type = container_type
                .ok_or("Alpha byte field projection landed on non-structural value")?;
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha byte field operation")?;
            let decl = resolver.declaration(container_type).map_err(|err| {
                format!("unknown Alpha byte container {container_type:?}: {err:?}")
            })?;
            let resolved = if decl.shape.sum_members().is_some() {
                resolve_sum_field(resolver, container_type, None, |f| f.id == field_id)?
            } else {
                resolve_record_field(resolver, container_type, |f| f.id == field_id)?
            };
            if resolved.offset != 0 {
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(resolved.offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            if let Some(carrier) = resolved.byte_carrier {
                carrier
            } else if let Some(leaf_type) = resolved.structural_type {
                let leaf_decl = resolver.declaration(leaf_type).map_err(|err| {
                    format!("unknown Alpha byte field type {leaf_type:?}: {err:?}")
                })?;
                let StructuralTypeShape::ByteSequence(carrier) = leaf_decl.shape else {
                    return Err(format!(
                        "Alpha expected byte sequence field type, got {leaf_type:?}"
                    ));
                };
                carrier
            } else {
                return Err("Alpha byte field is not a structural byte sequence".into());
            }
        } else if let Some(carrier) = projected_carrier {
            carrier
        } else if let Some(leaf_type) = container_type {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha byte field operation")?;
            let leaf_decl = resolver
                .declaration(leaf_type)
                .map_err(|err| format!("unknown Alpha byte field type {leaf_type:?}: {err:?}"))?;
            let StructuralTypeShape::ByteSequence(carrier) = leaf_decl.shape else {
                return Err(format!(
                    "Alpha expected byte sequence field type, got {leaf_type:?}"
                ));
            };
            carrier
        } else {
            return Err("Alpha byte field projection landed on non-byte-sequence leaf".into());
        };
        match carrier {
            ByteSequenceCarrier::BoundedOwned { capacity } => {
                Ok(LocalByteSequence::BoundedOwned { capacity })
            }
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. } => {
                let effective = access.unwrap_or(argument.access);
                Ok(LocalByteSequence::ViewSlot {
                    writable: effective == StructuralAccess::MutableBorrow
                        && self
                            .readonly_param_places
                            .binary_search(&argument.place)
                            .is_err(),
                })
            }
        }
    }

    fn structural_byte_sequence_field_length(
        &mut self,
        source: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
        destination: ValueId,
    ) -> Result<(), String> {
        match self.resolve_byte_field(source, field, indices)? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code
                    .push(Instruction::Load(Value(destination), SCRATCH));
            }
            LocalByteSequence::ViewSlot { .. } => {
                self.code.extend([
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Load(Value(destination), SCRATCH),
                ]);
            }
        }
        Ok(())
    }

    fn structural_byte_sequence_field_read(
        &mut self,
        source: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
        index: ValueId,
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let width = byte_sequence_access_width(scalar_type)?;
        match self.resolve_byte_field(source, field, indices)? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
            LocalByteSequence::ViewSlot { .. } => {
                self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            }
        }
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.load_le_bytes(destination, width, scalar_type)
    }

    fn structural_byte_sequence_field_write(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
        index: ValueId,
        value: ValueId,
    ) -> Result<(), String> {
        if destination.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&destination.place)
                .is_ok()
        {
            return Err("Alpha cannot write to a shared byte sequence field".into());
        }
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1)
            .ok_or_else(|| format!("missing Alpha byte field write value type {value:?}"))?;
        let width = byte_sequence_access_width(value_type)?;
        match self.resolve_byte_field(destination, field, indices)? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
            LocalByteSequence::ViewSlot { writable: true } => {
                self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            }
            LocalByteSequence::ViewSlot { writable: false } => {
                return Err("Alpha cannot write to an immutable byte view field".into());
            }
        }
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.store_le_bytes(Value(value), width)
    }

    fn structural_byte_sequence_field_store(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        field: StructuralFieldId,
        source: PlaceId,
        length: ValueId,
    ) -> Result<(), String> {
        if destination.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&destination.place)
                .is_ok()
        {
            return Err("Alpha cannot store into a shared byte sequence field".into());
        }
        let LocalByteSequence::BoundedOwned { .. } =
            self.resolve_byte_field(destination, Some(field), &[])?
        else {
            return Err(
                "Alpha StructuralByteSequenceFieldStore requires a bounded owned field".into(),
            );
        };
        self.code.extend([
            Instruction::Store(SCRATCH, Value(length)),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
        ]);
        self.byte_sequence_backing_ptr(source, TEMP2)?;
        self.emit_runtime_byte_copy_loop(length);
        Ok(())
    }

    fn structural_byte_view_field_store(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
        source: PlaceId,
    ) -> Result<(), String> {
        if destination.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&destination.place)
                .is_ok()
        {
            return Err("Alpha cannot store into a shared byte view field".into());
        }
        let LocalByteSequence::ViewSlot {
            writable: dst_writable,
        } = self.resolve_byte_field(destination, field, indices)?
        else {
            return Err("Alpha StructuralByteViewFieldStore requires a byte view field".into());
        };
        let LocalByteSequence::ViewSlot {
            writable: src_writable,
        } = self.byte_sequence_kind(source)?
        else {
            return Err("Alpha StructuralByteViewFieldStore requires a byte view source".into());
        };
        if dst_writable && !src_writable {
            return Err("Alpha cannot store a shared byte view into a mutable view field".into());
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(source)?;
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.emit_copy_ptr_bytes(16);
        Ok(())
    }

    fn projected_byte_sequence_subslice(
        &mut self,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        start: ValueId,
        end: ValueId,
    ) -> Result<(), String> {
        let LocalByteSequence::ViewSlot {
            writable: dst_writable,
        } = self.byte_sequence_kind(destination)?
        else {
            return Err("Alpha ByteSequenceSubslice requires a local view slot".into());
        };
        if dst_writable
            && (source.access == StructuralAccess::SharedBorrow
                || self
                    .readonly_param_places
                    .binary_search(&source.place)
                    .is_ok())
        {
            return Err("Alpha cannot derive a mutable byte view from a shared borrow".into());
        }
        match self.resolve_byte_field(source, None, indices)? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Add(TEMP1, STRIDE),
                ]);
            }
            LocalByteSequence::ViewSlot { writable } => {
                if dst_writable && !writable {
                    return Err(
                        "Alpha cannot derive a mutable byte view from a shared view field".into(),
                    );
                }
                self.code.push(Instruction::Load(TEMP1, SCRATCH));
            }
        }
        self.code.extend([
            Instruction::Add(TEMP1, Value(start)),
            Instruction::Mov(TEMP2, Value(end)),
            Instruction::Sub(TEMP2, Value(start)),
        ]);
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        Ok(())
    }

    fn byte_sequence_subslice(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        start: ValueId,
        end: ValueId,
    ) -> Result<(), String> {
        let LocalByteSequence::ViewSlot {
            writable: dst_writable,
        } = self.byte_sequence_kind(destination)?
        else {
            return Err("Alpha ByteSequenceSubslice requires a local view slot".into());
        };
        let src_kind = self.byte_sequence_backing_ptr(source, TEMP1)?;
        if dst_writable && matches!(src_kind, LocalByteSequence::ViewSlot { writable: false }) {
            return Err("Alpha cannot derive a mutable byte view from a shared view".into());
        }
        self.code.extend([
            Instruction::Add(TEMP1, Value(start)),
            Instruction::Mov(TEMP2, Value(end)),
            Instruction::Sub(TEMP2, Value(start)),
        ]);
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        Ok(())
    }

    fn byte_sequence_concat(
        &mut self,
        destination: PlaceId,
        left: &ByteSequenceOperand,
        right: &ByteSequenceOperand,
    ) -> Result<(), String> {
        let LocalByteSequence::BoundedOwned { .. } = self.byte_sequence_kind(destination)? else {
            return Err(
                "Alpha EstablishByteSequenceConcatenation requires a local bounded owned destination"
                    .into(),
            );
        };
        let (left_place, left_len) = Self::whole_byte_operand(left)?;
        let (right_place, right_len) = Self::whole_byte_operand(right)?;
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Mov(RIGHT_SCRATCH, Value(left_len)),
            Instruction::Add(RIGHT_SCRATCH, Value(right_len)),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
        ]);
        self.byte_sequence_backing_ptr(left_place, TEMP2)?;
        self.emit_runtime_byte_copy_loop(left_len);
        self.byte_sequence_backing_ptr(right_place, TEMP2)?;
        self.emit_runtime_byte_copy_loop(right_len);
        Ok(())
    }

    fn byte_sequence_equal(
        &mut self,
        left: &ByteSequenceOperand,
        right: &ByteSequenceOperand,
        destination: ValueId,
    ) -> Result<(), String> {
        let (left_place, left_len) = Self::whole_byte_operand(left)?;
        let (right_place, right_len) = Self::whole_byte_operand(right)?;
        let same_len = self.label();
        let loop_label = self.label();
        let next_byte = self.label();
        let equal = self.label();
        let not_equal = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::JumpEqual(Value(left_len), Value(right_len), same_len),
            Instruction::Jump(not_equal),
            Instruction::Label(same_len),
        ]);
        self.byte_sequence_backing_ptr(left_place, TEMP1)?;
        self.byte_sequence_backing_ptr(right_place, TEMP2)?;
        self.code.extend([
            Instruction::Mov(TEMP3, Value(left_len)),
            Instruction::Imm(TEMP4, 1),
            Instruction::Label(loop_label),
            Instruction::JumpZero(TEMP3, equal),
            Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
            Instruction::LoadByte(AUXILIARY, TEMP2),
            Instruction::JumpEqual(RIGHT_SCRATCH, AUXILIARY, next_byte),
            Instruction::Jump(not_equal),
            Instruction::Label(next_byte),
            Instruction::Add(TEMP1, TEMP4),
            Instruction::Add(TEMP2, TEMP4),
            Instruction::Sub(TEMP3, TEMP4),
            Instruction::Jump(loop_label),
            Instruction::Label(equal),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Jump(done),
            Instruction::Label(not_equal),
            Instruction::Imm(SCRATCH, 0),
            Instruction::Label(done),
            Instruction::Mov(Value(destination), SCRATCH),
        ]);
        Ok(())
    }

    fn emit_byte_range_check(&mut self, reg: Register, lo: u64, hi_exclusive: u64, fail: Label) {
        let ok = self.label();
        self.code.extend([
            Instruction::Imm(AUXILIARY, lo),
            Instruction::JumpLess(reg, AUXILIARY, fail),
            Instruction::Imm(AUXILIARY, hi_exclusive),
            Instruction::JumpLess(reg, AUXILIARY, ok),
            Instruction::Jump(fail),
            Instruction::Label(ok),
        ]);
    }

    fn byte_sequence_predicate(
        &mut self,
        operand: &ByteSequenceOperand,
        predicate: ByteSequencePredicate,
        destination: ValueId,
    ) -> Result<(), String> {
        let (place, length) = Self::whole_byte_operand(operand)?;
        match predicate {
            ByteSequencePredicate::NonEmpty => {
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpZero(Value(length), done),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            ByteSequencePredicate::NoNul => {
                self.byte_sequence_backing_ptr(place, TEMP1)?;
                let loop_label = self.label();
                let fail = self.label();
                let ok = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP2, Value(length)),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Label(loop_label),
                    Instruction::JumpZero(TEMP2, ok),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                    Instruction::JumpZero(RIGHT_SCRATCH, fail),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Sub(TEMP2, TEMP4),
                    Instruction::Jump(loop_label),
                    Instruction::Label(ok),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Jump(done),
                    Instruction::Label(fail),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            ByteSequencePredicate::AsciiOnly => {
                self.byte_sequence_backing_ptr(place, TEMP1)?;
                let loop_label = self.label();
                let next_byte = self.label();
                let fail = self.label();
                let ok = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP2, Value(length)),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Imm(TEMP5, 128),
                    Instruction::Label(loop_label),
                    Instruction::JumpZero(TEMP2, ok),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                    Instruction::JumpLess(RIGHT_SCRATCH, TEMP5, next_byte),
                    Instruction::Jump(fail),
                    Instruction::Label(next_byte),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Sub(TEMP2, TEMP4),
                    Instruction::Jump(loop_label),
                    Instruction::Label(ok),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Jump(done),
                    Instruction::Label(fail),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            ByteSequencePredicate::ValidUtf8 => {
                self.byte_sequence_backing_ptr(place, TEMP1)?;
                let loop_label = self.label();
                let step1 = self.label();
                let two_byte = self.label();
                let three_byte = self.label();
                let three_e0 = self.label();
                let three_ed = self.label();
                let three_b2 = self.label();
                let four_byte = self.label();
                let four_f0 = self.label();
                let four_f4 = self.label();
                let four_b2 = self.label();
                let valid = self.label();
                let invalid = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP2, Value(length)),
                    Instruction::Imm(TEMP5, 1),
                    Instruction::Label(loop_label),
                    Instruction::JumpZero(TEMP2, valid),
                    Instruction::LoadByte(TEMP3, TEMP1),
                    Instruction::Imm(AUXILIARY, 0x80),
                    Instruction::JumpLess(TEMP3, AUXILIARY, step1),
                    Instruction::Imm(AUXILIARY, 0xc2),
                    Instruction::JumpLess(TEMP3, AUXILIARY, invalid),
                    Instruction::Imm(AUXILIARY, 0xe0),
                    Instruction::JumpLess(TEMP3, AUXILIARY, two_byte),
                    Instruction::Imm(AUXILIARY, 0xf0),
                    Instruction::JumpLess(TEMP3, AUXILIARY, three_byte),
                    Instruction::Imm(AUXILIARY, 0xf5),
                    Instruction::JumpLess(TEMP3, AUXILIARY, four_byte),
                    Instruction::Jump(invalid),
                    // 1-byte ASCII
                    Instruction::Label(step1),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::Sub(TEMP2, TEMP5),
                    Instruction::Jump(loop_label),
                    // 2-byte: C2..DF, 80..BF
                    Instruction::Label(two_byte),
                    Instruction::Imm(AUXILIARY, 2),
                    Instruction::JumpLess(TEMP2, AUXILIARY, invalid),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code.extend([
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::Imm(AUXILIARY, 2),
                    Instruction::Sub(TEMP2, AUXILIARY),
                    Instruction::Jump(loop_label),
                    // 3-byte: E0..EF
                    Instruction::Label(three_byte),
                    Instruction::Imm(AUXILIARY, 3),
                    Instruction::JumpLess(TEMP2, AUXILIARY, invalid),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                    Instruction::Imm(AUXILIARY, 0xe0),
                    Instruction::JumpEqual(TEMP3, AUXILIARY, three_e0),
                    Instruction::Imm(AUXILIARY, 0xed),
                    Instruction::JumpEqual(TEMP3, AUXILIARY, three_ed),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code
                    .extend([Instruction::Jump(three_b2), Instruction::Label(three_e0)]);
                self.emit_byte_range_check(TEMP4, 0xa0, 0xc0, invalid);
                self.code
                    .extend([Instruction::Jump(three_b2), Instruction::Label(three_ed)]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xa0, invalid);
                self.code.extend([
                    Instruction::Label(three_b2),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code.extend([
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::Imm(AUXILIARY, 3),
                    Instruction::Sub(TEMP2, AUXILIARY),
                    Instruction::Jump(loop_label),
                    // 4-byte: F0..F4
                    Instruction::Label(four_byte),
                    Instruction::Imm(AUXILIARY, 4),
                    Instruction::JumpLess(TEMP2, AUXILIARY, invalid),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                    Instruction::Imm(AUXILIARY, 0xf0),
                    Instruction::JumpEqual(TEMP3, AUXILIARY, four_f0),
                    Instruction::Imm(AUXILIARY, 0xf4),
                    Instruction::JumpEqual(TEMP3, AUXILIARY, four_f4),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code
                    .extend([Instruction::Jump(four_b2), Instruction::Label(four_f0)]);
                self.emit_byte_range_check(TEMP4, 0x90, 0xc0, invalid);
                self.code
                    .extend([Instruction::Jump(four_b2), Instruction::Label(four_f4)]);
                self.emit_byte_range_check(TEMP4, 0x80, 0x90, invalid);
                self.code.extend([
                    Instruction::Label(four_b2),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code.extend([
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code.extend([
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::Imm(AUXILIARY, 4),
                    Instruction::Sub(TEMP2, AUXILIARY),
                    Instruction::Jump(loop_label),
                    Instruction::Label(valid),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Jump(done),
                    Instruction::Label(invalid),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
        }
    }

    fn structural_array_layout(&self, place: PlaceId) -> Result<StructuralArrayLayout, String> {
        self.structural_arrays
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.structural_arrays[pos].1)
            .map_err(|_| format!("unsupported Alpha non-local structural array {place:?}"))
    }

    fn establish_structural_array(
        &mut self,
        place: PlaceId,
        elements: &[terminal_psi::StructuralArgument],
        byte_size: u32,
    ) -> Result<(), String> {
        let layout = self.structural_array_layout(place)?;
        if u64::try_from(elements.len()) != Ok(layout.length) {
            return Err("Alpha structural array initializer length mismatch".into());
        }
        self.zero_local_words(place, byte_size)?;
        for (ordinal, element) in elements.iter().enumerate() {
            if !element.path.is_empty() {
                return Err("unsupported Alpha projected structural array element".into());
            }
            let offset = u32::try_from(ordinal)
                .ok()
                .and_then(|idx| idx.checked_mul(layout.stride))
                .ok_or("Alpha structural array element offset overflow")?;
            self.copy_local_bytes(place, offset, element.place, 0, layout.element_byte_size)?;
        }
        Ok(())
    }

    fn element_view_layout(&self, place: PlaceId) -> Result<LocalElementView, String> {
        self.element_views
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.element_views[pos].1)
            .map_err(|_| format!("unsupported Alpha non-local element view {place:?}"))
    }

    fn element_view_fixed_array(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        length: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(destination)?;
        if view.writable && self.readonly_param_places.binary_search(&source).is_ok() {
            return Err(
                "Alpha cannot derive a mutable element view from a shared parameter".into(),
            );
        }
        if let Ok(array) = self.array_storage(source) {
            if view.element_scalar != Some(array.element()) {
                return Err("Alpha element view scalar type mismatch".into());
            }
            if let Some((_, elem_width)) = array.element_offset(0)
                && view.element_width != Some(elem_width)
            {
                return Err("Alpha element view element width mismatch".into());
            }
            if let Some(array_stride) = array.element_byte_offset(1)
                && array_stride != view.stride
            {
                return Err("Alpha element view stride mismatch".into());
            }
        } else {
            let layout = self.structural_array_layout(source)?;
            if layout.stride != view.stride {
                return Err("Alpha structural element view stride mismatch".into());
            }
        }
        self.local_address(source)?;
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, Value(length)),
        ]);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn establish_element_view(
        &mut self,
        result_place: PlaceId,
        result_type: StructuralTypeId,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        element: StructuralTypeId,
        region: ElementViewRegion,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        if result_place != destination {
            return Err("Alpha EstablishElementView destination place mismatch".into());
        }
        let (dst_writable, dst_stride) = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha EstablishElementView")?;
            let decl = resolver
                .declaration(result_type)
                .map_err(|err| format!("unknown Alpha element view type: {err:?}"))?;
            match decl.shape {
                StructuralTypeShape::ElementView {
                    element: view_elem,
                    access: Some(access),
                } if view_elem == element => {
                    let view = resolve_local_element_view(resolver, result_type)?;
                    (access == StructuralAccess::MutableBorrow, view.stride)
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                    let elem_decl = resolver
                        .declaration(element)
                        .map_err(|err| format!("unknown Alpha byte view element: {err:?}"))?;
                    if !matches!(
                        elem_decl.shape,
                        StructuralTypeShape::PrimitiveScalar(
                            semantic_vocabulary::ScalarType::Integer(int)
                        ) if int.sign() == IntegerSign::Unsigned && int.bits() == Some(8)
                    ) {
                        return Err("Alpha byte view requires u8 elements".into());
                    }
                    (access == Some(StructuralAccess::MutableBorrow), 1)
                }
                _ => {
                    return Err(format!(
                        "unsupported Alpha EstablishElementView result shape {result_type:?}"
                    ));
                }
            }
        };
        if dst_writable
            && (source.access == StructuralAccess::SharedBorrow
                || self
                    .readonly_param_places
                    .binary_search(&source.place)
                    .is_ok())
        {
            return Err("Alpha cannot derive a mutable view from a shared borrow".into());
        }
        let projected = self.resolve_local_path(source.place, &source.path, indices)?;
        let src_type = projected
            .leaf_type
            .ok_or("Alpha EstablishElementView source must be structural")?;
        enum SourceKind {
            FixedArray {
                length: u64,
                elem: StructuralTypeId,
                stride: u32,
            },
            BoundedBytes,
            BorrowedView {
                elem: Option<StructuralTypeId>,
                stride: u32,
                writable: bool,
            },
        }
        let src_kind = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha EstablishElementView")?;
            let src_decl = resolver
                .declaration(src_type)
                .map_err(|err| format!("unknown Alpha view source type {src_type:?}: {err:?}"))?;
            match src_decl.shape {
                StructuralTypeShape::FixedArray {
                    element: arr_elem,
                    length,
                } => {
                    let extent = length
                        .literal()
                        .ok_or("unclosed Alpha fixed array length in EstablishElementView")?;
                    let shape = resolver
                        .shape(arr_elem)
                        .map_err(|err| format!("invalid Alpha source element shape: {err:?}"))?;
                    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
                        shape.byte_size,
                        u32::from(shape.alignment),
                    )
                    .filter(|&stride| stride != 0)
                    .ok_or("invalid Alpha source element stride")?;
                    SourceKind::FixedArray {
                        length: extent,
                        elem: arr_elem,
                        stride,
                    }
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => {
                    SourceKind::BoundedBytes
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                    SourceKind::BorrowedView {
                        elem: None,
                        stride: 1,
                        writable: access.unwrap_or(source.access)
                            == StructuralAccess::MutableBorrow
                            && self
                                .readonly_param_places
                                .binary_search(&source.place)
                                .is_err(),
                    }
                }
                StructuralTypeShape::ElementView {
                    element: src_elem,
                    access,
                } => {
                    let shape = resolver.shape(src_elem).map_err(|err| {
                        format!("invalid Alpha source view element shape: {err:?}")
                    })?;
                    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
                        shape.byte_size,
                        u32::from(shape.alignment),
                    )
                    .filter(|&stride| stride != 0)
                    .ok_or("invalid Alpha source view element stride")?;
                    SourceKind::BorrowedView {
                        elem: Some(src_elem),
                        stride,
                        writable: access.unwrap_or(source.access)
                            == StructuralAccess::MutableBorrow
                            && self
                                .readonly_param_places
                                .binary_search(&source.place)
                                .is_err(),
                    }
                }
                _ => {
                    return Err(format!(
                        "unsupported Alpha EstablishElementView source shape {src_type:?}"
                    ));
                }
            }
        };
        let (src_stride, fixed_len) = match src_kind {
            SourceKind::FixedArray {
                length,
                elem,
                stride,
            } => {
                if matches!(region, ElementViewRegion::WholeCollection) && elem != element {
                    return Err("Alpha WholeCollection element view type mismatch".into());
                }
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                (stride, Some(length))
            }
            SourceKind::BoundedBytes => {
                if matches!(region, ElementViewRegion::WholeCollection) && dst_stride != 1 {
                    return Err("Alpha bounded byte view requires byte elements".into());
                }
                self.code.extend([
                    Instruction::Load(TEMP2, SCRATCH),
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Add(TEMP1, STRIDE),
                ]);
                (1, None)
            }
            SourceKind::BorrowedView {
                elem,
                stride,
                writable,
            } => {
                if dst_writable && !writable {
                    return Err(
                        "Alpha cannot derive a mutable view from a shared view in EstablishElementView"
                            .into(),
                    );
                }
                if matches!(region, ElementViewRegion::WholeCollection)
                    && let Some(src_elem) = elem
                    && src_elem != element
                {
                    return Err("Alpha WholeCollection element view type mismatch".into());
                }
                self.code.extend([
                    Instruction::Load(TEMP1, SCRATCH),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Load(TEMP2, SCRATCH),
                ]);
                (stride, None)
            }
        };
        match region {
            ElementViewRegion::WholeCollection => {
                if let Some(len) = fixed_len {
                    self.code.push(Instruction::Imm(TEMP2, len));
                }
            }
            ElementViewRegion::WholeRepresentation { source_length, .. } => {
                if src_stride < dst_stride || src_stride % dst_stride != 0 {
                    return Err("Alpha WholeRepresentation element stride mismatch".into());
                }
                let scale = u64::from(src_stride / dst_stride);
                self.code
                    .push(Instruction::Mov(TEMP2, Value(source_length)));
                if scale != 1 {
                    self.code.extend([
                        Instruction::Imm(AUXILIARY, scale),
                        Instruction::Mul(TEMP2, AUXILIARY),
                    ]);
                }
            }
            ElementViewRegion::RepresentationBytes { start, end, .. } => {
                if dst_stride != 1 {
                    return Err("Alpha RepresentationBytes requires byte elements".into());
                }
                self.code.extend([
                    Instruction::Add(TEMP1, Value(start)),
                    Instruction::Mov(TEMP2, Value(end)),
                    Instruction::Sub(TEMP2, Value(start)),
                ]);
            }
        }
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        Ok(())
    }

    fn element_view_subslice(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        start: ValueId,
        end: ValueId,
    ) -> Result<(), String> {
        let dst_view = self.element_view_layout(destination)?;
        let src_view = self.element_view_layout(source)?;
        if dst_view.stride != src_view.stride
            || dst_view.element_width != src_view.element_width
            || dst_view.element_scalar != src_view.element_scalar
        {
            return Err("Alpha element view subslice geometry mismatch".into());
        }
        if dst_view.writable && !src_view.writable {
            return Err("Alpha cannot derive a mutable element view from a shared view".into());
        }
        self.local_address(source)?;
        self.code.extend([
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(start)),
        ]);
        if src_view.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(src_view.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.extend([
            Instruction::Add(TEMP1, RIGHT_SCRATCH),
            Instruction::Mov(TEMP2, Value(end)),
            Instruction::Sub(TEMP2, Value(start)),
        ]);
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        Ok(())
    }

    fn element_view_length(
        &mut self,
        place: PlaceId,
        length_byte_offset: u32,
        destination: ValueId,
    ) -> Result<(), String> {
        let _ = self.element_view_layout(place)?;
        if length_byte_offset != 8 {
            return Err("Alpha element view length offset mismatch".into());
        }
        self.local_address(place)?;
        self.code.extend([
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(destination), SCRATCH),
        ]);
        Ok(())
    }

    fn element_view_element_address(
        &mut self,
        place: PlaceId,
        stride: u32,
        index: ValueId,
    ) -> Result<(), String> {
        self.local_address(place)?;
        self.code.extend([
            Instruction::Load(SCRATCH, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(index)),
        ]);
        if stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
        Ok(())
    }

    fn element_view_read(
        &mut self,
        place: PlaceId,
        index: ValueId,
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(place)?;
        let (Some(element_width), Some(element_scalar)) = (view.element_width, view.element_scalar)
        else {
            return Err("Alpha scalar element view read on non-scalar view".into());
        };
        if scalar_type != element_scalar {
            return Err("Alpha element view read scalar mismatch".into());
        }
        self.element_view_element_address(place, view.stride, index)?;
        self.load_le_bytes(destination, element_width, element_scalar)
    }

    fn element_view_write(
        &mut self,
        place: PlaceId,
        index: ValueId,
        value: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(place)?;
        if !view.writable {
            return Err("Alpha cannot write to a shared element view".into());
        }
        let (Some(element_width), Some(element_scalar)) = (view.element_width, view.element_scalar)
        else {
            return Err("Alpha scalar element view write on non-scalar view".into());
        };
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1);
        if value_type != Some(element_scalar) {
            return Err("Alpha element view write scalar mismatch".into());
        }
        self.element_view_element_address(place, view.stride, index)?;
        self.store_le_bytes(Value(value), element_width)
    }

    fn element_view_element_type(&self, place: PlaceId) -> Result<StructuralTypeId, String> {
        let view_type = self.place_type(place)?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected element view")?;
        let decl = resolver
            .declaration(view_type)
            .map_err(|err| format!("unknown Alpha element view type {view_type:?}: {err:?}"))?;
        let StructuralTypeShape::ElementView { element, .. } = decl.shape else {
            return Err(format!("expected Alpha element view type for {place:?}"));
        };
        Ok(element)
    }

    fn element_view_projected_read(
        &mut self,
        place: PlaceId,
        index: ValueId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(place)?;
        let elem_type = self.element_view_element_type(place)?;
        self.element_view_element_address(place, view.stride, index)?;
        let projected = self.resolve_path_from_address(elem_type, path, indices)?;
        if projected.leaf_scalar != Some(scalar_type) {
            return Err("Alpha projected element view read scalar mismatch".into());
        }
        let width = u8::try_from(projected.leaf_byte_size)
            .ok()
            .filter(|w| matches!(w, 1 | 2 | 4 | 8))
            .ok_or("unsupported Alpha projected element view read width")?;
        self.load_le_bytes(destination, width, scalar_type)
    }

    fn element_view_projected_write(
        &mut self,
        place: PlaceId,
        index: ValueId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        value: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(place)?;
        if !view.writable {
            return Err("Alpha cannot write to a shared element view".into());
        }
        let elem_type = self.element_view_element_type(place)?;
        self.element_view_element_address(place, view.stride, index)?;
        let projected = self.resolve_path_from_address(elem_type, path, indices)?;
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1);
        if value_type != projected.leaf_scalar {
            return Err("Alpha projected element view write scalar mismatch".into());
        }
        let width = u8::try_from(projected.leaf_byte_size)
            .ok()
            .filter(|w| matches!(w, 1 | 2 | 4 | 8))
            .ok_or("unsupported Alpha projected element view write width")?;
        self.store_le_bytes(Value(value), width)
    }

    fn resolve_element_view_target(
        &mut self,
        argument: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(LocalElementView, StructuralTypeId), String> {
        let projected = self.resolve_local_path(argument.place, &argument.path, indices)?;
        let view_ty = projected
            .leaf_type
            .ok_or("Alpha projected element view target is not structural")?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected element view")?;
        let decl = resolver
            .declaration(view_ty)
            .map_err(|err| format!("unknown Alpha element view type {view_ty:?}: {err:?}"))?;
        let StructuralTypeShape::ElementView { element, .. } = decl.shape else {
            return Err(format!(
                "Alpha projected target {view_ty:?} is not an element view"
            ));
        };
        let view =
            resolve_local_element_view_with_access(resolver, view_ty, Some(argument.access))?;
        Ok((view, element))
    }

    fn projected_element_view_fixed_array(
        &mut self,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        length: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(destination)?;
        if view.writable
            && (source.access == StructuralAccess::SharedBorrow
                || self
                    .readonly_param_places
                    .binary_search(&source.place)
                    .is_ok())
        {
            return Err("Alpha cannot derive a mutable element view from a shared borrow".into());
        }
        let projected = self.resolve_local_path(source.place, &source.path, indices)?;
        let arr_ty = projected
            .leaf_type
            .ok_or("Alpha projected fixed array view source is not structural")?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected fixed array view")?;
        let layout = resolve_structural_array_layout(resolver, arr_ty)?;
        if layout.stride != view.stride {
            return Err("Alpha projected fixed array element view stride mismatch".into());
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, Value(length)),
        ]);
        Ok(())
    }

    fn projected_element_view_subslice(
        &mut self,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        start: ValueId,
        end: ValueId,
    ) -> Result<(), String> {
        let dst_view = self.element_view_layout(destination)?;
        if dst_view.writable
            && (source.access == StructuralAccess::SharedBorrow
                || self
                    .readonly_param_places
                    .binary_search(&source.place)
                    .is_ok())
        {
            return Err("Alpha cannot derive a mutable element view from a shared borrow".into());
        }
        let (src_view, _) = self.resolve_element_view_target(source, indices)?;
        if dst_view.stride != src_view.stride
            || dst_view.element_width != src_view.element_width
            || dst_view.element_scalar != src_view.element_scalar
        {
            return Err("Alpha projected element view subslice geometry mismatch".into());
        }
        if dst_view.writable && !src_view.writable {
            return Err("Alpha cannot derive a mutable element view from a shared view".into());
        }
        self.code.extend([
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(start)),
        ]);
        if src_view.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(src_view.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.extend([
            Instruction::Add(TEMP1, RIGHT_SCRATCH),
            Instruction::Mov(TEMP2, Value(end)),
            Instruction::Sub(TEMP2, Value(start)),
        ]);
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        Ok(())
    }

    fn projected_element_view_length(
        &mut self,
        source: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        length_byte_offset: u32,
        destination: ValueId,
    ) -> Result<(), String> {
        let _ = self.resolve_element_view_target(source, indices)?;
        if length_byte_offset != 8 {
            return Err("Alpha projected element view length offset mismatch".into());
        }
        self.code.extend([
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(destination), SCRATCH),
        ]);
        Ok(())
    }

    fn projected_element_view_read(
        &mut self,
        source: &terminal_psi::StructuralArgument,
        index: ValueId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let src_runtime_count = source
            .path
            .iter()
            .filter(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
            .count();
        if src_runtime_count > indices.len() {
            return Err("Alpha projected element view read missing runtime index".into());
        }
        let (view, elem_type) =
            self.resolve_element_view_target(source, &indices[..src_runtime_count])?;
        self.code.extend([
            Instruction::Load(SCRATCH, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(index)),
        ]);
        if view.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(view.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
        let elem_indices = &indices[src_runtime_count..];
        if path.is_empty() && elem_indices.is_empty() {
            let (Some(width), Some(element_scalar)) = (view.element_width, view.element_scalar)
            else {
                return Err("Alpha projected scalar element view read on non-scalar view".into());
            };
            if scalar_type != element_scalar {
                return Err("Alpha projected element view read scalar mismatch".into());
            }
            self.load_le_bytes(destination, width, element_scalar)
        } else {
            let projected = self.resolve_path_from_address(elem_type, path, elem_indices)?;
            if projected.leaf_scalar != Some(scalar_type) {
                return Err("Alpha projected element view read scalar mismatch".into());
            }
            let width = u8::try_from(projected.leaf_byte_size)
                .ok()
                .filter(|w| matches!(w, 1 | 2 | 4 | 8))
                .ok_or("unsupported Alpha projected element view read width")?;
            self.load_le_bytes(destination, width, scalar_type)
        }
    }

    fn projected_element_view_write(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        index: ValueId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        value: ValueId,
    ) -> Result<(), String> {
        if destination.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&destination.place)
                .is_ok()
        {
            return Err("Alpha cannot write to a shared element view field".into());
        }
        let dst_runtime_count = destination
            .path
            .iter()
            .filter(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
            .count();
        if dst_runtime_count > indices.len() {
            return Err("Alpha projected element view write missing runtime index".into());
        }
        let (view, elem_type) =
            self.resolve_element_view_target(destination, &indices[..dst_runtime_count])?;
        if !view.writable {
            return Err("Alpha cannot write to a shared element view field".into());
        }
        self.code.extend([
            Instruction::Load(SCRATCH, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(index)),
        ]);
        if view.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(view.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
        let elem_indices = &indices[dst_runtime_count..];
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1);
        if path.is_empty() && elem_indices.is_empty() {
            let (Some(width), Some(element_scalar)) = (view.element_width, view.element_scalar)
            else {
                return Err("Alpha projected scalar element view write on non-scalar view".into());
            };
            if value_type != Some(element_scalar) {
                return Err("Alpha projected element view write scalar mismatch".into());
            }
            self.store_le_bytes(Value(value), width)
        } else {
            let projected = self.resolve_path_from_address(elem_type, path, elem_indices)?;
            if value_type != projected.leaf_scalar {
                return Err("Alpha projected element view write scalar mismatch".into());
            }
            let width = u8::try_from(projected.leaf_byte_size)
                .ok()
                .filter(|w| matches!(w, 1 | 2 | 4 | 8))
                .ok_or("unsupported Alpha projected element view write width")?;
            self.store_le_bytes(Value(value), width)
        }
    }

    fn is_scalar_ref_descriptor(&self, place: PlaceId) -> bool {
        self.scalar_ref_descriptors.binary_search(&place).is_ok()
    }

    fn primitive_local_scalar(&self, place: PlaceId) -> Option<ClosedScalarType> {
        self.primitive_locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .ok()
            .map(|pos| self.primitive_locals[pos].1)
    }

    fn scalar_type_for_place(&self, place: PlaceId) -> Result<ClosedScalarType, String> {
        if let Some(closed) = self.primitive_local_scalar(place) {
            return Ok(closed);
        }
        let ty = self.place_type(place)?;
        let Some(resolver) = self.resolver.as_ref() else {
            return Err(format!(
                "missing structural contract for scalar place {place:?}"
            ));
        };
        let decl = resolver
            .declaration(ty)
            .map_err(|err| format!("unknown Alpha scalar type {ty:?}: {err:?}"))?;
        let StructuralTypeShape::PrimitiveScalar(scalar) = decl.shape else {
            return Err(format!("Alpha place {place:?} is not a primitive scalar"));
        };
        ClosedScalarType::try_from(scalar)
            .map_err(|_| format!("unclosed Alpha scalar type for place {place:?}"))
    }

    fn type_is_scalar_reference(&self, ty: StructuralTypeId) -> bool {
        let Some(resolver) = self.resolver.as_ref() else {
            return false;
        };
        resolver.declaration(ty).ok().is_some_and(|decl| {
            matches!(
                decl.shape,
                StructuralTypeShape::Reference { referent, .. }
                    if resolver
                        .declaration(referent)
                        .ok()
                        .is_some_and(|inner| matches!(inner.shape, StructuralTypeShape::PrimitiveScalar(_)))
            )
        })
    }

    fn prefix_ends_at_scalar_reference(
        &self,
        place: PlaceId,
        prefix: &[StructuralPathSegment],
    ) -> bool {
        if prefix.is_empty() {
            return self.is_scalar_ref_descriptor(place);
        }
        let Some(resolver) = self.resolver.as_ref() else {
            return false;
        };
        let Ok(mut current_type) = self.place_type(place) else {
            return false;
        };
        let mut active_case: Option<StructuralCaseId> = None;
        for segment in prefix {
            match segment {
                StructuralPathSegment::Case(case_id) => {
                    active_case = Some(*case_id);
                }
                StructuralPathSegment::Field(identity) => {
                    let Ok(decl) = resolver.declaration(current_type) else {
                        return false;
                    };
                    let resolved = if decl.shape.sum_members().is_some() {
                        resolve_sum_field(resolver, current_type, active_case.take(), |f| {
                            f.identity == *identity
                        })
                    } else {
                        if active_case.is_some() {
                            return false;
                        }
                        resolve_record_field(resolver, current_type, |f| f.identity == *identity)
                    };
                    let Ok(resolved) = resolved else {
                        return false;
                    };
                    let Some(next) = resolved.structural_type else {
                        return false;
                    };
                    current_type = next;
                }
                StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. } => {
                    if active_case.is_some() {
                        return false;
                    }
                    let Ok(decl) = resolver.declaration(current_type) else {
                        return false;
                    };
                    match decl.shape {
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. } => {
                            current_type = element;
                        }
                        _ => return false,
                    }
                }
                StructuralPathSegment::Referent => {
                    if active_case.is_some() {
                        return false;
                    }
                    let Ok(decl) = resolver.declaration(current_type) else {
                        return false;
                    };
                    let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                        return false;
                    };
                    current_type = referent;
                }
                _ => return false,
            }
        }
        active_case.is_none() && self.type_is_scalar_reference(current_type)
    }

    // If `path` ends with `Referent` on a scalar-reference descriptor, resolves
    // the descriptor's address into `SCRATCH` and returns `Ok(true)`.
    fn try_resolve_scalar_ref_descriptor_prefix(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<bool, String> {
        let Some((StructuralPathSegment::Referent, prefix)) = path.split_last() else {
            return Ok(false);
        };
        if !self.prefix_ends_at_scalar_reference(place, prefix) {
            return Ok(false);
        }
        if prefix.is_empty() {
            if !indices.is_empty() {
                return Err("Alpha unused runtime index on scalar reference referent".into());
            }
            self.local_address(place)?;
        } else {
            self.resolve_local_path(place, prefix, indices)?;
        }
        Ok(true)
    }

    // Loads a scalar through the 16-byte `{ address, codec }` descriptor pointed
    // to by `SCRATCH`, honoring the runtime `ScalarStorageCodec` byte width and
    // signedness without modifying `STRIDE`.
    fn emit_load_encoded_scalar(&mut self, destination: ValueId) {
        let loop_label = self.label();
        let after_load = self.label();
        let check_width = self.label();
        let do_sext = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(TEMP2, SCRATCH),
            Instruction::Imm(AUXILIARY, 256),
            Instruction::Mov(TEMP3, TEMP2),
            Instruction::Mod(TEMP3, AUXILIARY),
            Instruction::Div(TEMP2, AUXILIARY),
            Instruction::Imm(TEMP4, 0),
            Instruction::Imm(TEMP5, 1),
            Instruction::Mov(TEMP6, TEMP3),
            Instruction::Imm(TEMP7, 1),
            Instruction::Label(loop_label),
            Instruction::JumpZero(TEMP6, after_load),
            Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
            Instruction::Mul(RIGHT_SCRATCH, TEMP5),
            Instruction::Add(TEMP4, RIGHT_SCRATCH),
            Instruction::Add(TEMP1, TEMP7),
            Instruction::Mul(TEMP5, AUXILIARY),
            Instruction::Sub(TEMP6, TEMP7),
            Instruction::Jump(loop_label),
            Instruction::Label(after_load),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::JumpEqual(TEMP2, RIGHT_SCRATCH, check_width),
            Instruction::Jump(done),
            Instruction::Label(check_width),
            Instruction::JumpLess(TEMP3, STRIDE, do_sext),
            Instruction::Jump(done),
            Instruction::Label(do_sext),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mov(AUXILIARY, TEMP5),
            Instruction::Div(AUXILIARY, RIGHT_SCRATCH),
            Instruction::JumpLess(TEMP4, AUXILIARY, done),
            Instruction::Sub(TEMP4, TEMP5),
            Instruction::Label(done),
            Instruction::Mov(Value(destination), TEMP4),
        ]);
    }

    // Stores `source` through the 16-byte `{ address, codec }` descriptor pointed
    // to by `SCRATCH`, writing `codec % 256` little-endian bytes.
    fn emit_store_encoded_scalar(&mut self, source: Register) {
        let loop_label = self.label();
        let shift_nonneg = self.label();
        let after_shift = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Mov(TEMP4, source),
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(TEMP2, SCRATCH),
            Instruction::Imm(AUXILIARY, 256),
            Instruction::Mod(TEMP2, AUXILIARY),
            Instruction::Imm(TEMP3, 1),
            Instruction::Imm(TEMP5, 0),
            Instruction::Imm(TEMP6, 1u64 << 63),
            Instruction::Imm(TEMP7, 1u64 << 55),
            Instruction::Label(loop_label),
            Instruction::JumpZero(TEMP2, done),
            Instruction::StoreByte(TEMP1, TEMP4),
            // Alpha DIV is signed; clear bit 63 before dividing by 256 so negative
            // and >= 2^63 values perform an exact unsigned logical right shift by 8.
            Instruction::JumpLess(TEMP5, TEMP4, shift_nonneg),
            Instruction::JumpEqual(TEMP4, TEMP5, shift_nonneg),
            Instruction::Sub(TEMP4, TEMP6),
            Instruction::Div(TEMP4, AUXILIARY),
            Instruction::Add(TEMP4, TEMP7),
            Instruction::Jump(after_shift),
            Instruction::Label(shift_nonneg),
            Instruction::Div(TEMP4, AUXILIARY),
            Instruction::Label(after_shift),
            Instruction::Add(TEMP1, TEMP3),
            Instruction::Sub(TEMP2, TEMP3),
            Instruction::Jump(loop_label),
            Instruction::Label(done),
        ]);
    }

    fn establish_reference(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        allow_upgrade: bool,
    ) -> Result<(), String> {
        if !allow_upgrade
            && let Ok(dest_ty) = self.place_type(destination)
            && let Some(resolver) = self.resolver.as_ref()
            && let Ok(decl) = resolver.declaration(dest_ty)
            && matches!(
                decl.shape,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
                    ..
                }
            )
            && self.readonly_param_places.binary_search(&source).is_ok()
        {
            return Err("Alpha cannot establish a mutable reference from a shared borrow".into());
        }
        if self.is_scalar_ref_descriptor(destination) {
            if path.is_empty() && indices.is_empty() && self.is_scalar_ref_descriptor(source) {
                self.local_address(source)?;
                self.code.push(Instruction::Mov(TEMP2, SCRATCH));
                self.local_address(destination)?;
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                self.emit_copy_ptr_bytes(16);
                return Ok(());
            }
            if self.try_resolve_scalar_ref_descriptor_prefix(source, path, indices)? {
                self.code.push(Instruction::Mov(TEMP2, SCRATCH));
                self.local_address(destination)?;
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                self.emit_copy_ptr_bytes(16);
                return Ok(());
            }
            let closed = if path.is_empty() && indices.is_empty() {
                self.local_address(source)?;
                self.scalar_type_for_place(source)?
            } else {
                let projected = self.resolve_local_path(source, path, indices)?;
                projected
                    .leaf_scalar
                    .ok_or("Alpha scalar reference target is not a scalar")?
            };
            let codec = scalar_codec_for_closed(closed)?;
            self.code.push(Instruction::Mov(TEMP1, SCRATCH));
            self.local_address(destination)?;
            self.code.extend([
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Imm(TEMP2, codec),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
            return Ok(());
        }
        let copy_local_ref_ptr = path.is_empty()
            && indices.is_empty()
            && self.param_pointers.binary_search(&source).is_err()
            && self
                .place_type(source)
                .ok()
                .zip(self.place_type(destination).ok())
                .is_some_and(|(src_ty, dst_ty)| {
                    self.resolver.as_ref().is_some_and(|resolver| {
                        matches!(
                            (
                                resolver.declaration(src_ty).map(|decl| &decl.shape),
                                resolver.declaration(dst_ty).map(|decl| &decl.shape),
                            ),
                            (
                                Ok(StructuralTypeShape::Reference {
                                    referent: src_ref,
                                    ..
                                }),
                                Ok(StructuralTypeShape::Reference {
                                    referent: dst_ref,
                                    ..
                                }),
                            ) if src_ref == dst_ref
                        )
                    })
                });
        if path.is_empty() && indices.is_empty() {
            self.local_address(source)?;
        } else {
            self.resolve_local_path(source, path, indices)?;
        }
        if copy_local_ref_ptr {
            self.code.push(Instruction::Load(TEMP1, SCRATCH));
        } else {
            self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        }
        self.local_address(destination)?;
        self.code.push(Instruction::Store(SCRATCH, TEMP1));
        Ok(())
    }

    fn establish_storage_reference(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        path: &[StructuralPathSegment],
        storage: terminal_psi::ReferenceStorageView,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        let dest_ty = self.place_type(destination)?;
        let (access, referent) = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha storage reference")?;
            let decl = resolver
                .declaration(dest_ty)
                .map_err(|err| format!("unknown Alpha storage reference type: {err:?}"))?;
            match decl.shape {
                StructuralTypeShape::Reference { access, referent } => (access, referent),
                _ => return Err("Alpha storage reference result is not a reference type".into()),
            }
        };
        if matches!(
            access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        ) && self.readonly_param_places.binary_search(&source).is_ok()
        {
            return Err(
                "Alpha cannot establish a mutable storage reference from a shared borrow".into(),
            );
        }
        if let Ok(idx) = self
            .value_types
            .binary_search_by_key(&storage.byte_offset, |&(id, _)| id)
        {
            let offset_type = self.value_types[idx].1;
            if !matches!(
                offset_type,
                ClosedScalarType::Integer(integer)
                    if integer.sign() == IntegerSign::Unsigned && integer.bits() == 64
            ) {
                return Err("Alpha storage reference byte offset must be u64".into());
            }
        }
        if path.is_empty() && indices.is_empty() {
            let deref_local_ref = self.is_scalar_ref_descriptor(source)
                || (self.param_pointers.binary_search(&source).is_err()
                    && self.place_type(source).ok().is_some_and(|src_ty| {
                        self.resolver.as_ref().is_some_and(|resolver| {
                            matches!(
                                resolver.declaration(src_ty).map(|decl| &decl.shape),
                                Ok(StructuralTypeShape::Reference { .. })
                            )
                        })
                    }));
            self.local_address(source)?;
            if deref_local_ref {
                self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            }
        } else {
            self.resolve_local_path(source, path, indices)?;
        }
        self.code
            .push(Instruction::Add(SCRATCH, Value(storage.byte_offset)));
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        if self.is_scalar_ref_descriptor(destination) {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha scalar storage reference")?;
            let referent_decl = resolver
                .declaration(referent)
                .map_err(|err| format!("unknown Alpha storage referent type: {err:?}"))?;
            let stored = storage
                .projection_scalar(&referent_decl.shape)
                .ok_or("Alpha scalar storage reference missing stored scalar type")?;
            let effective = match referent_decl.shape {
                StructuralTypeShape::PrimitiveScalar(logical)
                    if terminal_semantics::reference_storage_byte_width(stored)
                        == terminal_semantics::reference_storage_byte_width(logical) =>
                {
                    logical
                }
                _ => stored,
            };
            let closed = ClosedScalarType::try_from(effective)
                .map_err(|_| "Alpha storage reference scalar type is not closed")?;
            let codec = scalar_codec_for_closed(closed)?;
            self.local_address(destination)?;
            self.code.extend([
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Imm(TEMP2, codec),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
            return Ok(());
        }
        self.local_address(destination)?;
        self.code.push(Instruction::Store(SCRATCH, TEMP1));
        Ok(())
    }

    fn establish_access_reference(
        &mut self,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        correspondence: &abstract_operations::AccessReferenceBacking,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        if source.access == StructuralAccess::Owned {
            return Err("Alpha EstablishAccessReference requires a borrowed source".into());
        }
        let dest_ty = self.place_type(destination)?;
        let (access, referent) = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha EstablishAccessReference")?;
            let decl = resolver
                .declaration(dest_ty)
                .map_err(|err| format!("unknown Alpha access reference type: {err:?}"))?;
            match decl.shape {
                StructuralTypeShape::Reference { access, referent } => (access, referent),
                _ => return Err("Alpha access reference result is not a reference type".into()),
            }
        };
        if matches!(
            access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        ) && (source.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&source.place)
                .is_ok())
        {
            return Err(
                "Alpha cannot establish a mutable access reference from a shared borrow".into(),
            );
        }
        match correspondence {
            abstract_operations::AccessReferenceBacking::OrdinaryRam(_) => {
                self.establish_reference(destination, source.place, &source.path, indices, false)
            }
            abstract_operations::AccessReferenceBacking::Resident(backing) => {
                let base_identity = {
                    let resolver = self
                        .resolver
                        .as_ref()
                        .ok_or("missing structural contract for Alpha resident access reference")?;
                    let owner_decl = resolver.declaration(backing.owner).map_err(|err| {
                        format!("unknown Alpha resident access owner type: {err:?}")
                    })?;
                    let StructuralTypeShape::Record { fields, .. } = &owner_decl.shape else {
                        return Err("Alpha resident access owner must be a record".into());
                    };
                    fields
                        .iter()
                        .find(|field| field.id == backing.roles.base)
                        .ok_or("Alpha resident access owner missing base field")?
                        .identity
                };
                let mut path = Vec::with_capacity(source.path.len() + 1);
                path.extend_from_slice(&source.path);
                path.push(StructuralPathSegment::Field(base_identity));
                self.resolve_local_path(source.place, &path, indices)?;
                self.code.push(Instruction::Load(TEMP1, SCRATCH));
                if self.is_scalar_ref_descriptor(destination) {
                    let resolver = self
                        .resolver
                        .as_ref()
                        .ok_or("missing structural contract for Alpha resident scalar reference")?;
                    let referent_decl = resolver.declaration(referent).map_err(|err| {
                        format!("unknown Alpha resident scalar referent type: {err:?}")
                    })?;
                    let StructuralTypeShape::PrimitiveScalar(scalar) = referent_decl.shape else {
                        return Err(
                            "Alpha resident scalar access reference referent is not a scalar"
                                .into(),
                        );
                    };
                    let closed = ClosedScalarType::try_from(scalar)
                        .map_err(|_| "Alpha resident scalar access reference is not closed")?;
                    let codec = scalar_codec_for_closed(closed)?;
                    self.local_address(destination)?;
                    self.code.extend([
                        Instruction::Store(SCRATCH, TEMP1),
                        Instruction::Add(SCRATCH, STRIDE),
                        Instruction::Imm(TEMP2, codec),
                        Instruction::Store(SCRATCH, TEMP2),
                    ]);
                    return Ok(());
                }
                self.local_address(destination)?;
                self.code.push(Instruction::Store(SCRATCH, TEMP1));
                Ok(())
            }
            abstract_operations::AccessReferenceBacking::BorrowedExtent(_) => Err(
                "Alpha EstablishAccessReference does not allow direct BorrowedExtent backing"
                    .into(),
            ),
        }
    }

    fn upgrade_mutability(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        let dest_ty = self.place_type(destination)?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha UpgradeMutability")?;
        let decl = resolver
            .declaration(dest_ty)
            .map_err(|err| format!("unknown Alpha UpgradeMutability type: {err:?}"))?;
        if matches!(
            decl.shape,
            StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        ) {
            if path.is_empty() && indices.is_empty() {
                self.local_address(source)?;
            } else {
                self.resolve_local_path(source, path, indices)?;
            }
            self.code.push(Instruction::Mov(TEMP2, SCRATCH));
            self.local_address(destination)?;
            self.code.push(Instruction::Mov(TEMP1, SCRATCH));
            self.emit_copy_ptr_bytes(16);
            return Ok(());
        }
        self.establish_reference(destination, source, path, indices, true)
    }

    fn borrow_at(
        &mut self,
        destination: PlaceId,
        address: ValueId,
        element_count: Option<ValueId>,
    ) -> Result<(), String> {
        if let Some(count) = element_count {
            self.local_address(destination)?;
            self.code.extend([
                Instruction::Store(SCRATCH, Value(address)),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, Value(count)),
            ]);
            return Ok(());
        }
        if self.is_scalar_ref_descriptor(destination) {
            let dest_ty = self.place_type(destination)?;
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha BorrowAt")?;
            let decl = resolver
                .declaration(dest_ty)
                .map_err(|err| format!("unknown Alpha BorrowAt type: {err:?}"))?;
            let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                return Err(format!(
                    "Alpha BorrowAt expected reference type {dest_ty:?}"
                ));
            };
            let ref_decl = resolver
                .declaration(referent)
                .map_err(|err| format!("unknown Alpha BorrowAt referent: {err:?}"))?;
            let StructuralTypeShape::PrimitiveScalar(scalar) = ref_decl.shape else {
                return Err("Alpha scalar BorrowAt referent is not a primitive scalar".into());
            };
            let closed = ClosedScalarType::try_from(scalar)
                .map_err(|_| format!("unclosed Alpha BorrowAt scalar {scalar:?}"))?;
            let codec = scalar_codec_for_closed(closed)?;
            self.local_address(destination)?;
            self.code.extend([
                Instruction::Store(SCRATCH, Value(address)),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Imm(TEMP2, codec),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
            return Ok(());
        }
        self.local_address(destination)?;
        self.code.push(Instruction::Store(SCRATCH, Value(address)));
        Ok(())
    }

    fn load_place_u64(&mut self, place: PlaceId, offset: u32, dst: Register) -> Result<(), String> {
        self.local_address(place)?;
        if offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.code.push(Instruction::Load(dst, SCRATCH));
        Ok(())
    }

    fn store_place_u64(
        &mut self,
        place: PlaceId,
        offset: u32,
        src: Register,
    ) -> Result<(), String> {
        self.local_address(place)?;
        if offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.code.push(Instruction::Store(SCRATCH, src));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn initialize_byte_run(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        source_base_offset: u32,
        source_length_offset: u32,
        result_base_offset: u32,
        result_length_offset: u32,
        result_count_offset: u32,
        element_layout: Option<(u64, u32)>,
    ) -> Result<(), String> {
        self.load_place_u64(source, source_base_offset, TEMP5)?;
        self.load_place_u64(source, source_length_offset, TEMP6)?;
        self.store_place_u64(destination, result_base_offset, TEMP5)?;
        self.store_place_u64(destination, result_length_offset, TEMP6)?;
        if let Some((elem_size, elem_align)) = element_layout {
            let rejected = self.label();
            self.code.extend([
                Instruction::Imm(TEMP7, 0),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::Mov(TEMP1, TEMP6),
                Instruction::Add(TEMP1, AUXILIARY),
                Instruction::Imm(TEMP2, elem_size ^ (1u64 << 63)),
                Instruction::JumpLess(TEMP1, TEMP2, rejected),
            ]);
            if elem_align > 1 {
                let aligned = self.label();
                self.code.extend([
                    Instruction::Mov(SCRATCH, TEMP5),
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(elem_align)),
                ]);
                self.div_rem_u64(true);
                self.code.extend([
                    Instruction::JumpZero(SCRATCH, aligned),
                    Instruction::Jump(rejected),
                    Instruction::Label(aligned),
                ]);
            }
            self.code.push(Instruction::Imm(TEMP7, 1));
            if elem_size > 0 {
                let zero_loop = self.label();
                let zero_done = self.label();
                if elem_size.is_multiple_of(WORD_BYTES) && u64::from(elem_align) >= WORD_BYTES {
                    let words = elem_size / WORD_BYTES;
                    self.code.extend([
                        Instruction::Mov(TEMP1, TEMP5),
                        Instruction::Imm(TEMP2, words),
                        Instruction::Imm(TEMP3, 0),
                        Instruction::Imm(TEMP4, 1),
                        Instruction::Label(zero_loop),
                        Instruction::JumpZero(TEMP2, zero_done),
                        Instruction::Store(TEMP1, TEMP3),
                        Instruction::Add(TEMP1, STRIDE),
                        Instruction::Sub(TEMP2, TEMP4),
                        Instruction::Jump(zero_loop),
                        Instruction::Label(zero_done),
                    ]);
                } else {
                    self.code.extend([
                        Instruction::Mov(TEMP1, TEMP5),
                        Instruction::Imm(TEMP2, elem_size),
                        Instruction::Imm(TEMP3, 0),
                        Instruction::Imm(TEMP4, 1),
                        Instruction::Label(zero_loop),
                        Instruction::JumpZero(TEMP2, zero_done),
                        Instruction::StoreByte(TEMP1, TEMP3),
                        Instruction::Add(TEMP1, TEMP4),
                        Instruction::Sub(TEMP2, TEMP4),
                        Instruction::Jump(zero_loop),
                        Instruction::Label(zero_done),
                    ]);
                }
            }
            self.code.push(Instruction::Label(rejected));
            self.store_place_u64(destination, result_count_offset, TEMP7)?;
        } else {
            self.store_place_u64(destination, result_count_offset, TEMP6)?;
        }
        Ok(())
    }

    fn split_run(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        cut: ValueId,
        source_offsets: (u32, u32, u32),
        left_offsets: (u32, u32, u32),
        right_offsets: (u32, u32, u32),
    ) -> Result<(), String> {
        let count_zero = self.label();
        let count_ready = self.label();
        let right_empty = self.label();
        self.load_place_u64(source, source_offsets.0, TEMP5)?;
        self.load_place_u64(source, source_offsets.1, TEMP6)?;
        self.load_place_u64(source, source_offsets.2, TEMP7)?;
        self.code.extend([
            Instruction::Mov(SCRATCH, TEMP6),
            Instruction::Mov(RIGHT_SCRATCH, TEMP7),
            Instruction::JumpZero(RIGHT_SCRATCH, count_zero),
            Instruction::Jump(count_ready),
            Instruction::Label(count_zero),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Label(count_ready),
        ]);
        self.div_rem_u64(false);
        self.code.extend([
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Mul(TEMP1, Value(cut)),
            Instruction::Mov(TEMP2, TEMP6),
            Instruction::Sub(TEMP2, TEMP1),
            Instruction::Mov(TEMP3, TEMP7),
            Instruction::Sub(TEMP3, Value(cut)),
            Instruction::Mov(TEMP4, TEMP5),
            Instruction::JumpZero(TEMP2, right_empty),
            Instruction::Add(TEMP4, TEMP1),
            Instruction::Label(right_empty),
        ]);
        self.store_place_u64(destination, left_offsets.0, TEMP5)?;
        self.store_place_u64(destination, left_offsets.1, TEMP1)?;
        self.store_place_u64(destination, left_offsets.2, Value(cut))?;
        self.store_place_u64(destination, right_offsets.0, TEMP4)?;
        self.store_place_u64(destination, right_offsets.1, TEMP2)?;
        self.store_place_u64(destination, right_offsets.2, TEMP3)?;
        Ok(())
    }

    fn merge_run(
        &mut self,
        destination: PlaceId,
        left: PlaceId,
        right: PlaceId,
        left_offsets: (u32, u32, u32),
        right_offsets: (u32, u32, u32),
        result_offsets: (u32, u32, u32),
    ) -> Result<(), String> {
        let use_right_base = self.label();
        let base_ready = self.label();
        self.load_place_u64(left, left_offsets.0, TEMP1)?;
        self.load_place_u64(left, left_offsets.1, TEMP2)?;
        self.load_place_u64(left, left_offsets.2, TEMP3)?;
        self.load_place_u64(right, right_offsets.0, TEMP4)?;
        self.load_place_u64(right, right_offsets.1, TEMP5)?;
        self.load_place_u64(right, right_offsets.2, TEMP6)?;
        self.code.extend([
            Instruction::JumpZero(TEMP2, use_right_base),
            Instruction::Jump(base_ready),
            Instruction::Label(use_right_base),
            Instruction::Mov(TEMP1, TEMP4),
            Instruction::Label(base_ready),
            Instruction::Add(TEMP2, TEMP5),
            Instruction::Add(TEMP3, TEMP6),
        ]);
        self.store_place_u64(destination, result_offsets.0, TEMP1)?;
        self.store_place_u64(destination, result_offsets.1, TEMP2)?;
        self.store_place_u64(destination, result_offsets.2, TEMP3)?;
        Ok(())
    }

    fn establish_run_slice(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        source_base_offset: u32,
        source_count_offset: u32,
    ) -> Result<(), String> {
        self.load_place_u64(source, source_base_offset, TEMP1)?;
        self.load_place_u64(source, source_count_offset, TEMP2)?;
        self.store_place_u64(destination, 0, TEMP1)?;
        self.store_place_u64(destination, WORD_BYTES as u32, TEMP2)?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn establish_activation_claim(
        &mut self,
        destination: PlaceId,
        result_type: StructuralTypeId,
        bound: u64,
        committed: ValueId,
        established_case: StructuralCaseId,
        rejected_case: StructuralCaseId,
        layout: &ConventionalSumLayout,
    ) -> Result<(), String> {
        if let Some(resolver) = self.resolver.as_ref() {
            let declaration = resolver
                .declaration(result_type)
                .map_err(|err| format!("unknown Alpha activation claim type: {err:?}"))?;
            let StructuralTypeShape::Sum { cases } = &declaration.shape else {
                return Err("Alpha activation claim result is not a sum type".into());
            };
            if terminal_psi::structural_case_position(cases, established_case) != Some(0)
                || terminal_psi::structural_case_position(cases, rejected_case) != Some(1)
                || cases.len() != 2
                || cases[0].fields.len() != 1
                || !cases[1].fields.is_empty()
            {
                return Err("Alpha activation claim sum shape does not match fixed ABI".into());
            }
        }
        if layout.tag_shape.byte_size != 4
            || !layout.has_ordinal_case_tags()
            || layout.cases.len() != 2
            || layout.cases[0].fields.len() != 1
        {
            return Err("Alpha activation claim layout does not match fixed two-case ABI".into());
        }
        if let Ok(idx) = self
            .value_types
            .binary_search_by_key(&committed, |&(id, _)| id)
        {
            let committed_type = self.value_types[idx].1;
            if !matches!(
                committed_type,
                ClosedScalarType::Integer(integer)
                    if integer.bits() == 64
                        && integer.sign() == IntegerSign::Unsigned
                        && integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
            ) {
                return Err("Alpha activation claim committed length must be fixed u64".into());
            }
        }
        let bound_bytes = u32::try_from(bound)
            .map_err(|_| "Alpha activation claim bound exceeds frame geometry")?;
        let backing_offset = layout
            .shape
            .byte_size
            .checked_add(7)
            .map(|size| size & !7)
            .ok_or("Alpha activation claim backing offset overflow")?;
        let payload_offset = backing_offset
            .checked_add(8)
            .ok_or("Alpha activation claim payload offset overflow")?;
        let total = payload_offset
            .checked_add(bound_bytes)
            .ok_or("Alpha activation claim total size overflow")?;
        let descriptor_offset = layout.cases[0].fields[0].byte_offset;
        let descriptor_len_offset = descriptor_offset
            .checked_add(8)
            .ok_or("Alpha activation claim descriptor offset overflow")?;

        self.zero_local_words(destination, total)?;

        // Tag = u64::from(bound < committed) (unsigned): 0 = Established, 1 = Rejected.
        let rejected = self.label();
        let tag_done = self.label();
        self.code.extend([
            Instruction::Imm(TEMP5, 0),
            Instruction::Imm(AUXILIARY, 1u64 << 63),
            Instruction::Imm(TEMP1, bound ^ (1u64 << 63)),
            Instruction::Mov(TEMP2, Value(committed)),
            Instruction::Add(TEMP2, AUXILIARY),
            Instruction::JumpLess(TEMP1, TEMP2, rejected),
            Instruction::Jump(tag_done),
            Instruction::Label(rejected),
            Instruction::Imm(TEMP5, 1),
            Instruction::Label(tag_done),
        ]);
        self.local_address(destination)?;
        if layout.tag_byte_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.tag_byte_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.store_le_bytes(TEMP5, 4)?;

        // Write backing data pointer (`&destination + payload_offset`) and committed length.
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, u64::from(payload_offset)),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::Mov(TEMP6, SCRATCH),
        ]);
        self.store_place_u64(destination, descriptor_offset, TEMP6)?;
        self.store_place_u64(destination, descriptor_len_offset, Value(committed))?;
        self.store_place_u64(destination, backing_offset, Value(committed))?;
        Ok(())
    }

    fn divide_activation_claim(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        layout: &ConventionalSumLayout,
        is_split: bool,
    ) -> Result<(), String> {
        if layout.tag_shape.byte_size != 4
            || !layout.has_ordinal_case_tags()
            || layout.cases.len() != 2
            || layout.cases[0].fields.is_empty()
        {
            return Err("Alpha activation claim division layout does not match fixed ABI".into());
        }
        self.zero_local_words(destination, layout.shape.byte_size)?;
        self.code.push(Instruction::Imm(TEMP5, 0));
        self.local_address(destination)?;
        if layout.tag_byte_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.tag_byte_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.store_le_bytes(TEMP5, 4)?;
        self.load_place_u64(source, 0, TEMP5)?;
        self.load_place_u64(source, WORD_BYTES as u32, TEMP6)?;
        let fields = if is_split {
            layout.cases[0].fields.as_slice()
        } else {
            &layout.cases[0].fields[..1]
        };
        for field in fields {
            let len_offset = field
                .byte_offset
                .checked_add(8)
                .ok_or("Alpha activation claim division field offset overflow")?;
            self.store_place_u64(destination, field.byte_offset, TEMP5)?;
            self.store_place_u64(destination, len_offset, TEMP6)?;
        }
        Ok(())
    }

    fn emit_split_ieee_float(
        &mut self,
        src: Register,
        format: semantic_vocabulary::IeeeFloatFormat,
        sign_dst: Register,
        abs_dst: Register,
        masked_dst: Option<Register>,
    ) {
        match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                let fix_neg = self.label();
                let nonneg = self.label();
                let split_done = self.label();
                self.code.extend([
                    Instruction::Mov(SCRATCH, src),
                    Instruction::Imm(AUXILIARY, 0),
                    Instruction::JumpLess(SCRATCH, AUXILIARY, fix_neg),
                    Instruction::Jump(nonneg),
                    Instruction::Label(fix_neg),
                    Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Label(nonneg),
                    Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                ]);
                if let Some(masked) = masked_dst {
                    self.code.push(Instruction::Mov(masked, SCRATCH));
                }
                self.code.extend([
                    Instruction::Imm(sign_dst, 0),
                    Instruction::Mov(abs_dst, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 0x8000_0000u64),
                    Instruction::JumpLess(SCRATCH, RIGHT_SCRATCH, split_done),
                    Instruction::Imm(sign_dst, 1),
                    Instruction::Sub(abs_dst, RIGHT_SCRATCH),
                    Instruction::Label(split_done),
                ]);
            }
            semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                let is_neg = self.label();
                let split_done = self.label();
                if let Some(masked) = masked_dst {
                    self.code.push(Instruction::Mov(masked, src));
                }
                self.code.extend([
                    Instruction::Imm(sign_dst, 0),
                    Instruction::Mov(abs_dst, src),
                    Instruction::Imm(AUXILIARY, 0),
                    Instruction::JumpLess(src, AUXILIARY, is_neg),
                    Instruction::Jump(split_done),
                    Instruction::Label(is_neg),
                    Instruction::Imm(sign_dst, 1),
                    Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
                    Instruction::Add(abs_dst, RIGHT_SCRATCH),
                    Instruction::Label(split_done),
                ]);
            }
        }
    }

    fn emit_ieee_float_compare_split(
        &mut self,
        destination: Register,
        comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
        format: semantic_vocabulary::IeeeFloatFormat,
        mut left_sign: Register,
        mut left_abs: Register,
        mut right_sign: Register,
        mut right_abs: Register,
    ) {
        use semantic_vocabulary::IeeeFloatComparisonOperation as Relation;
        if matches!(comparison, Relation::Greater | Relation::GreaterOrEqual) {
            std::mem::swap(&mut left_sign, &mut right_sign);
            std::mem::swap(&mut left_abs, &mut right_abs);
        }
        let inf = match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => 0x7f80_0000u64,
            semantic_vocabulary::IeeeFloatFormat::Binary64 => 0x7ff0_0000_0000_0000u64,
        };
        let unordered = self.label();
        let equal_label = self.label();
        let done = self.label();
        // Either operand NaN (`inf < abs`) -> unordered.
        self.code.extend([
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, left_abs, unordered),
            Instruction::JumpLess(SCRATCH, right_abs, unordered),
        ]);
        // Both ordered: check `-0.0 == +0.0` or identical `(sign, abs)`.
        let check_right_zero = self.label();
        let check_same = self.label();
        let same_sign = self.label();
        let not_equal = self.label();
        self.code.extend([
            Instruction::JumpZero(left_abs, check_right_zero),
            Instruction::Jump(check_same),
            Instruction::Label(check_right_zero),
            Instruction::JumpZero(right_abs, equal_label),
            Instruction::Label(check_same),
            Instruction::JumpEqual(left_sign, right_sign, same_sign),
            Instruction::Jump(not_equal),
            Instruction::Label(same_sign),
            Instruction::JumpEqual(left_abs, right_abs, equal_label),
            Instruction::Label(not_equal),
        ]);
        match comparison {
            Relation::Equal => {
                self.code.extend([
                    Instruction::Imm(destination, 0),
                    Instruction::Jump(done),
                    Instruction::Label(equal_label),
                    Instruction::Imm(destination, 1),
                    Instruction::Jump(done),
                    Instruction::Label(unordered),
                    Instruction::Imm(destination, 0),
                    Instruction::Label(done),
                ]);
            }
            Relation::NotEqual => {
                self.code.extend([
                    Instruction::Imm(destination, 1),
                    Instruction::Jump(done),
                    Instruction::Label(equal_label),
                    Instruction::Imm(destination, 0),
                    Instruction::Jump(done),
                    Instruction::Label(unordered),
                    Instruction::Imm(destination, 1),
                    Instruction::Label(done),
                ]);
            }
            Relation::Less
            | Relation::LessOrEqual
            | Relation::Greater
            | Relation::GreaterOrEqual => {
                let non_strict =
                    matches!(comparison, Relation::LessOrEqual | Relation::GreaterOrEqual);
                let same_sign_ord = self.label();
                let both_pos = self.label();
                let is_less = self.label();
                self.code.extend([
                    Instruction::JumpEqual(left_sign, right_sign, same_sign_ord),
                    // Opposite signs and not both zero: left < right iff left_sign == 1.
                    Instruction::Mov(destination, left_sign),
                    Instruction::Jump(done),
                    Instruction::Label(same_sign_ord),
                    Instruction::JumpZero(left_sign, both_pos),
                    // Both negative: left < right iff right_abs < left_abs.
                    Instruction::JumpLess(right_abs, left_abs, is_less),
                    Instruction::Imm(destination, 0),
                    Instruction::Jump(done),
                    Instruction::Label(both_pos),
                    // Both positive: left < right iff left_abs < right_abs.
                    Instruction::JumpLess(left_abs, right_abs, is_less),
                    Instruction::Imm(destination, 0),
                    Instruction::Jump(done),
                    Instruction::Label(is_less),
                    Instruction::Imm(destination, 1),
                    Instruction::Jump(done),
                    Instruction::Label(equal_label),
                    Instruction::Imm(destination, u64::from(non_strict)),
                    Instruction::Jump(done),
                    Instruction::Label(unordered),
                    Instruction::Imm(destination, 0),
                    Instruction::Label(done),
                ]);
            }
        }
    }

    fn ieee_float_compare(
        &mut self,
        destination: ValueId,
        comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
        format: semantic_vocabulary::IeeeFloatFormat,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let expected_float = ClosedScalarType::IeeeFloat(format);
        for operand in [left, right] {
            if let Ok(idx) = self
                .value_types
                .binary_search_by_key(&operand, |&(id, _)| id)
                && self.value_types[idx].1 != expected_float
            {
                return Err("Alpha IeeeFloatCompare operand type mismatch".into());
            }
        }
        if let Ok(idx) = self
            .value_types
            .binary_search_by_key(&destination, |&(id, _)| id)
            && self.value_types[idx].1 != ClosedScalarType::Boolean
        {
            return Err("Alpha IeeeFloatCompare result must be Boolean".into());
        }
        self.emit_split_ieee_float(Value(left), format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(Value(right), format, TEMP3, TEMP4, None);
        self.emit_ieee_float_compare_split(
            Value(destination),
            comparison,
            format,
            TEMP1,
            TEMP2,
            TEMP3,
            TEMP4,
        );
        Ok(())
    }

    fn emit_ieee_float_classify_word(
        &mut self,
        format: semantic_vocabulary::IeeeFloatFormat,
        argument: ValueId,
        destination: Register,
    ) {
        let (min_normal, inf) = match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => (0x0080_0000u64, 0x7f80_0000u64),
            semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                (0x0010_0000_0000_0000u64, 0x7ff0_0000_0000_0000u64)
            }
        };
        // TEMP3 = sign (0 or 1), TEMP4 = abs_bits (0 <= abs_bits <= 0x7fff_ffff_ffff_ffff).
        self.emit_split_ieee_float(Value(argument), format, TEMP3, TEMP4, None);
        let is_zero = self.label();
        let is_subnormal = self.label();
        let is_normal = self.label();
        let is_inf = self.label();
        let pack_signed = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::JumpZero(TEMP4, is_zero),
            Instruction::Imm(SCRATCH, min_normal),
            Instruction::JumpLess(TEMP4, SCRATCH, is_subnormal),
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(TEMP4, SCRATCH, is_normal),
            Instruction::JumpEqual(TEMP4, SCRATCH, is_inf),
            // NaN: tag 0, upper 32 bits 0 (no sign payload).
            Instruction::Imm(destination, 0),
            Instruction::Jump(done),
            Instruction::Label(is_zero),
            Instruction::Imm(destination, 4),
            Instruction::Jump(pack_signed),
            Instruction::Label(is_subnormal),
            Instruction::Imm(destination, 3),
            Instruction::Jump(pack_signed),
            Instruction::Label(is_normal),
            Instruction::Imm(destination, 2),
            Instruction::Jump(pack_signed),
            Instruction::Label(is_inf),
            Instruction::Imm(destination, 1),
            Instruction::Label(pack_signed),
            Instruction::Imm(SCRATCH, 1u64 << 32),
            Instruction::Mul(TEMP3, SCRATCH),
            Instruction::Add(destination, TEMP3),
            Instruction::Label(done),
        ]);
    }

    fn ieee_float_classify(
        &mut self,
        destination: PlaceId,
        result_type: StructuralTypeId,
        format: semantic_vocabulary::IeeeFloatFormat,
        argument: ValueId,
        layout: &ConventionalSumLayout,
    ) -> Result<(), String> {
        let valid_layout = layout.shape == calling_conventions::ValueShape::integer(8, 4)
            && layout.tag_byte_offset == 0
            && layout.tag_shape == calling_conventions::ValueShape::integer(4, 4)
            && layout.has_ordinal_case_tags()
            && layout.cases.len() == 5
            && layout.cases[0].fields.is_empty()
            && layout.cases[1..].iter().all(|case| {
                matches!(
                    case.fields.as_slice(),
                    [field]
                        if field.byte_offset == 4
                            && field.shape == calling_conventions::ValueShape::integer(1, 1)
                )
            });
        if !valid_layout {
            return Err("Alpha IeeeFloatClassify layout does not match fixed 5-case ABI".into());
        }
        if let Some(resolver) = self.resolver.as_ref() {
            let decl = resolver
                .declaration(result_type)
                .map_err(|err| format!("unknown Alpha IeeeFloatClassify type: {err:?}"))?;
            if target_vocabulary::conventional_float_class_layout(decl).as_ref() != Some(layout) {
                return Err("Alpha IeeeFloatClassify declaration does not match FloatClass".into());
            }
        }
        if let Ok(idx) = self
            .value_types
            .binary_search_by_key(&argument, |&(id, _)| id)
            && self.value_types[idx].1 != ClosedScalarType::IeeeFloat(format)
        {
            return Err("Alpha IeeeFloatClassify argument type mismatch".into());
        }
        self.emit_ieee_float_classify_word(format, argument, TEMP5);
        self.store_place_u64(destination, 0, TEMP5)
    }

    fn float_result_policy(
        &mut self,
        destination: ValueId,
        format: semantic_vocabulary::IeeeFloatFormat,
        policy: terminal_psi::FloatResultPolicy,
    ) -> Result<(), String> {
        let expected_float = ClosedScalarType::IeeeFloat(format);
        let raw_result = policy.raw_result();
        for value in [raw_result, destination] {
            if let Ok(idx) = self.value_types.binary_search_by_key(&value, |&(id, _)| id)
                && self.value_types[idx].1 != expected_float
            {
                return Err("Alpha FloatResultPolicy float operand/result type mismatch".into());
            }
        }
        let inf = match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => 0x7f80_0000u64,
            semantic_vocabulary::IeeeFloatFormat::Binary64 => 0x7ff0_0000_0000_0000u64,
        };
        // TEMP3 = sign, TEMP4 = abs, TEMP5 = masked raw bits.
        self.emit_split_ieee_float(Value(raw_result), format, TEMP3, TEMP4, Some(TEMP5));
        match policy {
            terminal_psi::FloatResultPolicy::Trapping { .. } => {
                let finite = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, inf),
                    Instruction::JumpLess(TEMP4, SCRATCH, finite),
                    Instruction::Trap,
                    Instruction::Label(finite),
                    Instruction::Mov(Value(destination), TEMP5),
                ]);
            }
            terminal_psi::FloatResultPolicy::Saturating { eligible, .. } => {
                if let Ok(idx) = self
                    .value_types
                    .binary_search_by_key(&eligible, |&(id, _)| id)
                    && self.value_types[idx].1 != ClosedScalarType::Boolean
                {
                    return Err(
                        "Alpha FloatResultPolicy saturating eligibility must be Boolean".into(),
                    );
                }
                let check_inf = self.label();
                let saturate = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(Value(destination), TEMP5),
                    Instruction::JumpZero(Value(eligible), done),
                    Instruction::Label(check_inf),
                    Instruction::Imm(SCRATCH, inf),
                    Instruction::JumpEqual(TEMP4, SCRATCH, saturate),
                    Instruction::Jump(done),
                    Instruction::Label(saturate),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Sub(Value(destination), SCRATCH),
                    Instruction::Label(done),
                ]);
            }
        }
        Ok(())
    }

    fn nearest_ieee_float_arithmetic(
        &mut self,
        destination: ValueId,
        realization: target_vocabulary::NearestIeeeFloatArithmeticRealization,
        arguments: &[ValueId],
    ) -> Result<(), String> {
        use semantic_vocabulary::IeeeFloatComparisonOperation as Relation;
        use target_vocabulary::IeeeFloatArithmeticOperation as Op;

        if realization.x86_scalar_fma.is_some() {
            return Err("Alpha does not support x86 scalar FMA providers".into());
        }
        let format = realization.format;
        let expected_float = ClosedScalarType::IeeeFloat(format);
        let check_value_type = |value: ValueId, expected: ClosedScalarType, msg: &str| {
            if let Ok(idx) = self.value_types.binary_search_by_key(&value, |&(id, _)| id)
                && self.value_types[idx].1 != expected
            {
                return Err(msg.to_string());
            }
            Ok(())
        };
        let (min_normal, inf, sign_bit) = match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                (0x0080_0000u64, 0x7f80_0000u64, 0x8000_0000u64)
            }
            semantic_vocabulary::IeeeFloatFormat::Binary64 => (
                0x0010_0000_0000_0000u64,
                0x7ff0_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        match realization.operation {
            Op::IsNan | Op::IsInfinite | Op::IsFinite | Op::IsNormal | Op::IsSubnormal => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float predicate requires 1 argument".into());
                };
                check_value_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float predicate argument type mismatch",
                )?;
                check_value_type(
                    destination,
                    ClosedScalarType::Boolean,
                    "Alpha IEEE float predicate result must be Boolean",
                )?;
                self.emit_split_ieee_float(Value(argument), format, TEMP1, TEMP2, None);
                let is_true = self.label();
                let is_false = self.label();
                let done = self.label();
                match realization.operation {
                    Op::IsNan => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(SCRATCH, TEMP2, is_true),
                        ]);
                    }
                    Op::IsInfinite => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpEqual(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsFinite => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsNormal => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, min_normal),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_false),
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsSubnormal => {
                        self.code.extend([
                            Instruction::JumpZero(TEMP2, is_false),
                            Instruction::Imm(SCRATCH, min_normal),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    _ => unreachable!(),
                }
                self.code.extend([
                    Instruction::Label(is_false),
                    Instruction::Imm(Value(destination), 0),
                    Instruction::Jump(done),
                    Instruction::Label(is_true),
                    Instruction::Imm(Value(destination), 1),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            Op::Negate => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float negate requires 1 argument".into());
                };
                check_value_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float negate argument type mismatch",
                )?;
                check_value_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float negate result type mismatch",
                )?;
                self.emit_split_ieee_float(Value(argument), format, TEMP1, TEMP2, None);
                let set_neg = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(Value(destination), TEMP2),
                    Instruction::JumpZero(TEMP1, set_neg),
                    Instruction::Jump(done),
                    Instruction::Label(set_neg),
                    Instruction::Imm(SCRATCH, sign_bit),
                    Instruction::Add(Value(destination), SCRATCH),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            Op::Minimum | Op::Maximum => {
                let [left, right] = *arguments else {
                    return Err("Alpha IEEE float min/max requires 2 arguments".into());
                };
                check_value_type(
                    left,
                    expected_float,
                    "Alpha IEEE float min/max left operand type mismatch",
                )?;
                check_value_type(
                    right,
                    expected_float,
                    "Alpha IEEE float min/max right operand type mismatch",
                )?;
                check_value_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float min/max result type mismatch",
                )?;
                self.emit_split_ieee_float(Value(left), format, TEMP1, TEMP2, Some(TEMP5));
                self.emit_split_ieee_float(Value(right), format, TEMP3, TEMP4, Some(TEMP6));
                let relation = if realization.operation == Op::Minimum {
                    Relation::Less
                } else {
                    Relation::Greater
                };
                self.emit_ieee_float_compare_split(
                    TEMP7, relation, format, TEMP1, TEMP2, TEMP3, TEMP4,
                );
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(Value(destination), TEMP6),
                    Instruction::JumpZero(TEMP7, done),
                    Instruction::Mov(Value(destination), TEMP5),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            Op::Compare(relation) => {
                let [left, right] = *arguments else {
                    return Err("Alpha IEEE float compare requires 2 arguments".into());
                };
                self.ieee_float_compare(destination, relation, format, left, right)
            }
            Op::Classify => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float classify requires 1 argument".into());
                };
                check_value_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float classify argument type mismatch",
                )?;
                if let Ok(idx) = self
                    .value_types
                    .binary_search_by_key(&destination, |&(id, _)| id)
                {
                    let valid_u64 = matches!(
                        self.value_types[idx].1,
                        ClosedScalarType::Integer(int)
                            if int.sign() == IntegerSign::Unsigned && int.bits() == 64
                    );
                    if !valid_u64 {
                        return Err("Alpha IEEE float classify scalar result must be u64".into());
                    }
                }
                self.emit_ieee_float_classify_word(format, argument, Value(destination));
                Ok(())
            }
            other => Err(format!(
                "unsupported Alpha NearestIeeeFloatArithmetic operation {other:?}"
            )),
        }
    }

    fn sign_extend_scratch(&mut self, bits: u16) {
        if bits >= 64 {
            return;
        }
        let done = self.label();
        let modulus = 1u64 << bits;
        self.code.extend([
            Instruction::Imm(AUXILIARY, modulus / 2),
            Instruction::JumpLess(SCRATCH, AUXILIARY, done),
            Instruction::Imm(RIGHT_SCRATCH, modulus),
            Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
            Instruction::Label(done),
        ]);
    }

    fn load_le_bytes(
        &mut self,
        destination: ValueId,
        byte_size: u8,
        scalar_type: ClosedScalarType,
    ) -> Result<(), String> {
        let signed = matches!(
            scalar_type,
            ClosedScalarType::Integer(integer)
                if integer.as_checking().sign() == IntegerSign::Signed
        );
        self.load_le_bytes_to(Value(destination), byte_size, signed)
    }

    fn load_le_bytes_to(
        &mut self,
        destination: Register,
        byte_size: u8,
        signed: bool,
    ) -> Result<(), String> {
        match byte_size {
            8 => {
                self.code.push(Instruction::Load(destination, SCRATCH));
                Ok(())
            }
            1 => {
                self.code.push(Instruction::LoadByte(SCRATCH, SCRATCH));
                if signed {
                    self.sign_extend_scratch(8);
                }
                self.code.push(Instruction::Mov(destination, SCRATCH));
                Ok(())
            }
            2 | 4 => {
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Imm(TEMP2, 1),
                    Instruction::LoadByte(SCRATCH, TEMP1),
                ]);
                for byte in 1..byte_size {
                    self.code.extend([
                        Instruction::Add(TEMP1, TEMP2),
                        Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                        Instruction::Imm(AUXILIARY, 1u64 << (u32::from(byte) * 8)),
                        Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                if signed {
                    self.sign_extend_scratch(u16::from(byte_size) * 8);
                }
                self.code.push(Instruction::Mov(destination, SCRATCH));
                Ok(())
            }
            _ => Err(format!("unsupported Alpha load byte width {byte_size}")),
        }
    }

    fn store_le_bytes(&mut self, value: Register, byte_size: u8) -> Result<(), String> {
        match byte_size {
            8 => {
                self.code.push(Instruction::Store(SCRATCH, value));
                Ok(())
            }
            1 => {
                self.code.push(Instruction::StoreByte(SCRATCH, value));
                Ok(())
            }
            2 | 4 => {
                let modulus = 1u64 << (u32::from(byte_size) * 8);
                let nonneg = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Mov(TEMP2, value),
                    Instruction::Imm(AUXILIARY, u64::MAX),
                    Instruction::JumpLess(AUXILIARY, TEMP2, nonneg),
                    Instruction::Imm(RIGHT_SCRATCH, modulus),
                    Instruction::Add(TEMP2, RIGHT_SCRATCH),
                    Instruction::Label(nonneg),
                    Instruction::Imm(TEMP3, 1),
                    Instruction::Imm(TEMP4, 256),
                ]);
                for byte in 0..byte_size {
                    if byte > 0 {
                        self.code.extend([
                            Instruction::Div(TEMP2, TEMP4),
                            Instruction::Add(TEMP1, TEMP3),
                        ]);
                    }
                    self.code.push(Instruction::StoreByte(TEMP1, TEMP2));
                }
                Ok(())
            }
            _ => Err(format!("unsupported Alpha store byte width {byte_size}")),
        }
    }

    fn emit_structural_bindings(
        &mut self,
        bindings: &[LegalizedStructuralBinding],
        staging_offset: u8,
    ) -> Result<(), String> {
        if bindings.is_empty() {
            return Ok(());
        }
        let mut borrowed_writes: Vec<(PlaceId, Register)> = Vec::new();
        let mut borrowed_scalar_writes: Vec<(PlaceId, Register, Register)> = Vec::new();
        let mut owned_bindings: Vec<(&LegalizedStructuralBinding, u32)> = Vec::new();
        let mut next_staging = usize::from(FIRST_STAGING) + usize::from(staging_offset);
        for binding in bindings {
            let parameter = binding.semantic.parameter;
            let argument = &binding.semantic.argument;
            let kind = self
                .block_structural_params
                .binary_search_by_key(&parameter, |&(place, _)| place)
                .map(|pos| self.block_structural_params[pos].1)
                .map_err(|_| format!("unknown Alpha structural block parameter {parameter:?}"))?;
            match kind {
                BlockParamKind::Borrowed {
                    access,
                    structural_type,
                } => {
                    if matches!(
                        access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ) && (argument.access == StructuralAccess::SharedBorrow
                        || self
                            .readonly_param_places
                            .binary_search(&argument.place)
                            .is_ok())
                    {
                        return Err(
                            "Alpha cannot bind a shared borrow to a mutable block parameter".into(),
                        );
                    }
                    if next_staging >= 256 {
                        return Err("Alpha staging register bank exhausted".into());
                    }
                    let staging = Fixed(next_staging as u8);
                    next_staging += 1;
                    if !argument.path.is_empty() || !binding.indices.is_empty() {
                        self.resolve_local_path(argument.place, &argument.path, &binding.indices)?;
                    } else {
                        self.local_address(argument.place)?;
                        let deref_reference =
                            self.place_type(argument.place)
                                .ok()
                                .is_some_and(|root_type| {
                                    root_type != structural_type
                                        && self.resolver.as_ref().is_some_and(|resolver| {
                                            resolver.declaration(root_type).ok().is_some_and(
                                                |decl| {
                                                    matches!(
                                                        decl.shape,
                                                        StructuralTypeShape::Reference { .. }
                                                    )
                                                },
                                            )
                                        })
                                });
                        if deref_reference {
                            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
                        }
                    }
                    self.code.push(Instruction::Mov(staging, SCRATCH));
                    borrowed_writes.push((parameter, staging));
                }
                BlockParamKind::BorrowedScalar { access } => {
                    if matches!(
                        access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ) && (argument.access == StructuralAccess::SharedBorrow
                        || self
                            .readonly_param_places
                            .binary_search(&argument.place)
                            .is_ok())
                    {
                        return Err(
                            "Alpha cannot bind a shared borrow to a mutable scalar block parameter"
                                .into(),
                        );
                    }
                    if next_staging + 2 > 256 {
                        return Err("Alpha staging register bank exhausted".into());
                    }
                    let staging_addr = Fixed(next_staging as u8);
                    let staging_codec = Fixed((next_staging + 1) as u8);
                    next_staging += 2;
                    if argument.path.is_empty()
                        && binding.indices.is_empty()
                        && self.is_scalar_ref_descriptor(argument.place)
                    {
                        self.local_address(argument.place)?;
                        self.code.extend([
                            Instruction::Load(staging_addr, SCRATCH),
                            Instruction::Add(SCRATCH, STRIDE),
                            Instruction::Load(staging_codec, SCRATCH),
                        ]);
                    } else if self.try_resolve_scalar_ref_descriptor_prefix(
                        argument.place,
                        &argument.path,
                        &binding.indices,
                    )? {
                        self.code.extend([
                            Instruction::Load(staging_addr, SCRATCH),
                            Instruction::Add(SCRATCH, STRIDE),
                            Instruction::Load(staging_codec, SCRATCH),
                        ]);
                    } else {
                        let closed = if !argument.path.is_empty() || !binding.indices.is_empty() {
                            let projected = self.resolve_local_path(
                                argument.place,
                                &argument.path,
                                &binding.indices,
                            )?;
                            projected
                                .leaf_scalar
                                .ok_or("Alpha borrowed scalar block argument is not a scalar")?
                        } else {
                            self.local_address(argument.place)?;
                            self.scalar_type_for_place(argument.place)?
                        };
                        let codec = scalar_codec_for_closed(closed)?;
                        self.code.extend([
                            Instruction::Mov(staging_addr, SCRATCH),
                            Instruction::Imm(staging_codec, codec),
                        ]);
                    }
                    borrowed_scalar_writes.push((parameter, staging_addr, staging_codec));
                }
                BlockParamKind::Owned { byte_size } => {
                    owned_bindings.push((binding, byte_size));
                }
            }
        }
        if owned_bindings.len() == 1 {
            let (binding, byte_size) = owned_bindings[0];
            let parameter = binding.semantic.parameter;
            let argument = &binding.semantic.argument;
            if byte_size > 0
                && !(parameter == argument.place
                    && argument.path.is_empty()
                    && binding.indices.is_empty())
            {
                if !argument.path.is_empty() || !binding.indices.is_empty() {
                    self.resolve_local_path(argument.place, &argument.path, &binding.indices)?;
                } else {
                    self.local_address(argument.place)?;
                }
                self.code.push(Instruction::Mov(TEMP2, SCRATCH));
                self.local_address(parameter)?;
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                self.emit_copy_ptr_bytes(byte_size);
            }
        } else if owned_bindings.len() >= 2 {
            let mut staged: Vec<(PlaceId, usize, u32)> = Vec::with_capacity(owned_bindings.len());
            let mut scratch_cursor = 0usize;
            for (binding, byte_size) in owned_bindings {
                if byte_size == 0 {
                    continue;
                }
                let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
                if scratch_cursor + words > self.owned_binding_scratch_words {
                    return Err("Alpha owned structural binding scratch exhausted".into());
                }
                let scratch_slot = self.owned_binding_scratch_base + scratch_cursor;
                scratch_cursor += words;
                let argument = &binding.semantic.argument;
                if !argument.path.is_empty() || !binding.indices.is_empty() {
                    self.resolve_local_path(argument.place, &argument.path, &binding.indices)?;
                } else {
                    self.local_address(argument.place)?;
                }
                self.code.extend([
                    Instruction::Mov(TEMP2, SCRATCH),
                    Instruction::LocalAddress(scratch_slot),
                    Instruction::Mov(TEMP1, SCRATCH),
                ]);
                self.emit_copy_ptr_bytes(byte_size);
                staged.push((binding.semantic.parameter, scratch_slot, byte_size));
            }
            for (parameter, scratch_slot, byte_size) in staged {
                self.code.extend([
                    Instruction::LocalAddress(scratch_slot),
                    Instruction::Mov(TEMP2, SCRATCH),
                ]);
                self.local_address(parameter)?;
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                self.emit_copy_ptr_bytes(byte_size);
            }
        }
        for (parameter, staging) in borrowed_writes {
            self.raw_local_slot_address(parameter)?;
            self.code.push(Instruction::Store(SCRATCH, staging));
        }
        for (parameter, staging_addr, staging_codec) in borrowed_scalar_writes {
            self.local_address(parameter)?;
            self.code.extend([
                Instruction::Store(SCRATCH, staging_addr),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, staging_codec),
            ]);
        }
        Ok(())
    }

    fn successor(&mut self, successor: &LegalizedScalarSuccessor) -> Result<(), String> {
        for (_, cleanup) in &successor.cleanup_calls {
            self.call(cleanup, None, None)?;
        }
        if !successor.structural_bindings.is_empty() {
            self.emit_structural_bindings(&successor.structural_bindings, 0)?;
        }
        self.parallel_copy(
            successor
                .bindings
                .iter()
                .map(|binding| Ok((Value(binding.parameter), Value(binding.argument)))),
        )?;
        self.code.push(Instruction::Jump(Label::Block(
            self.machine,
            successor.target,
        )));
        Ok(())
    }

    // Read all sources before writing any destinations, including for cycles.
    fn parallel_copy(
        &mut self,
        copies: impl ExactSizeIterator<Item = Result<(Register, Register), String>>,
    ) -> Result<(), String> {
        if copies.len() > 256 - usize::from(FIRST_STAGING) {
            return Err("Alpha staging register bank exhausted".into());
        }
        let mut writes = Vec::with_capacity(copies.len());
        for (index, copy) in copies.enumerate() {
            let (destination, source) = copy?;
            let scratch = Fixed(FIRST_STAGING + index as u8);
            self.code.push(Instruction::Mov(scratch, source));
            writes.push(Instruction::Mov(destination, scratch));
        }
        self.code.extend(writes);
        Ok(())
    }

    fn call(
        &mut self,
        call: &LegalizedScalarCall,
        result: Option<ValueId>,
        next: Option<&Terminator>,
    ) -> Result<(), String> {
        let (direct_callee, indirect_callee) = match call.target {
            NativeCallTarget::Machine(callee) => (Some(callee), None),
            NativeCallTarget::Callable { callee, .. } => {
                self.uses_indirect_dispatch = true;
                (None, Some(callee))
            }
        };
        if call.suspension_crossing.is_some()
            || (result.is_some() && call.structural_result.is_some())
            || !call.claim_transfers.is_empty()
            || !call.access_bindings.is_empty()
            || call
                .crash_continuations
                .iter()
                .any(|route| route.cause != CrashCause::Trap)
            || call.stored_plan_placements(CallingPolicy::Alpha).is_none()
        {
            return Err("unsupported Alpha call contract".into());
        }
        let call_result = alpha_result_passing(call.result_placement.as_ref())?;
        let mut max_stack_end = 0u64;
        for operand in &call.arguments {
            let home = match operand {
                Argument::Scalar { placement, .. } => Some(argument(placement)?),
                Argument::Structural { target, .. } => match target.access {
                    StructuralAccess::Owned if target.shape.class == ValueClass::Integer => {
                        match owned_argument(&target.destination)? {
                            OwnedArgPassing::ZeroSized => None,
                            OwnedArgPassing::DirectWord { home, .. }
                            | OwnedArgPassing::IndirectCopy { home, .. } => Some(home),
                        }
                    }
                    StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
                        if matches!(
                            target.shape.class,
                            ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference
                        ) =>
                    {
                        Some(borrowed_argument(&target.destination)?)
                    }
                    _ => None,
                },
            };
            if let Some(ArgHome::Stack(offset)) = home {
                let end = u64::from(offset)
                    .checked_add(WORD_BYTES)
                    .ok_or("Alpha outgoing stack argument offset overflow")?;
                max_stack_end = max_stack_end.max(end);
            }
        }
        let outgoing_stack_bytes = max_stack_end
            .checked_add(15)
            .map(|value| value & !15u64)
            .ok_or("Alpha outgoing stack area overflow")?;

        let mut writes = Vec::with_capacity(ALPHA_ARGUMENT_REGISTERS.len());
        let mut reg_staging_index = 0u8;
        let mut has_structural_args = false;
        let mut descriptor_cursor = 0usize;
        let mut copy_cursor = 0usize;
        let stage_outgoing = |selector: &mut Self,
                              home: ArgHome,
                              source: Register,
                              reg_index: &mut u8,
                              writes: &mut Vec<Instruction>|
         -> Result<(), String> {
            match home {
                ArgHome::Register(destination) => {
                    if usize::from(*reg_index) >= 256 - usize::from(FIRST_STAGING) {
                        return Err("Alpha staging register bank exhausted".into());
                    }
                    let staging = Fixed(FIRST_STAGING + *reg_index);
                    *reg_index += 1;
                    selector.code.push(Instruction::Mov(staging, source));
                    writes.push(Instruction::Mov(destination, staging));
                }
                ArgHome::Stack(offset) => {
                    let disp = outgoing_stack_bytes
                        .checked_sub(WORD_BYTES)
                        .and_then(|top| top.checked_sub(u64::from(offset)))
                        .ok_or("Alpha outgoing stack argument offset out of range")?;
                    selector.code.extend([
                        Instruction::Mov(TEMP1, source),
                        Instruction::Imm(SCRATCH, disp),
                        Instruction::Add(SCRATCH, FRAME),
                        Instruction::Store(SCRATCH, TEMP1),
                    ]);
                }
            }
            Ok(())
        };
        for operand in &call.arguments {
            match operand {
                Argument::Scalar { source, placement } => {
                    let home = argument(placement)?;
                    stage_outgoing(
                        self,
                        home,
                        Value(source.value),
                        &mut reg_staging_index,
                        &mut writes,
                    )?;
                }
                Argument::Structural {
                    semantic,
                    target,
                    indices,
                } => {
                    has_structural_args = true;
                    if target.opened_referent.is_some() {
                        return Err(format!(
                            "Alpha does not support opened-referent structural argument {:?}",
                            semantic.place
                        ));
                    }
                    let resolve_arg_address = |selector: &mut Self| -> Result<(), String> {
                        if !semantic.path.is_empty() || !indices.is_empty() {
                            selector.resolve_local_path(semantic.place, &semantic.path, indices)?;
                        } else {
                            selector.local_address(semantic.place)?;
                            let deref_reference = selector
                                .place_type(semantic.place)
                                .ok()
                                .is_some_and(|root_type| {
                                    root_type != target.structural_type
                                        && selector.resolver.as_ref().is_some_and(|resolver| {
                                            resolver.declaration(root_type).ok().is_some_and(
                                                |decl| {
                                                    matches!(
                                                        decl.shape,
                                                        StructuralTypeShape::Reference { .. }
                                                    )
                                                },
                                            )
                                        })
                                });
                            if deref_reference {
                                selector.code.push(Instruction::Load(SCRATCH, SCRATCH));
                            }
                            if target.source_byte_offset != 0 {
                                selector.code.extend([
                                    Instruction::Imm(
                                        RIGHT_SCRATCH,
                                        u64::from(target.source_byte_offset),
                                    ),
                                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                                ]);
                            }
                        }
                        Ok(())
                    };
                    match target.access {
                        StructuralAccess::Owned if target.shape.class == ValueClass::Integer => {
                            match owned_argument(&target.destination)? {
                                OwnedArgPassing::ZeroSized => {}
                                OwnedArgPassing::DirectWord { home, byte_size } => {
                                    resolve_arg_address(self)?;
                                    self.load_packed_bytes_to(AUXILIARY, byte_size)?;
                                    stage_outgoing(
                                        self,
                                        home,
                                        AUXILIARY,
                                        &mut reg_staging_index,
                                        &mut writes,
                                    )?;
                                }
                                OwnedArgPassing::IndirectCopy { home, byte_size } => {
                                    let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
                                    if copy_cursor + words > self.call_copy_words {
                                        return Err(
                                            "Alpha owned call copy scratch bank exhausted".into()
                                        );
                                    }
                                    let slot_word = self.call_copy_base + copy_cursor;
                                    copy_cursor += words;
                                    resolve_arg_address(self)?;
                                    self.code.extend([
                                        Instruction::Mov(TEMP2, SCRATCH),
                                        Instruction::LocalAddress(slot_word),
                                        Instruction::Mov(TEMP1, SCRATCH),
                                    ]);
                                    self.emit_copy_ptr_bytes(byte_size);
                                    self.code.push(Instruction::LocalAddress(slot_word));
                                    stage_outgoing(
                                        self,
                                        home,
                                        SCRATCH,
                                        &mut reg_staging_index,
                                        &mut writes,
                                    )?;
                                }
                            }
                        }
                        StructuralAccess::SharedBorrow
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                            if matches!(
                                target.shape.class,
                                ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference
                            ) =>
                        {
                            if matches!(
                                target.access,
                                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                            ) && self
                                .readonly_param_places
                                .binary_search(&semantic.place)
                                .is_ok()
                            {
                                return Err(
                                    "Alpha cannot pass a shared parameter as a mutable borrow"
                                        .into(),
                                );
                            }
                            let home = borrowed_argument(&target.destination)?;
                            if target.shape.class == ValueClass::BorrowedScalarReference {
                                if semantic.path.is_empty()
                                    && indices.is_empty()
                                    && self.is_scalar_ref_descriptor(semantic.place)
                                {
                                    self.local_address(semantic.place)?;
                                } else if self.try_resolve_scalar_ref_descriptor_prefix(
                                    semantic.place,
                                    &semantic.path,
                                    indices,
                                )? {
                                } else {
                                    let closed = if !semantic.path.is_empty() || !indices.is_empty()
                                    {
                                        let projected = self.resolve_local_path(
                                            semantic.place,
                                            &semantic.path,
                                            indices,
                                        )?;
                                        projected.leaf_scalar.ok_or(
                                            "Alpha borrowed scalar argument is not a scalar",
                                        )?
                                    } else {
                                        self.local_address(semantic.place)?;
                                        if target.source_byte_offset != 0 {
                                            self.code.extend([
                                                Instruction::Imm(
                                                    RIGHT_SCRATCH,
                                                    u64::from(target.source_byte_offset),
                                                ),
                                                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                                            ]);
                                        }
                                        self.scalar_type_for_place(semantic.place)?
                                    };
                                    let codec = scalar_codec_for_closed(closed)?;
                                    if descriptor_cursor >= self.call_descriptor_count {
                                        return Err(
                                            "Alpha call descriptor scratch bank exhausted".into()
                                        );
                                    }
                                    let slot_word =
                                        self.call_descriptor_base + descriptor_cursor * 2;
                                    descriptor_cursor += 1;
                                    self.code.extend([
                                        Instruction::Mov(TEMP1, SCRATCH),
                                        Instruction::LocalAddress(slot_word),
                                        Instruction::Store(SCRATCH, TEMP1),
                                        Instruction::Mov(TEMP2, SCRATCH),
                                        Instruction::Add(TEMP2, STRIDE),
                                        Instruction::Imm(AUXILIARY, codec),
                                        Instruction::Store(TEMP2, AUXILIARY),
                                    ]);
                                }
                            } else {
                                resolve_arg_address(self)?;
                                if let Some(length) = target.fixed_array_length {
                                    if descriptor_cursor >= self.call_descriptor_count {
                                        return Err(
                                            "Alpha call descriptor scratch bank exhausted".into()
                                        );
                                    }
                                    let slot_word =
                                        self.call_descriptor_base + descriptor_cursor * 2;
                                    descriptor_cursor += 1;
                                    self.code.extend([
                                        Instruction::Mov(TEMP1, SCRATCH),
                                        Instruction::LocalAddress(slot_word),
                                        Instruction::Store(SCRATCH, TEMP1),
                                        Instruction::Mov(TEMP2, SCRATCH),
                                        Instruction::Add(TEMP2, STRIDE),
                                        Instruction::Imm(AUXILIARY, length),
                                        Instruction::Store(TEMP2, AUXILIARY),
                                    ]);
                                }
                            }
                            stage_outgoing(
                                self,
                                home,
                                SCRATCH,
                                &mut reg_staging_index,
                                &mut writes,
                            )?;
                        }
                        _ => {
                            return Err(format!(
                                "Alpha cannot pass {:?} ({:?}) structural argument {:?}",
                                target.access, target.shape.class, semantic.place
                            ));
                        }
                    }
                }
            }
        }
        let indirect_callee_staging = if let Some(callee_value) = indirect_callee {
            if usize::from(reg_staging_index) >= 256 - usize::from(FIRST_STAGING) {
                return Err("Alpha staging register bank exhausted".into());
            }
            let staging = Fixed(FIRST_STAGING + reg_staging_index);
            self.code
                .push(Instruction::Mov(staging, Value(callee_value)));
            Some(staging)
        } else {
            None
        };
        self.code.extend(writes);
        if let Some(structural_result) = &call.structural_result
            && matches!(call_result, AlphaResultPassing::IndirectSret { .. })
        {
            self.local_address(structural_result.place)?;
            self.code.push(Instruction::Mov(RESULT, SCRATCH));
        }
        // Never tear down the caller frame before a call carrying borrowed
        // pointers, caller-owned indirect argument copies, outgoing stack
        // arguments, indirect dispatch, or structural results.
        let tail = direct_callee.is_some()
            && outgoing_stack_bytes == 0
            && !has_structural_args
            && call.structural_result.is_none()
            && match next {
                Some(Terminator::Return(returned)) => match returned.value {
                    Returned::Value { value, .. } => result == Some(value),
                    Returned::Unit => result.is_none(),
                    _ => false,
                },
                _ => false,
            };
        if let Some(callee) = direct_callee
            && tail
        {
            self.code.extend([
                Instruction::LeaveFrame,
                Instruction::Jump(Label::Function(callee)),
            ]);
        } else {
            if outgoing_stack_bytes != 0 {
                self.code.extend([
                    Instruction::Imm(SCRATCH, outgoing_stack_bytes),
                    Instruction::Add(FRAME, SCRATCH),
                ]);
            }
            if let Some(staging) = indirect_callee_staging {
                self.code.extend([
                    Instruction::Mov(AUXILIARY, staging),
                    Instruction::Call(Label::IndirectDispatch),
                ]);
            } else if let Some(callee) = direct_callee {
                self.code.push(Instruction::Call(Label::Function(callee)));
            }
            if outgoing_stack_bytes != 0 {
                self.code.extend([
                    Instruction::Imm(SCRATCH, outgoing_stack_bytes),
                    Instruction::Sub(FRAME, SCRATCH),
                ]);
            }
            if let Some(value) = result {
                self.code.push(Instruction::Mov(Value(value), RESULT));
            } else if let Some(structural_result) = &call.structural_result
                && matches!(call_result, AlphaResultPassing::DirectWord { .. })
            {
                self.local_address(structural_result.place)?;
                self.code.push(Instruction::Store(SCRATCH, RESULT));
            }
        }
        Ok(())
    }
}

fn scalar_codec_for_closed(scalar: ClosedScalarType) -> Result<u64, String> {
    runtime_abi::ScalarStorageCodec::from_closed_scalar(scalar)
        .and_then(runtime_abi::ScalarStorageCodec::encode)
        .ok_or_else(|| format!("unsupported Alpha scalar storage codec for {scalar:?}"))
}

fn scalar_storage_byte_size(scalar: ClosedScalarType) -> Result<u8, String> {
    let codec = runtime_abi::ScalarStorageCodec::from_closed_scalar(scalar)
        .ok_or_else(|| format!("unsupported Alpha primitive local scalar {scalar:?}"))?;
    let byte_size = codec.byte_size();
    if matches!(byte_size, 1 | 2 | 4 | 8) {
        Ok(byte_size)
    } else {
        Err(format!(
            "unsupported Alpha primitive local byte width {byte_size}"
        ))
    }
}

#[cfg(test)]
#[path = "selection/tests.rs"]
mod tests;
