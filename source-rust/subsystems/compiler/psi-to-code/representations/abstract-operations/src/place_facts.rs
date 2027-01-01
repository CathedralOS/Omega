// Dense per-place layout, register-class, and address-escape facts attached to
// `AbstractFunction` directly from Terminal Psi, plus exact provenance origin
// maps carried when target-neutral acyclic call inlining splices callee
// operations, edges, and blocks into a caller.

use semantic_vocabulary::{IeeeFloatFormat, PlaceId, ScalarType, StructuralTypeId};
use terminal_psi::{
    ArrayExtent, RecordFieldValue, StructuralAccess, StructuralFieldType,
    StructuralTypeDeclaration, StructuralTypeShape,
};

use crate::{
    AbstractBoundaryResult, AbstractCallTarget, AbstractFunction, AbstractFunctionResult,
    AbstractOperation, AbstractStructuralCallResult,
};

pub use operation_operands::place_facts::{
    InlinedBlockOrigin, InlinedEdgeOrigin, InlinedObligationOrigin, InlinedOperationOrigin,
    InlinedProvenanceOrigins, InlinedValueOrigin, PlaceFact, PlaceRegisterClass,
};

fn scalar_layout(scalar: ScalarType) -> (u32, u16) {
    match scalar {
        ScalarType::UnsizedBoolean => (1, 1),
        ScalarType::BooleanBits(width) => {
            let bytes = (width.bits().div_ceil(8) as u32)
                .next_power_of_two()
                .clamp(1, 16);
            (bytes, bytes as u16)
        }
        ScalarType::Integer(integer) => {
            let bits = match integer.width() {
                Some(semantic_vocabulary::IntegerWidth::Bits(bits)) => bits,
                Some(semantic_vocabulary::IntegerWidth::Parameter(_)) | None => 64,
            };
            let bytes = (bits.div_ceil(8) as u32).next_power_of_two().clamp(1, 16);
            (bytes, bytes as u16)
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => (4, 4),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) | ScalarType::Callable(_) => (8, 8),
    }
}

fn find_structural_type(
    structural_types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    terminal_psi::find_structural_type(structural_types, id)
}

pub fn classify_structural_type(
    structural_types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> (u32, u16, PlaceRegisterClass) {
    classify_structural_type_depth(structural_types, id, 0)
}

fn classify_structural_type_depth(
    structural_types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
    depth: u32,
) -> (u32, u16, PlaceRegisterClass) {
    if depth >= 16 {
        return (0, 1, PlaceRegisterClass::Aggregate);
    }
    let Some(decl) = find_structural_type(structural_types, id) else {
        return (0, 1, PlaceRegisterClass::Aggregate);
    };
    match &decl.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => {
            let (byte_size, alignment) = scalar_layout(*scalar);
            (byte_size, alignment, PlaceRegisterClass::Scalar(*scalar))
        }
        StructuralTypeShape::FixedArray { element, length } => {
            let ArrayExtent::Literal(count) = *length else {
                return (0, 1, PlaceRegisterClass::Aggregate);
            };
            let (elem_size, elem_align, elem_class) =
                classify_structural_type_depth(structural_types, *element, depth + 1);
            let Some(total_size) = u32::try_from(count)
                .ok()
                .and_then(|element_count| element_count.checked_mul(elem_size))
            else {
                return (0, 1, PlaceRegisterClass::Aggregate);
            };
            let register_class = if matches!(elem_class, PlaceRegisterClass::Scalar(_)) {
                match total_size {
                    16 => PlaceRegisterClass::Vector128,
                    32 => PlaceRegisterClass::Vector256,
                    64 => PlaceRegisterClass::Vector512,
                    _ => PlaceRegisterClass::Aggregate,
                }
            } else {
                PlaceRegisterClass::Aggregate
            };
            let align = match register_class {
                PlaceRegisterClass::Vector128 => elem_align.max(16),
                PlaceRegisterClass::Vector256 => elem_align.max(32),
                PlaceRegisterClass::Vector512 => elem_align.max(64),
                PlaceRegisterClass::Scalar(_) | PlaceRegisterClass::Aggregate => elem_align,
            };
            (total_size, align, register_class)
        }
        StructuralTypeShape::Record { fields, .. } => {
            let mut runtime_fields = fields.iter().filter(|field| !field.relevance.is_erased());
            let Some(only_field) = runtime_fields.next() else {
                return (0, 1, PlaceRegisterClass::Aggregate);
            };
            if runtime_fields.next().is_some() {
                return (0, 1, PlaceRegisterClass::Aggregate);
            }
            match &only_field.field_type {
                StructuralFieldType::Scalar(scalar) => {
                    let (byte_size, alignment) = scalar_layout(*scalar);
                    (byte_size, alignment, PlaceRegisterClass::Aggregate)
                }
                StructuralFieldType::IeeeFloat(format) => {
                    let scalar = ScalarType::IeeeFloat(*format);
                    let (byte_size, alignment) = scalar_layout(scalar);
                    (byte_size, alignment, PlaceRegisterClass::Aggregate)
                }
                StructuralFieldType::Structural(inner_id) => {
                    let (byte_size, alignment, inner_class) =
                        classify_structural_type_depth(structural_types, *inner_id, depth + 1);
                    let register_class = if inner_class.is_vector() {
                        inner_class
                    } else {
                        PlaceRegisterClass::Aggregate
                    };
                    (byte_size, alignment, register_class)
                }
                StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => (0, 1, PlaceRegisterClass::Aggregate),
            }
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => (0, 1, PlaceRegisterClass::Aggregate),
    }
}

/// Precomputed `(byte_size, alignment, PlaceRegisterClass)` table indexed by
/// `StructuralTypeDeclaration` position so per-machine `PlaceFact` construction
/// resolves structural types in O(1) without recursive rescans.
pub struct PlaceTypeClassificationTable {
    dense: bool,
    sorted_ids: Vec<(StructuralTypeId, usize)>,
    entries: Vec<(u32, u16, PlaceRegisterClass)>,
}

impl PlaceTypeClassificationTable {
    pub fn new(structural_types: &[StructuralTypeDeclaration]) -> Self {
        let dense = structural_types
            .iter()
            .enumerate()
            .all(|(position, declaration)| declaration.id.get() == (position as u64) + 1);
        let sorted_ids = if dense {
            Vec::new()
        } else {
            let mut pairs: Vec<(StructuralTypeId, usize)> = structural_types
                .iter()
                .enumerate()
                .map(|(position, declaration)| (declaration.id, position))
                .collect();
            if !pairs.is_sorted_by_key(|&(id, _)| id) {
                pairs.sort_unstable_by_key(|&(id, _)| id);
            }
            pairs
        };
        let entries = structural_types
            .iter()
            .map(|declaration| classify_structural_type(structural_types, declaration.id))
            .collect();
        Self {
            dense,
            sorted_ids,
            entries,
        }
    }

    #[inline]
    fn classify(&self, structural_type: StructuralTypeId) -> (u32, u16, PlaceRegisterClass) {
        if self.dense {
            if let Some(slot) = (structural_type.get() as usize).checked_sub(1)
                && let Some(&entry) = self.entries.get(slot)
            {
                return entry;
            }
            return (0, 1, PlaceRegisterClass::Aggregate);
        }
        self.sorted_ids
            .binary_search_by_key(&structural_type, |&(candidate, _)| candidate)
            .ok()
            .map_or((0, 1, PlaceRegisterClass::Aggregate), |position| {
                self.entries[self.sorted_ids[position].1]
            })
    }
}

/// Reusable scratch buffers for `compute_function_place_facts_with_table`.
#[derive(Default)]
pub struct PlaceFactsScratch {
    facts: Vec<PlaceFact>,
    place_slots: Vec<u32>,
    escaped_places: Vec<PlaceId>,
    owned_call_arguments: Vec<PlaceId>,
    shared_ref_sources: Vec<(PlaceId, PlaceId)>,
    field_shared_ref_sources: Vec<(PlaceId, PlaceId)>,
    newly_escaped: Vec<PlaceId>,
}

/// Computes the dense sorted `PlaceFact` table for `function` from its
/// structural declarations and operations. Exhaustive over all 104
/// `AbstractOperation` variants (zero wildcard arms).
pub fn compute_function_place_facts(
    function: &AbstractFunction,
    structural_types: &[StructuralTypeDeclaration],
) -> std::sync::Arc<[PlaceFact]> {
    let mut scratch = PlaceFactsScratch::default();
    compute_function_place_facts_inner(
        function,
        structural_types,
        &mut scratch,
        |structural_type| classify_structural_type(structural_types, structural_type),
    )
}

/// Computes the dense sorted `PlaceFact` table for `function` using a
/// module-wide precomputed `PlaceTypeClassificationTable` and reusable worker scratch.
pub fn compute_function_place_facts_with_table(
    function: &AbstractFunction,
    structural_types: &[StructuralTypeDeclaration],
    type_table: &PlaceTypeClassificationTable,
    scratch: &mut PlaceFactsScratch,
) -> std::sync::Arc<[PlaceFact]> {
    compute_function_place_facts_inner(function, structural_types, scratch, |structural_type| {
        type_table.classify(structural_type)
    })
}

fn compute_function_place_facts_inner(
    function: &AbstractFunction,
    structural_types: &[StructuralTypeDeclaration],
    scratch: &mut PlaceFactsScratch,
    classify: impl Fn(StructuralTypeId) -> (u32, u16, PlaceRegisterClass),
) -> std::sync::Arc<[PlaceFact]> {
    let PlaceFactsScratch {
        facts,
        place_slots,
        escaped_places,
        owned_call_arguments,
        shared_ref_sources,
        field_shared_ref_sources,
        newly_escaped,
    } = scratch;
    facts.clear();
    place_slots.clear();
    escaped_places.clear();
    owned_call_arguments.clear();
    shared_ref_sources.clear();
    field_shared_ref_sources.clear();
    const INLINE_PLACE_LIMIT: usize = 16;
    const EMPTY_PLACE_SLOT: u32 = u32::MAX;

    let hash_place = |place: PlaceId| -> u64 {
        let mut mixed = place.get().wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed ^ (mixed >> 27)
    };
    let rebuild_slots = |facts: &[PlaceFact], slots: &mut Vec<u32>, target_len: usize| {
        slots.clear();
        slots.resize(target_len, EMPTY_PLACE_SLOT);
        let mask = target_len - 1;
        for (row, entry) in facts.iter().enumerate() {
            let mut cursor = (hash_place(entry.place) as usize) & mask;
            while slots[cursor] != EMPTY_PLACE_SLOT {
                cursor = (cursor + 1) & mask;
            }
            slots[cursor] = u32::try_from(row).expect("place fact count fits in u32");
        }
    };

    let mut register = |place: PlaceId,
                        structural_type: StructuralTypeId,
                        escapes_address: bool| {
        let existing_index = if !place_slots.is_empty() {
            let mask = place_slots.len() - 1;
            let mut cursor = (hash_place(place) as usize) & mask;
            loop {
                let slot = place_slots[cursor];
                if slot == EMPTY_PLACE_SLOT {
                    break None;
                }
                let row = slot as usize;
                if facts[row].place == place {
                    break Some(row);
                }
                cursor = (cursor + 1) & mask;
            }
        } else {
            facts.iter().position(|entry| entry.place == place)
        };
        if let Some(row) = existing_index {
            facts[row].escapes_address |= escapes_address;
            return;
        }
        let (byte_size, alignment, reg_class) = classify(structural_type);
        let next_row = facts.len();
        facts.push(PlaceFact {
            place,
            structural_type,
            byte_size,
            alignment,
            reg_class,
            escapes_address,
        });
        if place_slots.is_empty() {
            if facts.len() > INLINE_PLACE_LIMIT {
                let target_len = (facts.len() * 2).next_power_of_two().max(64);
                rebuild_slots(facts, place_slots, target_len);
            }
        } else if facts.len() * 2 >= place_slots.len() {
            let target_len = place_slots.len() * 2;
            rebuild_slots(facts, place_slots, target_len);
        } else {
            let mask = place_slots.len() - 1;
            let mut cursor = (hash_place(place) as usize) & mask;
            while place_slots[cursor] != EMPTY_PLACE_SLOT {
                cursor = (cursor + 1) & mask;
            }
            place_slots[cursor] = u32::try_from(next_row).expect("place fact count fits in u32");
        }
    };

    for parameter in function.structural_parameters.iter() {
        let escapes = parameter.access != StructuralAccess::Owned;
        register(parameter.place, parameter.structural_type, escapes);
    }
    if let AbstractFunctionResult::Structural(result) = &function.result {
        register(result.place, result.structural_type, false);
    }
    for block in &function.blocks {
        for parameter in &block.structural_parameters {
            let escapes = parameter.access != StructuralAccess::Owned;
            register(parameter.place, parameter.structural_type, escapes);
        }
    }

    for block in &function.blocks {
        for operation in &block.operations {
            match operation {
                AbstractOperation::EstablishRecord { result, .. }
                | AbstractOperation::EstablishCase { result, .. }
                | AbstractOperation::EstablishScalarArray { result, .. }
                | AbstractOperation::EstablishStructuralArray { result, .. }
                | AbstractOperation::EstablishZeroedStructural { result, .. }
                | AbstractOperation::EstablishStructuralLocal { result, .. }
                | AbstractOperation::EstablishPrimitiveLocal { result, .. }
                | AbstractOperation::PackedIntegerUnary { result, .. }
                | AbstractOperation::PackedIntegerBinary { result, .. }
                | AbstractOperation::PackedIntegerTernary { result, .. }
                | AbstractOperation::PackedFloatUnary { result, .. }
                | AbstractOperation::PackedFloatBinary { result, .. }
                | AbstractOperation::PackedFloatTernary { result, .. }
                | AbstractOperation::StructuralLeafCopy { result, .. }
                | AbstractOperation::MoveStructuralField { result, .. }
                | AbstractOperation::MoveStructuralValue { result, .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { result, .. }
                | AbstractOperation::EstablishNativeCodeLayout { result, .. }
                | AbstractOperation::EstablishActivationClaim { result, .. }
                | AbstractOperation::SplitActivationClaim { result, .. }
                | AbstractOperation::MergeActivationClaim { result, .. }
                | AbstractOperation::TransformContent { result, .. } => {
                    register(result.place, result.structural_type, false);
                }
                AbstractOperation::EstablishElementView {
                    result,
                    source,
                    region,
                    ..
                } => {
                    register(result.place, result.structural_type, false);
                    let is_plain_shared = source.access == StructuralAccess::SharedBorrow
                        && *region == terminal_psi::ElementViewRegion::WholeCollection
                        && source.path.iter().all(|seg| {
                            matches!(seg, terminal_psi::StructuralPathSegment::Field(_))
                        });
                    if is_plain_shared {
                        shared_ref_sources.push((result.place, source.place));
                    } else {
                        escaped_places.push(source.place);
                    }
                }
                AbstractOperation::ByteSequenceSubslice { result, source, .. }
                | AbstractOperation::ElementViewSubslice { result, source, .. }
                | AbstractOperation::ElementViewFixedArray { result, source, .. } => {
                    register(result.place, result.structural_type, false);
                    if source.access == StructuralAccess::SharedBorrow && source.path.is_empty() {
                        shared_ref_sources.push((result.place, source.place));
                    } else {
                        escaped_places.push(source.place);
                    }
                }
                AbstractOperation::ByteSequenceRead { source, .. }
                | AbstractOperation::ElementViewRead { source, .. } => {
                    escaped_places.push(source.place);
                }
                AbstractOperation::ByteSequencePredicate { operand, .. } => {
                    let source = match operand {
                        terminal_psi::control_flow::ByteSequenceOperand::Whole {
                            source, ..
                        }
                        | terminal_psi::control_flow::ByteSequenceOperand::Field {
                            source, ..
                        } => source,
                    };
                    escaped_places.push(source.place);
                }
                AbstractOperation::ByteSequenceEqual { left, right, .. } => {
                    for operand in [left, right] {
                        let source = match operand {
                            terminal_psi::control_flow::ByteSequenceOperand::Whole {
                                source,
                                ..
                            }
                            | terminal_psi::control_flow::ByteSequenceOperand::Field {
                                source,
                                ..
                            } => source,
                        };
                        escaped_places.push(source.place);
                    }
                }
                AbstractOperation::ByteSequenceWrite { destination, .. }
                | AbstractOperation::ElementViewWrite { destination, .. } => {
                    escaped_places.push(destination.place);
                }
                AbstractOperation::EstablishReference {
                    result,
                    source,
                    storage,
                    ..
                } => {
                    register(result.place, result.structural_type, false);
                    let shared_borrow_referent = if storage.is_none() {
                        find_structural_type(structural_types, result.structural_type).and_then(
                            |decl| {
                                if let StructuralTypeShape::Reference {
                                    referent,
                                    access: StructuralAccess::SharedBorrow,
                                } = decl.shape
                                {
                                    Some(referent)
                                } else {
                                    None
                                }
                            },
                        )
                    } else {
                        None
                    };
                    if let Some(referent) = shared_borrow_referent {
                        if source.path.is_empty() {
                            shared_ref_sources.push((result.place, source.place));
                        } else if source.path.iter().all(|segment| {
                            matches!(segment, terminal_psi::StructuralPathSegment::Field(_))
                        }) && !classify(referent).2.is_float()
                        {
                            field_shared_ref_sources.push((result.place, source.place));
                        } else {
                            escaped_places.push(source.place);
                        }
                    } else {
                        escaped_places.push(source.place);
                    }
                }
                AbstractOperation::EstablishAccessReference { result, source, .. }
                | AbstractOperation::UpgradeMutability { result, source, .. } => {
                    register(result.place, result.structural_type, false);
                    escaped_places.push(source.place);
                }
                AbstractOperation::BorrowAt { result, .. } => {
                    register(result.place, result.structural_type, false);
                }
                AbstractOperation::EstablishByteSequenceLiteral {
                    place,
                    structural_type,
                    ..
                }
                | AbstractOperation::EstablishTrivialAffineLocal {
                    place,
                    structural_type,
                    ..
                } => {
                    register(place.id, structural_type.id, false);
                }
                AbstractOperation::CallStructural {
                    callee,
                    structural_arguments,
                    result,
                    ..
                } => {
                    if let AbstractStructuralCallResult::Structural { result, .. } = result {
                        register(result.place, result.structural_type, false);
                    }
                    let _ = callee;
                    for argument in structural_arguments {
                        if argument.access == StructuralAccess::Owned {
                            owned_call_arguments.push(argument.place);
                        } else {
                            escaped_places.push(argument.place);
                        }
                    }
                }
                AbstractOperation::BoundaryCall {
                    structural_arguments,
                    result,
                    ..
                } => {
                    if let AbstractBoundaryResult::Structural(result) = result {
                        register(result.place, result.structural_type, true);
                    }
                    for argument in structural_arguments {
                        escaped_places.push(argument.place);
                    }
                }
                AbstractOperation::AtomicEvent { event, .. } => {
                    if let Some(location) = event.location() {
                        escaped_places.push(location.root);
                    }
                    if let crate::AbstractAtomicEvent::CompareExchangeOnce { outcome, .. } = event {
                        register(outcome.place, outcome.structural_type, true);
                    }
                }
                AbstractOperation::ObserveStorageLocation { source, .. } => {
                    escaped_places.push(*source);
                }
                AbstractOperation::GlobalDescriptorTable { source, .. }
                | AbstractOperation::FxState { source, .. } => {
                    escaped_places.push(source.place);
                }
                AbstractOperation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    escaped_places.push(gdt.place);
                    escaped_places.push(task_state.place);
                    escaped_places.push(scratch.place);
                }
                AbstractOperation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    escaped_places.push(gdt.place);
                    escaped_places.push(scratch.place);
                }
                AbstractOperation::InvokeNoNormal {
                    structural_arguments,
                    ..
                }
                | AbstractOperation::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    for argument in structural_arguments {
                        escaped_places.push(argument.place);
                    }
                }
                AbstractOperation::PrivilegeExit {
                    restored_registers, ..
                } => {
                    if let Some(argument) = restored_registers {
                        escaped_places.push(argument.place);
                    }
                }
                AbstractOperation::RegisterAccess { event, .. } => {
                    if let terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. } = event {
                        escaped_places.push(*source);
                    }
                }
                AbstractOperation::ReturnStructural {
                    trivial_affine_locals,
                    ..
                } => {
                    for (_, place, structural_type) in trivial_affine_locals {
                        register(place.id, structural_type.id, false);
                    }
                }
                AbstractOperation::WriteOnlyPrimitiveStore { destination, .. } => {
                    escaped_places.push(destination.place());
                }
                AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::Jump { .. }
                | AbstractOperation::Conditional { .. }
                | AbstractOperation::StructuralCase { .. }
                | AbstractOperation::Return { .. }
                | AbstractOperation::ReturnUnit { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::Crash { .. } => {}
            }
            // Mark record/case initializer structural sources as non-escaping (value move/copy).
            let _ = (
                &AbstractCallTarget::Machine,
                &RecordFieldValue::Uninitialized,
            );
        }
    }

    drop(register);
    if facts.len() > 1 {
        facts.sort_unstable_by_key(|entry| entry.place);
    }
    for &argument_place in owned_call_arguments.iter() {
        let is_direct_vector = facts
            .binary_search_by_key(&argument_place, |entry| entry.place)
            .ok()
            .is_some_and(|index| {
                matches!(
                    facts[index].reg_class,
                    PlaceRegisterClass::Vector128
                        | PlaceRegisterClass::Vector256
                        | PlaceRegisterClass::Vector512
                )
            });
        if !is_direct_vector {
            escaped_places.push(argument_place);
        }
    }
    for &(reference_place, source_place) in field_shared_ref_sources.iter() {
        let non_float_source = facts
            .binary_search_by_key(&source_place, |entry| entry.place)
            .ok()
            .is_some_and(|index| !facts[index].reg_class.is_float());
        if non_float_source {
            shared_ref_sources.push((reference_place, source_place));
        } else {
            escaped_places.push(source_place);
        }
    }
    if !shared_ref_sources.is_empty() {
        loop {
            escaped_places.sort_unstable();
            escaped_places.dedup();
            newly_escaped.clear();
            for &(ref_place, src_place) in shared_ref_sources.iter() {
                if escaped_places.binary_search(&ref_place).is_ok()
                    && escaped_places.binary_search(&src_place).is_err()
                {
                    newly_escaped.push(src_place);
                }
            }
            if newly_escaped.is_empty() {
                break;
            }
            escaped_places.extend(newly_escaped.iter().copied());
        }
    }
    for &place in escaped_places.iter() {
        if let Ok(index) = facts.binary_search_by_key(&place, |entry| entry.place) {
            facts[index].escapes_address = true;
        }
    }
    std::sync::Arc::from(facts.as_slice())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        AbstractBlock, AbstractCallTarget, AbstractFunction, AbstractFunctionResult,
        AbstractOperation, AbstractStructuralCallResult,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType,
        StructuralTypeId,
    };
    use terminal_psi::{
        ArrayExtent, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn vector128_types() -> (
        Vec<StructuralTypeDeclaration>,
        StructuralTypeId,
        StructuralTypeId,
    ) {
        let mut names = TerminalIdentityTableBuilder::default();
        let byte_type = StructuralTypeId::new(1).unwrap();
        let vector_type = StructuralTypeId::new(2).unwrap();
        let ref_type = StructuralTypeId::new(3).unwrap();
        let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: byte_type,
                identity: names.intern("u8"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(byte_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: vector_type,
                identity: names.intern("[u8; 16]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: byte_type,
                    length: ArrayExtent::Literal(16),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: ref_type,
                identity: names.intern("@[u8; 16]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: vector_type,
                    access: StructuralAccess::SharedBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        (types, vector_type, ref_type)
    }

    fn structural_result(
        place: PlaceId,
        structural_type: StructuralTypeId,
    ) -> StructuralOperationResult {
        StructuralOperationResult {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        }
    }

    #[test]
    fn owned_vector_call_argument_does_not_escape_while_borrowed_reference_does() {
        let (types, vector_type, ref_type) = vector128_types();
        let owned_place = PlaceId::new(10).unwrap();
        let borrowed_place = PlaceId::new(11).unwrap();
        let ref_place = PlaceId::new(12).unwrap();
        let entry_block = BlockId::new(1).unwrap();
        let function = AbstractFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            entry: entry_block,
            parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([]),
            result: AbstractFunctionResult::Unit,
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
            blocks: vec![AbstractBlock {
                block: entry_block,
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    AbstractOperation::EstablishZeroedStructural {
                        psi_operation: OperationId::new(1).unwrap(),
                        result: structural_result(owned_place, vector_type),
                    },
                    AbstractOperation::EstablishZeroedStructural {
                        psi_operation: OperationId::new(2).unwrap(),
                        result: structural_result(borrowed_place, vector_type),
                    },
                    AbstractOperation::EstablishReference {
                        psi_operation: OperationId::new(3).unwrap(),
                        result: structural_result(ref_place, ref_type),
                        source: StructuralArgument {
                            place: borrowed_place,
                            path: Vec::new().into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                        storage: None,
                    },
                    AbstractOperation::CallStructural {
                        psi_operation: OperationId::new(4).unwrap(),
                        callee: AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
                        opening: None,
                        arguments: Vec::new(),
                        structural_arguments: vec![
                            StructuralArgument {
                                place: owned_place,
                                path: Vec::new().into(),
                                access: StructuralAccess::Owned,
                            },
                            StructuralArgument {
                                place: ref_place,
                                path: Vec::new().into(),
                                access: StructuralAccess::Owned,
                            },
                        ],
                        result: AbstractStructuralCallResult::Unit,
                        claim_transfers: Vec::new(),
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                        suspension_crossing: None,
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            }],
        };

        let facts = compute_function_place_facts(&function, &types);
        let owned_fact = facts.iter().find(|fact| fact.place == owned_place).unwrap();
        let borrowed_fact = facts
            .iter()
            .find(|fact| fact.place == borrowed_place)
            .unwrap();
        assert_eq!(owned_fact.reg_class, PlaceRegisterClass::Vector128);
        assert!(
            !owned_fact.escapes_address,
            "owned direct Vector128 call argument must not be marked address-escaped"
        );
        assert_eq!(borrowed_fact.reg_class, PlaceRegisterClass::Vector128);
        assert!(
            borrowed_fact.escapes_address,
            "Vector128 place shared-borrowed into a call via reference must escape"
        );
    }

    #[test]
    fn field_shared_reference_propagates_escape_only_when_reference_escapes() {
        let mut names = TerminalIdentityTableBuilder::default();
        let byte_type = StructuralTypeId::new(1).unwrap();
        let vector_type = StructuralTypeId::new(2).unwrap();
        let vector_ref_type = StructuralTypeId::new(3).unwrap();
        let record_type = StructuralTypeId::new(4).unwrap();
        let float_type = StructuralTypeId::new(5).unwrap();
        let float_wrapper_type = StructuralTypeId::new(6).unwrap();
        let float_ref_type = StructuralTypeId::new(7).unwrap();
        let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let float_scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
        let plane0_field = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
        let plane1_field = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
        let plane2_field = semantic_vocabulary::StructuralFieldId::new(3).unwrap();
        let inner_field = semantic_vocabulary::StructuralFieldId::new(4).unwrap();
        let plane0_name = names.intern("plane0");
        let plane1_name = names.intern("plane1");
        let plane2_name = names.intern("plane2");
        let inner_name = names.intern("inner");
        let make_field = |field_id: semantic_vocabulary::StructuralFieldId,
                          identity: terminal_psi::TerminalIdentityIndex,
                          field_type: StructuralFieldType| {
            terminal_psi::StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: field_id,
                identity,
                field_type,
                relevance: terminal_psi::BindingRelevance::Relevant,
                storage: None,
            }
        };
        let record_fields = vec![
            make_field(
                plane0_field,
                plane0_name,
                StructuralFieldType::Structural(vector_type),
            ),
            make_field(
                plane1_field,
                plane1_name,
                StructuralFieldType::Structural(vector_type),
            ),
            make_field(
                plane2_field,
                plane2_name,
                StructuralFieldType::Structural(vector_type),
            ),
        ];
        let float_wrapper_fields = vec![make_field(
            inner_field,
            inner_name,
            StructuralFieldType::IeeeFloat(IeeeFloatFormat::Binary32),
        )];
        let types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: byte_type,
                identity: names.intern("u8"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(byte_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: vector_type,
                identity: names.intern("[u8; 16]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: byte_type,
                    length: ArrayExtent::Literal(16),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: vector_ref_type,
                identity: names.intern("@[u8; 16]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: vector_type,
                    access: StructuralAccess::SharedBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: record_type,
                identity: names.intern("Uint8x16x3"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: record_fields,
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: float_type,
                identity: names.intern("f32"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(float_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: float_wrapper_type,
                identity: names.intern("FloatWrap"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: float_wrapper_fields,
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: float_ref_type,
                identity: names.intern("@f32"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: float_type,
                    access: StructuralAccess::SharedBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];

        let local_record = PlaceId::new(20).unwrap();
        let local_field_ref = PlaceId::new(21).unwrap();
        let escaped_record = PlaceId::new(22).unwrap();
        let escaped_field_ref = PlaceId::new(23).unwrap();
        let float_wrapper = PlaceId::new(24).unwrap();
        let float_field_ref = PlaceId::new(25).unwrap();
        let entry_block = BlockId::new(1).unwrap();
        let function = AbstractFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            entry: entry_block,
            parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([]),
            result: AbstractFunctionResult::Unit,
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
            blocks: vec![AbstractBlock {
                block: entry_block,
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    AbstractOperation::EstablishZeroedStructural {
                        psi_operation: OperationId::new(1).unwrap(),
                        result: structural_result(local_record, record_type),
                    },
                    AbstractOperation::EstablishReference {
                        psi_operation: OperationId::new(2).unwrap(),
                        result: structural_result(local_field_ref, vector_ref_type),
                        source: StructuralArgument {
                            place: local_record,
                            path: vec![terminal_psi::StructuralPathSegment::Field(plane1_name)]
                                .into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                        storage: None,
                    },
                    AbstractOperation::EstablishZeroedStructural {
                        psi_operation: OperationId::new(3).unwrap(),
                        result: structural_result(escaped_record, record_type),
                    },
                    AbstractOperation::EstablishReference {
                        psi_operation: OperationId::new(4).unwrap(),
                        result: structural_result(escaped_field_ref, vector_ref_type),
                        source: StructuralArgument {
                            place: escaped_record,
                            path: vec![terminal_psi::StructuralPathSegment::Field(plane1_name)]
                                .into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                        storage: None,
                    },
                    AbstractOperation::CallStructural {
                        psi_operation: OperationId::new(5).unwrap(),
                        callee: AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
                        opening: None,
                        arguments: Vec::new(),
                        structural_arguments: vec![StructuralArgument {
                            place: escaped_field_ref,
                            path: Vec::new().into(),
                            access: StructuralAccess::Owned,
                        }],
                        result: AbstractStructuralCallResult::Unit,
                        claim_transfers: Vec::new(),
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                        suspension_crossing: None,
                    },
                    AbstractOperation::EstablishZeroedStructural {
                        psi_operation: OperationId::new(6).unwrap(),
                        result: structural_result(float_wrapper, float_wrapper_type),
                    },
                    AbstractOperation::EstablishReference {
                        psi_operation: OperationId::new(7).unwrap(),
                        result: structural_result(float_field_ref, float_ref_type),
                        source: StructuralArgument {
                            place: float_wrapper,
                            path: vec![terminal_psi::StructuralPathSegment::Field(inner_name)]
                                .into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                        storage: None,
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            }],
        };

        let facts = compute_function_place_facts(&function, &types);
        let local_fact = facts
            .iter()
            .find(|fact| fact.place == local_record)
            .unwrap();
        let escaped_fact = facts
            .iter()
            .find(|fact| fact.place == escaped_record)
            .unwrap();
        let float_fact = facts
            .iter()
            .find(|fact| fact.place == float_wrapper)
            .unwrap();
        assert!(
            !local_fact.escapes_address,
            "non-escaping shared field borrow of multi-field record must not mark root escaped"
        );
        assert!(
            escaped_fact.escapes_address,
            "shared field borrow passed to call must transitively mark root escaped"
        );
        assert!(
            float_fact.escapes_address,
            "shared field borrow of scalar float wrapper must fail closed as escaped"
        );
    }
}
