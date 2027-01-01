// Pre-interns immutable constant aggregate tables (`EstablishScalarArray`,
// `EstablishStructuralArray`, `EstablishRecord`, `EstablishCase`, and nested
// `EstablishZeroedStructural`) into WebAssembly static `.data` (`.rodata`)
// memory before `MemoryArena::finalize_layout()`.
//
// Read-only constant places bind directly to their static linear-memory
// address via `FnLowerCtx::place_static_addrs` (zero shadow-stack bytes, zero
// element stores, zero `memory.copy`). Mutable or potentially-escaped constant
// places keep their shadow-stack slot and initialize via a single `memory.copy`
// from `.rodata` (or `memory.fill` when all-zero) instead of per-element stores.

use abstract_operations::{
    AbstractBoundaryResult, AbstractCallTarget, AbstractFunction, AbstractOperation,
    AbstractOperationPlan, AbstractStructuralBinding, AbstractStructuralCallResult,
};
use semantic_vocabulary::{
    IeeeFloatFormat, IeeeFloatValue, IntegerValue, MachineId, PlaceId, ScalarType,
    StructuralCaseId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    ByteSequenceCarrier, RecordFieldInitializer, RecordFieldValue, StorageLocationQuery,
    StructuralAccess, StructuralTypeShape, TerminalAffineCleanupAction,
    control_flow::ByteSequenceOperand,
};

use crate::wasm::id_table::FlatIdMap;
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::lower::storage::resolve_field_in_layout;
use crate::wasm::memory::{MemoryArena, WasmLayouts, WasmTypeLayoutKind, align_up};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StaticPlaceLowering {
    /// Read-only constant place mapped directly into `.rodata`, or intermediate
    /// constant aggregate consumed exclusively by a folded parent aggregate.
    Elided,
    /// Mutable all-zero constant aggregate initialized via `memory.fill`.
    ZeroFill { byte_length: u64 },
    /// Mutable non-zero constant aggregate initialized via `memory.copy` from `.rodata`.
    CopyFromStatic {
        static_address: u64,
        byte_length: u64,
    },
}

#[derive(Debug, Default, Clone)]
pub(crate) struct FunctionStaticConstants {
    read_only_addresses: FlatIdMap<PlaceId, u64>,
    place_actions: FlatIdMap<PlaceId, StaticPlaceLowering>,
}

impl FunctionStaticConstants {
    pub(crate) fn empty() -> &'static Self {
        static EMPTY: std::sync::OnceLock<FunctionStaticConstants> = std::sync::OnceLock::new();
        EMPTY.get_or_init(Self::default)
    }

    pub(crate) fn read_only_address(&self, place: PlaceId) -> Option<u64> {
        self.read_only_addresses.get(&place).copied()
    }

    pub(crate) fn action_for_place(&self, place: PlaceId) -> Option<StaticPlaceLowering> {
        self.place_actions.get(&place).copied()
    }
}

#[derive(Debug, Default)]
pub(crate) struct ModuleStaticConstants {
    by_machine: FlatIdMap<MachineId, FunctionStaticConstants>,
}

impl ModuleStaticConstants {
    pub(crate) fn for_machine(&self, machine: MachineId) -> &FunctionStaticConstants {
        self.by_machine
            .get(&machine)
            .unwrap_or_else(|| FunctionStaticConstants::empty())
    }
}

#[derive(Debug, Clone, Copy)]
enum ConstantScalar {
    Integer {
        scalar_type: ScalarType,
        value: IntegerValue,
    },
    Boolean {
        scalar_type: ScalarType,
        value: bool,
    },
    IeeeFloat {
        value: IeeeFloatValue,
    },
}

impl ConstantScalar {
    fn scalar_type(self) -> ScalarType {
        match self {
            Self::Integer { scalar_type, .. } | Self::Boolean { scalar_type, .. } => scalar_type,
            Self::IeeeFloat { value } => ScalarType::IeeeFloat(value.format()),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConstantProducerKind {
    ScalarArray { element_count: usize },
    StructuralArray { element_count: usize },
    Record { initialized_field_count: usize },
    Case { initialized_field_count: usize },
    ZeroedStructural,
}

#[derive(Debug, Clone, Copy)]
struct ConstantBlobEntry {
    start_offset: usize,
    byte_length: usize,
    alignment: u64,
    producer_kind: ConstantProducerKind,
}

/// Pre-interns all byte-sequence literals and constant aggregate tables across
/// `plan` into `arena` before `MemoryArena::finalize_layout()`, returning the
/// per-function static address map and lowering actions.
pub(crate) fn pre_intern_module_static_constants(
    plan: &AbstractOperationPlan,
    layouts: &WasmLayouts,
    arena: &mut MemoryArena,
) -> ModuleStaticConstants {
    // 1. Preserve existing byte-sequence literal pre-interning upfront.
    for function in &plan.functions {
        for block in &function.blocks {
            for operation in &block.operations {
                if let AbstractOperation::EstablishByteSequenceLiteral { bytes, .. } = operation {
                    arena.intern_static(bytes, 1);
                }
            }
        }
    }

    let function_by_machine: FlatIdMap<MachineId, &AbstractFunction> = plan
        .functions
        .iter()
        .map(|function| (function.machine, function))
        .collect();

    let mut by_machine = FlatIdMap::new();
    for function in &plan.functions {
        let analyzed =
            analyze_and_intern_function(function, plan, &function_by_machine, layouts, arena);
        if analyzed.read_only_addresses.iter().next().is_some()
            || analyzed.place_actions.iter().next().is_some()
        {
            by_machine.insert(function.machine, analyzed);
        }
    }

    ModuleStaticConstants { by_machine }
}

fn analyze_and_intern_function(
    function: &AbstractFunction,
    plan: &AbstractOperationPlan,
    function_by_machine: &FlatIdMap<MachineId, &AbstractFunction>,
    layouts: &WasmLayouts,
    arena: &mut MemoryArena,
) -> FunctionStaticConstants {
    let constant_scalars = collect_constant_scalars(function);
    let place_access = analyze_place_mutability(function, plan, function_by_machine);

    let mut blob_storage: Vec<u8> = Vec::new();
    let mut constant_blobs: FlatIdMap<PlaceId, ConstantBlobEntry> = FlatIdMap::new();
    let mut candidate_order: Vec<PlaceId> = Vec::new();

    // Iteratively fold constant scalar arrays, zeroed locals, records, cases,
    // and nested structural arrays until no further aggregate folds.
    loop {
        let mut made_progress = false;
        for block in &function.blocks {
            for operation in &block.operations {
                let candidate = try_fold_constant_producer(
                    operation,
                    &constant_scalars,
                    &place_access,
                    &constant_blobs,
                    &blob_storage,
                    layouts,
                );
                let Some((place, alignment, producer_kind, encoded_bytes)) = candidate else {
                    continue;
                };
                if constant_blobs.contains_key(&place) {
                    continue;
                }
                let start_offset = blob_storage.len();
                let byte_length = encoded_bytes.len();
                blob_storage.extend_from_slice(&encoded_bytes);
                constant_blobs.insert(
                    place,
                    ConstantBlobEntry {
                        start_offset,
                        byte_length,
                        alignment,
                        producer_kind,
                    },
                );
                candidate_order.push(place);
                made_progress = true;
            }
        }
        if !made_progress {
            break;
        }
    }

    if candidate_order.is_empty() {
        return FunctionStaticConstants::default();
    }

    // Decide which folded producers will actually replace their lowering.
    // `EstablishZeroedStructural` is excluded here so we only elide it if
    // nothing outside folded parents reads it.
    let mut folded_producers: FlatIdMap<PlaceId, bool> = FlatIdMap::new();
    for &place in &candidate_order {
        let entry = constant_blobs[&place];
        if entry.producer_kind == ConstantProducerKind::ZeroedStructural {
            continue;
        }
        let is_mutated = place_access.is_mutated_self(place);
        let bytes = &blob_storage[entry.start_offset..entry.start_offset + entry.byte_length];
        let all_zero = bytes.iter().all(|&byte| byte == 0);
        let should_fold = if !is_mutated || all_zero {
            true
        } else {
            match entry.producer_kind {
                ConstantProducerKind::ScalarArray { element_count }
                | ConstantProducerKind::StructuralArray { element_count } => element_count >= 2,
                ConstantProducerKind::Record {
                    initialized_field_count,
                }
                | ConstantProducerKind::Case {
                    initialized_field_count,
                } => initialized_field_count >= 2 || entry.byte_length >= 8,
                ConstantProducerKind::ZeroedStructural => false,
            }
        };
        if should_fold {
            folded_producers.insert(place, true);
        }
    }

    // Mark every place referenced by a non-folded operation so intermediate
    // constant sub-aggregates consumed only by folded parents need zero static bytes.
    let live_at_runtime = collect_runtime_live_places(function, &folded_producers);

    let mut read_only_addresses: FlatIdMap<PlaceId, u64> = FlatIdMap::new();
    let mut place_actions: FlatIdMap<PlaceId, StaticPlaceLowering> = FlatIdMap::new();

    for &place in &candidate_order {
        let entry = constant_blobs[&place];
        let is_live = live_at_runtime.get(&place).copied().unwrap_or(false);
        if entry.producer_kind == ConstantProducerKind::ZeroedStructural {
            if !is_live {
                place_actions.insert(place, StaticPlaceLowering::Elided);
            }
            continue;
        }
        if !folded_producers.get(&place).copied().unwrap_or(false) {
            continue;
        }
        let bytes = &blob_storage[entry.start_offset..entry.start_offset + entry.byte_length];
        if !place_access.is_mutated_self(place) {
            if is_live {
                let static_address = arena.intern_static(bytes, entry.alignment);
                read_only_addresses.insert(place, static_address);
            }
            place_actions.insert(place, StaticPlaceLowering::Elided);
        } else if bytes.iter().all(|&byte| byte == 0) {
            place_actions.insert(
                place,
                StaticPlaceLowering::ZeroFill {
                    byte_length: entry.byte_length as u64,
                },
            );
        } else {
            let static_address = arena.intern_static(bytes, entry.alignment);
            place_actions.insert(
                place,
                StaticPlaceLowering::CopyFromStatic {
                    static_address,
                    byte_length: entry.byte_length as u64,
                },
            );
        }
    }

    FunctionStaticConstants {
        read_only_addresses,
        place_actions,
    }
}

fn collect_constant_scalars(function: &AbstractFunction) -> FlatIdMap<ValueId, ConstantScalar> {
    let mut def_counts: FlatIdMap<ValueId, u32> = FlatIdMap::new();
    let mut raw_constants: FlatIdMap<ValueId, ConstantScalar> = FlatIdMap::new();

    for parameter in function.parameters.iter() {
        let count = def_counts.or_insert(parameter.value, 0);
        *count = count.saturating_add(2);
    }
    for block in &function.blocks {
        for parameter in &block.parameters {
            let count = def_counts.or_insert(parameter.value, 0);
            *count = count.saturating_add(2);
        }
        for operation in &block.operations {
            record_scalar_def(operation, &mut def_counts, &mut raw_constants);
        }
    }

    let mut verified_constants = FlatIdMap::new();
    for &(value_id, constant) in raw_constants.iter() {
        if def_counts.get(&value_id).copied() == Some(1) {
            verified_constants.insert(value_id, constant);
        }
    }
    verified_constants
}

fn record_scalar_def(
    operation: &AbstractOperation,
    def_counts: &mut FlatIdMap<ValueId, u32>,
    raw_constants: &mut FlatIdMap<ValueId, ConstantScalar>,
) {
    let non_constant_value = match operation {
        AbstractOperation::IntegerConstant {
            result,
            scalar_type,
            value,
            ..
        } => {
            let count = def_counts.or_insert(*result, 0);
            *count = count.saturating_add(1);
            raw_constants.insert(
                *result,
                ConstantScalar::Integer {
                    scalar_type: *scalar_type,
                    value: *value,
                },
            );
            None
        }
        AbstractOperation::BooleanConstant {
            result,
            result_type,
            value,
            ..
        } => {
            let count = def_counts.or_insert(*result, 0);
            *count = count.saturating_add(1);
            raw_constants.insert(
                *result,
                ConstantScalar::Boolean {
                    scalar_type: *result_type,
                    value: *value,
                },
            );
            None
        }
        AbstractOperation::IeeeFloatConstant { result, value, .. } => {
            let count = def_counts.or_insert(*result, 0);
            *count = count.saturating_add(1);
            raw_constants.insert(*result, ConstantScalar::IeeeFloat { value: *value });
            None
        }
        AbstractOperation::MachineAddress { result, .. }
        | AbstractOperation::ActivateTaskRegister { result, .. }
        | AbstractOperation::ReloadSegmentDescriptors { result, .. }
        | AbstractOperation::ReadSegmentSelector { result, .. }
        | AbstractOperation::ReadTaskRegister { result, .. }
        | AbstractOperation::ObserveStorageLocation { result, .. }
        | AbstractOperation::PrimitiveScalarRead { result, .. }
        | AbstractOperation::StructuralCaseMembership { result, .. }
        | AbstractOperation::ByteSequenceRead { result, .. }
        | AbstractOperation::ByteSequencePredicate { result, .. }
        | AbstractOperation::ByteSequenceEqual { result, .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { result, .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { result, .. }
        | AbstractOperation::ByteSequenceLength { result, .. }
        | AbstractOperation::ElementViewLength { result, .. }
        | AbstractOperation::ElementViewRead { result, .. }
        | AbstractOperation::SelectMachine { result, .. }
        | AbstractOperation::StructuralScalarFieldRead { result, .. } => Some(result.value),
        AbstractOperation::RegisterAccess { result, .. } => result.map(|entry| entry.value),
        AbstractOperation::FloatResultPolicy { result, .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { result, .. }
        | AbstractOperation::IeeeFloatCompare { result, .. }
        | AbstractOperation::BooleanNot { result, .. }
        | AbstractOperation::BooleanEqual { result, .. }
        | AbstractOperation::IntegerEqual { result, .. }
        | AbstractOperation::IntegerLessThan { result, .. }
        | AbstractOperation::IntegerLessOrEqual { result, .. }
        | AbstractOperation::IntegerBitwiseNot { result, .. }
        | AbstractOperation::IntegerBitOp { result, .. }
        | AbstractOperation::IntegerWiden { result, .. }
        | AbstractOperation::IntegerExactCast { result, .. }
        | AbstractOperation::ScalarRepresentationView { result, .. }
        | AbstractOperation::IntegerBitwiseAnd { result, .. }
        | AbstractOperation::IntegerBitwiseOr { result, .. }
        | AbstractOperation::IntegerBitwiseXor { result, .. }
        | AbstractOperation::IntegerShift { result, .. }
        | AbstractOperation::IntegerArithmetic { result, .. }
        | AbstractOperation::TrappingInteger { result, .. }
        | AbstractOperation::WideIntegerConstant { result, .. } => Some(*result),
        AbstractOperation::ScalarSelect { result, .. }
        | AbstractOperation::ScalarClassify { result, .. }
        | AbstractOperation::ScalarDeclassify { result, .. } => Some(result.value),
        AbstractOperation::CallStructural { result, .. } => match result {
            AbstractStructuralCallResult::Scalar(entry) => Some(entry.value),
            AbstractStructuralCallResult::Unit
            | AbstractStructuralCallResult::Structural { .. } => None,
        },
        AbstractOperation::BoundaryCall { result, .. } => match result {
            AbstractBoundaryResult::Scalar(entry) => Some(entry.value),
            AbstractBoundaryResult::Unit | AbstractBoundaryResult::Structural(_) => None,
        },
        AbstractOperation::AtomicEvent { event, .. } => match event {
            abstract_operations::AbstractAtomicEvent::Load { result, .. } => Some(result.value),
            abstract_operations::AbstractAtomicEvent::ReadModifyWrite { prior, .. }
            | abstract_operations::AbstractAtomicEvent::Swap { prior, .. } => Some(prior.value),
            abstract_operations::AbstractAtomicEvent::CompareExchange { observed, .. } => {
                Some(observed.value)
            }
            abstract_operations::AbstractAtomicEvent::CompareExchangeOnce { .. }
            | abstract_operations::AbstractAtomicEvent::Store { .. }
            | abstract_operations::AbstractAtomicEvent::Fence { .. } => None,
        },
        AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::EstablishScalarArray { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::ByteSequenceSubslice { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::ElementViewSubslice { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::EstablishCase { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::EstablishRecord { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => None,
    };
    if let Some(value_id) = non_constant_value {
        let count = def_counts.or_insert(value_id, 0);
        *count = count.saturating_add(2);
    }
}

struct PlaceMutabilityInfo {
    def_counts: FlatIdMap<PlaceId, u32>,
    is_parameter: FlatIdMap<PlaceId, bool>,
    mutated_self: FlatIdMap<PlaceId, bool>,
}

impl PlaceMutabilityInfo {
    fn is_single_local_definition(&self, place: PlaceId) -> bool {
        !self.is_parameter.get(&place).copied().unwrap_or(false)
            && self.def_counts.get(&place).copied() == Some(1)
    }

    fn is_mutated_self(&self, place: PlaceId) -> bool {
        self.mutated_self.get(&place).copied().unwrap_or(false)
    }
}

fn is_shared_borrow_view_or_ref(
    plan: &AbstractOperationPlan,
    structural_type: StructuralTypeId,
) -> bool {
    let Some(declaration) =
        terminal_psi::find_structural_type(&plan.structural_types, structural_type)
    else {
        return false;
    };
    match &declaration.shape {
        StructuralTypeShape::Reference { access, .. } => *access == StructuralAccess::SharedBorrow,
        StructuralTypeShape::ElementView { access, .. } => {
            *access == Some(StructuralAccess::SharedBorrow)
        }
        StructuralTypeShape::ByteSequence(carrier) => match carrier {
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. } => {
                *access == Some(StructuralAccess::SharedBorrow)
            }
            ByteSequenceCarrier::BoundedOwned { .. } => false,
        },
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => false,
    }
}

fn analyze_place_mutability(
    function: &AbstractFunction,
    plan: &AbstractOperationPlan,
    function_by_machine: &FlatIdMap<MachineId, &AbstractFunction>,
) -> PlaceMutabilityInfo {
    let mut def_counts: FlatIdMap<PlaceId, u32> = FlatIdMap::new();
    let mut is_parameter: FlatIdMap<PlaceId, bool> = FlatIdMap::new();
    let mut mutated_self: FlatIdMap<PlaceId, bool> = FlatIdMap::new();
    let mut mutated_pointee: FlatIdMap<PlaceId, bool> = FlatIdMap::new();
    let mut derived_from: Vec<(PlaceId, PlaceId)> = Vec::new();

    let block_by_id: FlatIdMap<semantic_vocabulary::BlockId, &abstract_operations::AbstractBlock> =
        function
            .blocks
            .iter()
            .map(|block| (block.block, block))
            .collect();

    for parameter in function.structural_parameters.iter() {
        is_parameter.insert(parameter.place, true);
        let count = def_counts.or_insert(parameter.place, 0);
        *count = count.saturating_add(1);
    }
    for block in &function.blocks {
        for parameter in &block.structural_parameters {
            is_parameter.insert(parameter.place, true);
            let count = def_counts.or_insert(parameter.place, 0);
            *count = count.saturating_add(1);
        }
    }

    let mut record_def = |place: PlaceId| {
        let count = def_counts.or_insert(place, 0);
        *count = count.saturating_add(1);
    };

    let mark_cleanup_actions =
        |actions: &[TerminalAffineCleanupAction],
         mutated_self: &mut FlatIdMap<PlaceId, bool>,
         mutated_pointee: &mut FlatIdMap<PlaceId, bool>| {
            for action in actions {
                match action {
                    TerminalAffineCleanupAction::DiscardRoot(_)
                    | TerminalAffineCleanupAction::RetireHome(_)
                    | TerminalAffineCleanupAction::DiscardResidual(_) => {}
                    TerminalAffineCleanupAction::InvokeOwned(invocation) => {
                        mutated_self.insert(invocation.subject.place, true);
                        mutated_pointee.insert(invocation.subject.place, true);
                    }
                }
            }
        };

    let record_structural_bindings =
        |target_block_id: semantic_vocabulary::BlockId,
         bindings: &[AbstractStructuralBinding],
         mutated_self: &mut FlatIdMap<PlaceId, bool>,
         mutated_pointee: &mut FlatIdMap<PlaceId, bool>,
         derived_from: &mut Vec<(PlaceId, PlaceId)>| {
            let target_block = block_by_id.get(&target_block_id).copied();
            for binding in bindings {
                let parameter =
                    target_block.and_then(|block| block.structural_parameter(binding.parameter));
                match parameter.map(|entry| entry.access) {
                    Some(StructuralAccess::Owned) => {
                        // Value copy of the argument bytes into the target block parameter.
                        // If the copied value is itself a view/reference descriptor, track
                        // the target parameter as derived from the argument so pointee mutations
                        // propagate back to the origin.
                        if parameter.is_some_and(|entry| {
                            is_shared_borrow_view_or_ref(plan, entry.structural_type)
                        }) {
                            derived_from.push((binding.parameter, binding.argument.place));
                        } else {
                            // Copying a non-shared descriptor or escaping view fails closed.
                            mutated_pointee.insert(binding.argument.place, true);
                        }
                    }
                    Some(StructuralAccess::SharedBorrow) => {
                        derived_from.push((binding.parameter, binding.argument.place));
                    }
                    Some(StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow)
                    | None => {
                        mutated_self.insert(binding.argument.place, true);
                        mutated_pointee.insert(binding.argument.place, true);
                    }
                }
            }
        };

    for block in &function.blocks {
        for operation in &block.operations {
            match operation {
                // --- Constant-candidate producers ---
                AbstractOperation::EstablishScalarArray { result, .. }
                | AbstractOperation::EstablishZeroedStructural { result, .. }
                | AbstractOperation::EstablishStructuralLocal { result, .. } => {
                    record_def(result.place);
                }
                AbstractOperation::EstablishStructuralArray {
                    result, elements, ..
                } => {
                    record_def(result.place);
                    for element in elements {
                        // Storing a derived view/ref inside an aggregate could escape its pointer.
                        mutated_pointee.insert(element.place, true);
                    }
                }
                AbstractOperation::EstablishRecord { result, fields, .. }
                | AbstractOperation::EstablishCase { result, fields, .. } => {
                    record_def(result.place);
                    for field in fields {
                        match &field.value {
                            RecordFieldValue::Uninitialized
                            | RecordFieldValue::PendingScalar { .. }
                            | RecordFieldValue::Scalar { .. } => {}
                            RecordFieldValue::Structural(argument) => {
                                mutated_pointee.insert(argument.place, true);
                            }
                        }
                    }
                }
                AbstractOperation::EstablishByteSequenceLiteral { place, .. }
                | AbstractOperation::EstablishTrivialAffineLocal { place, .. } => {
                    record_def(place.id);
                }
                AbstractOperation::EstablishPrimitiveLocal { result, .. }
                | AbstractOperation::EstablishNativeCodeLayout { result, .. }
                | AbstractOperation::BorrowAt { result, .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { result, .. }
                | AbstractOperation::PackedIntegerUnary { result, .. }
                | AbstractOperation::PackedIntegerBinary { result, .. }
                | AbstractOperation::PackedFloatUnary { result, .. }
                | AbstractOperation::PackedFloatBinary { result, .. }
                | AbstractOperation::PackedIntegerTernary { result, .. }
                | AbstractOperation::PackedFloatTernary { result, .. } => {
                    record_def(result.place);
                }
                AbstractOperation::MoveStructuralValue { result, source, .. } => {
                    record_def(result.place);
                    mutated_pointee.insert(source.place, true);
                }
                AbstractOperation::MoveStructuralField { result, source, .. } => {
                    record_def(result.place);
                    mutated_pointee.insert(source.place(), true);
                }
                AbstractOperation::StructuralLeafCopy { result, source, .. } => {
                    record_def(result.place);
                    mutated_pointee.insert(*source, true);
                }

                // --- Direct storage writes ---
                AbstractOperation::PrimitiveLocalStore { destination, .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { destination, .. }
                | AbstractOperation::ByteSequenceStore { destination, .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { destination, .. }
                | AbstractOperation::StructuralByteViewFieldStore { destination, .. } => {
                    mutated_self.insert(*destination, true);
                    mutated_pointee.insert(*destination, true);
                }
                AbstractOperation::ByteSequenceWrite { destination, .. }
                | AbstractOperation::ElementViewWrite { destination, .. } => {
                    mutated_self.insert(destination.place, true);
                    mutated_pointee.insert(destination.place, true);
                }
                AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
                | AbstractOperation::StructuralScalarFieldStore { destination, .. } => {
                    let destination_place = destination.place();
                    mutated_self.insert(destination_place, true);
                    mutated_pointee.insert(destination_place, true);
                }
                AbstractOperation::StoreStructuralField {
                    destination, value, ..
                } => {
                    let destination_place = destination.place();
                    mutated_self.insert(destination_place, true);
                    mutated_pointee.insert(destination_place, true);
                    mutated_pointee.insert(value.place, true);
                }
                AbstractOperation::AtomicEvent { event, .. } => {
                    if let abstract_operations::AbstractAtomicEvent::CompareExchangeOnce {
                        outcome,
                        ..
                    } = event
                    {
                        record_def(outcome.place);
                    }
                    if let Some(place) = event.place() {
                        mutated_self.insert(place, true);
                        mutated_pointee.insert(place, true);
                    }
                }

                // --- Views, references, subslices, and mutability upgrades ---
                AbstractOperation::EstablishElementView {
                    result,
                    destination,
                    source,
                    ..
                } => {
                    record_def(result.place);
                    mutated_self.insert(*destination, true);
                    if is_shared_borrow_view_or_ref(plan, result.structural_type) {
                        derived_from.push((result.place, source.place));
                        if *destination != result.place {
                            derived_from.push((*destination, source.place));
                        }
                    } else {
                        mutated_self.insert(source.place, true);
                        mutated_pointee.insert(source.place, true);
                    }
                }
                AbstractOperation::EstablishReference { result, source, .. }
                | AbstractOperation::ElementViewSubslice { result, source, .. }
                | AbstractOperation::ElementViewFixedArray { result, source, .. }
                | AbstractOperation::ByteSequenceSubslice { result, source, .. } => {
                    record_def(result.place);
                    if is_shared_borrow_view_or_ref(plan, result.structural_type) {
                        derived_from.push((result.place, source.place));
                    } else {
                        mutated_self.insert(source.place, true);
                        mutated_pointee.insert(source.place, true);
                    }
                }
                AbstractOperation::UpgradeMutability { result, source, .. }
                | AbstractOperation::EstablishAccessReference { result, source, .. } => {
                    record_def(result.place);
                    mutated_self.insert(source.place, true);
                    mutated_pointee.insert(source.place, true);
                    mutated_self.insert(result.place, true);
                    mutated_pointee.insert(result.place, true);
                }
                AbstractOperation::ObserveStorageLocation { query, source, .. } => match query {
                    StorageLocationQuery::Address => {
                        mutated_self.insert(*source, true);
                        mutated_pointee.insert(*source, true);
                    }
                    StorageLocationQuery::Alignment => {}
                },

                // --- Activation claims & hardware privilege ---
                AbstractOperation::EstablishActivationClaim { result, .. } => {
                    record_def(result.place);
                }
                AbstractOperation::ReleaseActivationClaim { source, .. } => {
                    mutated_self.insert(source.place, true);
                    mutated_pointee.insert(source.place, true);
                }
                AbstractOperation::SplitActivationClaim { result, source, .. } => {
                    record_def(result.place);
                    mutated_self.insert(source.place, true);
                    mutated_pointee.insert(source.place, true);
                }
                AbstractOperation::MergeActivationClaim {
                    result,
                    lower,
                    upper,
                    ..
                } => {
                    record_def(result.place);
                    mutated_self.insert(lower.place, true);
                    mutated_pointee.insert(lower.place, true);
                    mutated_self.insert(upper.place, true);
                    mutated_pointee.insert(upper.place, true);
                }
                AbstractOperation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    for argument in [gdt, task_state, scratch] {
                        mutated_self.insert(argument.place, true);
                        mutated_pointee.insert(argument.place, true);
                    }
                }
                AbstractOperation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    for argument in [gdt, scratch] {
                        mutated_self.insert(argument.place, true);
                        mutated_pointee.insert(argument.place, true);
                    }
                }
                AbstractOperation::GlobalDescriptorTable { source, .. }
                | AbstractOperation::FxState { source, .. } => {
                    mutated_self.insert(source.place, true);
                    mutated_pointee.insert(source.place, true);
                }
                AbstractOperation::PrivilegeExit {
                    restored_registers, ..
                } => {
                    if let Some(argument) = restored_registers {
                        mutated_self.insert(argument.place, true);
                        mutated_pointee.insert(argument.place, true);
                    }
                }
                AbstractOperation::TransformContent {
                    result,
                    source,
                    parents,
                    ..
                } => {
                    record_def(result.place);
                    mutated_self.insert(source.place, true);
                    mutated_pointee.insert(source.place, true);
                    for parent in parents {
                        mutated_self.insert(parent.place, true);
                        mutated_pointee.insert(parent.place, true);
                    }
                }

                // --- Calls ---
                AbstractOperation::CallStructural {
                    callee,
                    structural_arguments,
                    result,
                    ..
                } => {
                    if let AbstractStructuralCallResult::Structural {
                        result: call_result,
                        ..
                    } = result
                    {
                        record_def(call_result.place);
                    }
                    match callee {
                        AbstractCallTarget::Machine(callee_machine) => {
                            let callee_function = function_by_machine.get(callee_machine).copied();
                            for (argument_index, argument) in
                                structural_arguments.iter().enumerate()
                            {
                                let callee_param = callee_function.and_then(|callee_fn| {
                                    callee_fn.structural_parameters.get(argument_index)
                                });
                                match callee_param.map(|param| param.access) {
                                    Some(StructuralAccess::SharedBorrow) => {
                                        // Callee holds only a shared borrow; neither the place
                                        // nor any shared-borrow pointee can be mutated.
                                    }
                                    Some(StructuralAccess::Owned) => {
                                        // Callee may overwrite the parameter slot itself.
                                        mutated_self.insert(argument.place, true);
                                        // If the callee receives an Owned shared-borrow view/ref
                                        // (e.g. `@[u8]`), Omega's checker forbids writing through
                                        // its pointee; otherwise fail closed on pointee mutation.
                                        if !callee_param.is_some_and(|param| {
                                            is_shared_borrow_view_or_ref(
                                                plan,
                                                param.structural_type,
                                            )
                                        }) {
                                            mutated_pointee.insert(argument.place, true);
                                        }
                                    }
                                    Some(
                                        StructuralAccess::MutableBorrow
                                        | StructuralAccess::WriteOnlyBorrow,
                                    )
                                    | None => {
                                        mutated_self.insert(argument.place, true);
                                        mutated_pointee.insert(argument.place, true);
                                    }
                                }
                            }
                        }
                        AbstractCallTarget::Callable { .. } => {
                            for argument in structural_arguments {
                                mutated_self.insert(argument.place, true);
                                mutated_pointee.insert(argument.place, true);
                            }
                        }
                    }
                }
                AbstractOperation::BoundaryCall {
                    result,
                    structural_arguments,
                    ..
                } => {
                    if let AbstractBoundaryResult::Structural(call_result) = result {
                        record_def(call_result.place);
                    }
                    for argument in structural_arguments {
                        mutated_self.insert(argument.place, true);
                        mutated_pointee.insert(argument.place, true);
                    }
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
                        mutated_self.insert(argument.place, true);
                        mutated_pointee.insert(argument.place, true);
                    }
                }

                // --- Control flow & returns ---
                AbstractOperation::Jump {
                    target,
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    record_structural_bindings(
                        *target,
                        structural_bindings,
                        &mut mutated_self,
                        &mut mutated_pointee,
                        &mut derived_from,
                    );
                    mark_cleanup_actions(cleanup_actions, &mut mutated_self, &mut mutated_pointee);
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for successor in [when_true, when_false] {
                        record_structural_bindings(
                            successor.target,
                            &successor.structural_bindings,
                            &mut mutated_self,
                            &mut mutated_pointee,
                            &mut derived_from,
                        );
                        mark_cleanup_actions(
                            &successor.cleanup_actions,
                            &mut mutated_self,
                            &mut mutated_pointee,
                        );
                    }
                }
                AbstractOperation::StructuralCase { cases, .. } => {
                    for edge in cases {
                        record_structural_bindings(
                            edge.target,
                            &edge.structural_bindings,
                            &mut mutated_self,
                            &mut mutated_pointee,
                            &mut derived_from,
                        );
                        mark_cleanup_actions(
                            &edge.cleanup_actions,
                            &mut mutated_self,
                            &mut mutated_pointee,
                        );
                    }
                }
                AbstractOperation::Return {
                    cleanup_actions, ..
                }
                | AbstractOperation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    mark_cleanup_actions(cleanup_actions, &mut mutated_self, &mut mutated_pointee);
                }
                AbstractOperation::ReturnStructural {
                    source,
                    cleanup_actions,
                    ..
                } => {
                    // Returning a value copies its bytes into `sret`, which is a pure read of
                    // `source`. If `source` is a derived view/ref, fail closed on its pointee.
                    mutated_pointee.insert(*source, true);
                    mark_cleanup_actions(cleanup_actions, &mut mutated_self, &mut mutated_pointee);
                }

                // --- Pure read-only or scalar operations ---
                AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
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
                | AbstractOperation::TrappingInteger { .. } => {}
            }
        }
    }

    // Propagate pointee mutations backwards through derived views/references
    // until fixed point so any mutation through an alias invalidates the origin.
    loop {
        let mut changed = false;
        for &(derived_place, origin_place) in &derived_from {
            if mutated_pointee
                .get(&derived_place)
                .copied()
                .unwrap_or(false)
            {
                if !mutated_pointee.get(&origin_place).copied().unwrap_or(false) {
                    mutated_pointee.insert(origin_place, true);
                    changed = true;
                }
                if !mutated_self.get(&origin_place).copied().unwrap_or(false) {
                    mutated_self.insert(origin_place, true);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    PlaceMutabilityInfo {
        def_counts,
        is_parameter,
        mutated_self,
    }
}

fn try_fold_constant_producer(
    operation: &AbstractOperation,
    constant_scalars: &FlatIdMap<ValueId, ConstantScalar>,
    place_access: &PlaceMutabilityInfo,
    constant_blobs: &FlatIdMap<PlaceId, ConstantBlobEntry>,
    blob_storage: &[u8],
    layouts: &WasmLayouts,
) -> Option<(PlaceId, u64, ConstantProducerKind, Vec<u8>)> {
    match operation {
        AbstractOperation::EstablishScalarArray {
            result, elements, ..
        } => {
            if elements.is_empty() || !place_access.is_single_local_definition(result.place) {
                return None;
            }
            let layout = layouts.get(result.structural_type)?;
            let WasmTypeLayoutKind::FixedBytes {
                element_size,
                element_align,
                count,
            } = layout.kind
            else {
                return None;
            };
            if count as usize != elements.len() || layout.size == 0 {
                return None;
            }
            let element_stride = align_up(element_size.max(1), element_align.max(1));
            let total_bytes = (elements.len() as u64).checked_mul(element_stride)?;
            if total_bytes != layout.size {
                return None;
            }
            let byte_length = usize::try_from(total_bytes).ok()?;
            let stride_usize = usize::try_from(element_stride).ok()?;
            let mut buffer = vec![0u8; byte_length];
            for (element_index, &value_id) in elements.iter().enumerate() {
                let constant = *constant_scalars.get(&value_id)?;
                let target_offset = element_index.checked_mul(stride_usize)?;
                encode_scalar_constant(
                    constant,
                    constant.scalar_type(),
                    layouts.is_memory64,
                    &mut buffer[target_offset..target_offset + stride_usize],
                )?;
            }
            Some((
                result.place,
                layout.align.max(1),
                ConstantProducerKind::ScalarArray {
                    element_count: elements.len(),
                },
                buffer,
            ))
        }
        AbstractOperation::EstablishStructuralArray {
            result, elements, ..
        } => {
            if elements.is_empty() || !place_access.is_single_local_definition(result.place) {
                return None;
            }
            let layout = layouts.get(result.structural_type)?;
            let WasmTypeLayoutKind::FixedBytes {
                element_size,
                element_align,
                count,
            } = layout.kind
            else {
                return None;
            };
            if count as usize != elements.len() || layout.size == 0 {
                return None;
            }
            let element_stride = align_up(element_size.max(1), element_align.max(1));
            let total_bytes = (elements.len() as u64).checked_mul(element_stride)?;
            if total_bytes != layout.size {
                return None;
            }
            let byte_length = usize::try_from(total_bytes).ok()?;
            let stride_usize = usize::try_from(element_stride).ok()?;
            let mut buffer = vec![0u8; byte_length];
            for (element_index, element_argument) in elements.iter().enumerate() {
                if !element_argument.path.is_empty()
                    || place_access.is_mutated_self(element_argument.place)
                {
                    return None;
                }
                let child_entry = *constant_blobs.get(&element_argument.place)?;
                if child_entry.byte_length != stride_usize {
                    return None;
                }
                let target_offset = element_index.checked_mul(stride_usize)?;
                let child_slice = &blob_storage
                    [child_entry.start_offset..child_entry.start_offset + child_entry.byte_length];
                buffer[target_offset..target_offset + stride_usize].copy_from_slice(child_slice);
            }
            Some((
                result.place,
                layout.align.max(1),
                ConstantProducerKind::StructuralArray {
                    element_count: elements.len(),
                },
                buffer,
            ))
        }
        AbstractOperation::EstablishRecord { result, fields, .. } => {
            if !place_access.is_single_local_definition(result.place) {
                return None;
            }
            let layout = layouts.get(result.structural_type)?;
            if !matches!(layout.kind, WasmTypeLayoutKind::Record { .. }) || layout.size == 0 {
                return None;
            }
            let byte_length = usize::try_from(layout.size).ok()?;
            let mut buffer = vec![0u8; byte_length];
            let initialized_field_count = encode_record_fields(
                result.structural_type,
                None,
                fields,
                constant_scalars,
                place_access,
                constant_blobs,
                blob_storage,
                layouts,
                &mut buffer,
            )?;
            Some((
                result.place,
                layout.align.max(1),
                ConstantProducerKind::Record {
                    initialized_field_count,
                },
                buffer,
            ))
        }
        AbstractOperation::EstablishCase {
            result,
            result_case,
            fields,
            ..
        } => {
            if !place_access.is_single_local_definition(result.place) {
                return None;
            }
            let layout = layouts.get(result.structural_type)?;
            let WasmTypeLayoutKind::Sum {
                tag_offset,
                tag_size,
                cases,
                ..
            } = &layout.kind
            else {
                return None;
            };
            if layout.size == 0 {
                return None;
            }
            let tag_value = cases
                .iter()
                .find(|case_layout| case_layout.id == *result_case)
                .map(|case_layout| case_layout.tag_value)?;
            let byte_length = usize::try_from(layout.size).ok()?;
            let mut buffer = vec![0u8; byte_length];
            write_sum_tag_bytes(&mut buffer, *tag_offset, *tag_size, tag_value)?;
            let initialized_field_count = encode_record_fields(
                result.structural_type,
                Some(*result_case),
                fields,
                constant_scalars,
                place_access,
                constant_blobs,
                blob_storage,
                layouts,
                &mut buffer,
            )?;
            Some((
                result.place,
                layout.align.max(1),
                ConstantProducerKind::Case {
                    initialized_field_count,
                },
                buffer,
            ))
        }
        AbstractOperation::EstablishZeroedStructural { result, .. } => {
            if !place_access.is_single_local_definition(result.place)
                || place_access.is_mutated_self(result.place)
            {
                return None;
            }
            let layout = layouts.get(result.structural_type)?;
            if layout.size == 0 {
                return None;
            }
            let byte_length = usize::try_from(layout.size).ok()?;
            Some((
                result.place,
                layout.align.max(1),
                ConstantProducerKind::ZeroedStructural,
                vec![0u8; byte_length],
            ))
        }
        AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::ByteSequenceSubslice { .. }
        | AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ByteSequencePredicate { .. }
        | AbstractOperation::ByteSequenceEqual { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::ElementViewSubslice { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::AtomicEvent { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::CallStructural { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::BoundaryCall { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::RegisterAccess { .. }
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
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn encode_record_fields(
    structural_type: StructuralTypeId,
    case_hint: Option<StructuralCaseId>,
    fields: &[RecordFieldInitializer],
    constant_scalars: &FlatIdMap<ValueId, ConstantScalar>,
    place_access: &PlaceMutabilityInfo,
    constant_blobs: &FlatIdMap<PlaceId, ConstantBlobEntry>,
    blob_storage: &[u8],
    layouts: &WasmLayouts,
    buffer: &mut [u8],
) -> Option<usize> {
    let mut initialized_count = 0usize;
    for initializer in fields {
        let Some((field_offset, field_size, field_type)) =
            resolve_field_in_layout(layouts, structural_type, case_hint, initializer.field)
        else {
            continue;
        };
        match &initializer.value {
            RecordFieldValue::Uninitialized => {}
            RecordFieldValue::PendingScalar { value } | RecordFieldValue::Scalar { value, .. } => {
                let constant = *constant_scalars.get(value)?;
                let target_scalar = field_type
                    .scalar_type()
                    .unwrap_or_else(|| constant.scalar_type());
                // Fail closed if `ensure_value_as_type` would perform an integer width
                // conversion (including a potentially trapping i64 -> i32 narrowing check).
                if scalar_to_val_type(target_scalar, layouts.is_memory64)
                    != scalar_to_val_type(constant.scalar_type(), layouts.is_memory64)
                {
                    return None;
                }
                let start = usize::try_from(field_offset).ok()?;
                let end = start.checked_add(usize::try_from(field_size).ok()?)?;
                if end > buffer.len() {
                    return None;
                }
                encode_scalar_constant(
                    constant,
                    target_scalar,
                    layouts.is_memory64,
                    &mut buffer[start..end],
                )?;
                initialized_count += 1;
            }
            RecordFieldValue::Structural(argument) => {
                if field_size == 0 {
                    continue;
                }
                if !argument.path.is_empty() || place_access.is_mutated_self(argument.place) {
                    return None;
                }
                let child_entry = *constant_blobs.get(&argument.place)?;
                let size_usize = usize::try_from(field_size).ok()?;
                if child_entry.byte_length != size_usize {
                    return None;
                }
                let start = usize::try_from(field_offset).ok()?;
                let end = start.checked_add(size_usize)?;
                if end > buffer.len() {
                    return None;
                }
                let child_slice = &blob_storage
                    [child_entry.start_offset..child_entry.start_offset + child_entry.byte_length];
                buffer[start..end].copy_from_slice(child_slice);
                initialized_count += 1;
            }
        }
    }
    Some(initialized_count)
}

fn write_sum_tag_bytes(
    buffer: &mut [u8],
    tag_offset: u64,
    tag_size: u64,
    tag_value: i64,
) -> Option<()> {
    let start = usize::try_from(tag_offset).ok()?;
    match tag_size {
        1 => {
            *buffer.get_mut(start)? = (tag_value as i32) as u8;
            Some(())
        }
        2 => {
            let end = start.checked_add(2)?;
            buffer
                .get_mut(start..end)?
                .copy_from_slice(&((tag_value as i32) as u16).to_le_bytes());
            Some(())
        }
        4 => {
            let end = start.checked_add(4)?;
            buffer
                .get_mut(start..end)?
                .copy_from_slice(&(tag_value as i32).to_le_bytes());
            Some(())
        }
        8 => {
            let end = start.checked_add(8)?;
            buffer
                .get_mut(start..end)?
                .copy_from_slice(&tag_value.to_le_bytes());
            Some(())
        }
        _ => None,
    }
}

/// Encodes `constant` into little-endian bytes matching `storage::emit_scalar_store`
/// bit-for-bit. Fails closed (`None`) on any unsupported scalar form or size mismatch.
fn encode_scalar_constant(
    constant: ConstantScalar,
    target_scalar: ScalarType,
    is_memory64: bool,
    destination_slot: &mut [u8],
) -> Option<()> {
    match (constant, target_scalar) {
        (ConstantScalar::Boolean { value, .. }, ScalarType::BooleanBits(width)) => {
            let byte_value = u8::from(value);
            let store_bytes = usize::from(width.bytes().next_power_of_two());
            if !matches!(store_bytes, 1 | 2 | 4 | 8) || store_bytes > destination_slot.len() {
                return None;
            }
            destination_slot[0] = byte_value;
            Some(())
        }
        (ConstantScalar::Integer { value, .. }, ScalarType::Integer(integer_type)) => {
            let raw = match value {
                IntegerValue::Signed(signed_value) => signed_value,
                IntegerValue::Unsigned(unsigned_value) => unsigned_value as i128,
            };
            if integer_type.is_address() {
                if is_memory64 {
                    if destination_slot.len() < 8 {
                        return None;
                    }
                    destination_slot[..8].copy_from_slice(&(raw as i64).to_le_bytes());
                } else {
                    if destination_slot.len() < 4 {
                        return None;
                    }
                    destination_slot[..4].copy_from_slice(&(raw as i32).to_le_bytes());
                }
                Some(())
            } else {
                match integer_type.bits().unwrap_or(64) {
                    8 => {
                        if destination_slot.is_empty() {
                            return None;
                        }
                        destination_slot[0] = (raw as i32) as u8;
                        Some(())
                    }
                    16 => {
                        if destination_slot.len() < 2 {
                            return None;
                        }
                        destination_slot[..2].copy_from_slice(&((raw as i32) as u16).to_le_bytes());
                        Some(())
                    }
                    bits if bits <= 32 => {
                        if destination_slot.len() < 4 {
                            return None;
                        }
                        destination_slot[..4].copy_from_slice(&(raw as i32).to_le_bytes());
                        Some(())
                    }
                    bits if bits <= 64 => {
                        if destination_slot.len() < 8 {
                            return None;
                        }
                        destination_slot[..8].copy_from_slice(&(raw as i64).to_le_bytes());
                        Some(())
                    }
                    _ => None,
                }
            }
        }
        (
            ConstantScalar::IeeeFloat {
                value: IeeeFloatValue::Binary32(bits),
            },
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
        ) => {
            if destination_slot.len() < 4 {
                return None;
            }
            destination_slot[..4].copy_from_slice(&bits.to_le_bytes());
            Some(())
        }
        (
            ConstantScalar::IeeeFloat {
                value: IeeeFloatValue::Binary64(bits),
            },
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ) => {
            if destination_slot.len() < 8 {
                return None;
            }
            destination_slot[..8].copy_from_slice(&bits.to_le_bytes());
            Some(())
        }
        (
            ConstantScalar::Boolean { .. }
            | ConstantScalar::Integer { .. }
            | ConstantScalar::IeeeFloat { .. },
            ScalarType::UnsizedBoolean
            | ScalarType::BooleanBits(_)
            | ScalarType::Integer(_)
            | ScalarType::IeeeFloat(_)
            | ScalarType::Callable(_),
        ) => None,
    }
}

fn collect_runtime_live_places(
    function: &AbstractFunction,
    folded_producers: &FlatIdMap<PlaceId, bool>,
) -> FlatIdMap<PlaceId, bool> {
    let mut live_places: FlatIdMap<PlaceId, bool> = FlatIdMap::new();

    let mark_byte_operand =
        |operand: &ByteSequenceOperand, live_places: &mut FlatIdMap<PlaceId, bool>| match operand {
            ByteSequenceOperand::Whole { source, .. }
            | ByteSequenceOperand::Field { source, .. } => {
                live_places.insert(source.place, true);
            }
        };
    let mark_cleanup = |actions: &[TerminalAffineCleanupAction],
                        live_places: &mut FlatIdMap<PlaceId, bool>| {
        for action in actions {
            match action {
                TerminalAffineCleanupAction::DiscardRoot(_)
                | TerminalAffineCleanupAction::RetireHome(_)
                | TerminalAffineCleanupAction::DiscardResidual(_) => {}
                TerminalAffineCleanupAction::InvokeOwned(invocation) => {
                    live_places.insert(invocation.subject.place, true);
                }
            }
        }
    };
    let mark_fields = |fields: &[RecordFieldInitializer],
                       live_places: &mut FlatIdMap<PlaceId, bool>| {
        for field in fields {
            match &field.value {
                RecordFieldValue::Uninitialized
                | RecordFieldValue::PendingScalar { .. }
                | RecordFieldValue::Scalar { .. } => {}
                RecordFieldValue::Structural(argument) => {
                    live_places.insert(argument.place, true);
                }
            }
        }
    };

    for block in &function.blocks {
        for operation in &block.operations {
            match operation {
                AbstractOperation::EstablishScalarArray { result, .. }
                | AbstractOperation::EstablishZeroedStructural { result, .. }
                | AbstractOperation::EstablishStructuralLocal { result, .. } => {
                    let _ = result;
                }
                AbstractOperation::EstablishStructuralArray {
                    result, elements, ..
                } => {
                    if !folded_producers
                        .get(&result.place)
                        .copied()
                        .unwrap_or(false)
                    {
                        for element in elements {
                            live_places.insert(element.place, true);
                        }
                    }
                }
                AbstractOperation::EstablishRecord { result, fields, .. }
                | AbstractOperation::EstablishCase { result, fields, .. } => {
                    if !folded_producers
                        .get(&result.place)
                        .copied()
                        .unwrap_or(false)
                    {
                        mark_fields(fields, &mut live_places);
                    }
                }
                AbstractOperation::PrimitiveScalarRead { source, .. }
                | AbstractOperation::StructuralScalarFieldRead { source, .. }
                | AbstractOperation::StructuralCaseMembership { source, .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { source, .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { source, .. }
                | AbstractOperation::StructuralLeafCopy { source, .. }
                | AbstractOperation::ObserveStorageLocation { source, .. }
                | AbstractOperation::ReleaseReference { source, .. }
                | AbstractOperation::EliminateEmpty { source, .. } => {
                    live_places.insert(*source, true);
                }
                AbstractOperation::EstablishElementView {
                    destination,
                    source,
                    ..
                } => {
                    live_places.insert(*destination, true);
                    live_places.insert(source.place, true);
                }
                AbstractOperation::ByteSequenceSubslice { source, .. }
                | AbstractOperation::ByteSequenceRead { source, .. }
                | AbstractOperation::ByteSequenceLength { source, .. }
                | AbstractOperation::ElementViewLength { source, .. }
                | AbstractOperation::ElementViewRead { source, .. }
                | AbstractOperation::ElementViewSubslice { source, .. }
                | AbstractOperation::ElementViewFixedArray { source, .. }
                | AbstractOperation::MoveStructuralValue { source, .. }
                | AbstractOperation::PackedIntegerUnary { source, .. }
                | AbstractOperation::PackedFloatUnary { source, .. }
                | AbstractOperation::EstablishAccessReference { source, .. }
                | AbstractOperation::UpgradeMutability { source, .. }
                | AbstractOperation::EstablishReference { source, .. }
                | AbstractOperation::ReleaseActivationClaim { source, .. }
                | AbstractOperation::SplitActivationClaim { source, .. }
                | AbstractOperation::GlobalDescriptorTable { source, .. }
                | AbstractOperation::FxState { source, .. } => {
                    live_places.insert(source.place, true);
                }
                AbstractOperation::DecomposeStructuralValue { subject, .. } => {
                    live_places.insert(subject.place, true);
                }
                AbstractOperation::IntegerConstant { observed, .. } => {
                    if let Some(argument) = observed {
                        live_places.insert(argument.place, true);
                    }
                }
                AbstractOperation::MoveStructuralField { source, .. } => {
                    live_places.insert(source.place(), true);
                }
                AbstractOperation::ByteSequencePredicate { operand, .. } => {
                    mark_byte_operand(operand, &mut live_places);
                }
                AbstractOperation::ByteSequenceEqual { left, right, .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. } => {
                    mark_byte_operand(left, &mut live_places);
                    mark_byte_operand(right, &mut live_places);
                }
                AbstractOperation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                }
                | AbstractOperation::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | AbstractOperation::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => {
                    live_places.insert(*destination, true);
                    live_places.insert(*source, true);
                }
                AbstractOperation::PrimitiveLocalStore { destination, .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { destination, .. } => {
                    live_places.insert(*destination, true);
                }
                AbstractOperation::ByteSequenceWrite { destination, .. }
                | AbstractOperation::ElementViewWrite { destination, .. } => {
                    live_places.insert(destination.place, true);
                }
                AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
                | AbstractOperation::StructuralScalarFieldStore { destination, .. } => {
                    live_places.insert(destination.place(), true);
                }
                AbstractOperation::StoreStructuralField {
                    destination, value, ..
                } => {
                    live_places.insert(destination.place(), true);
                    live_places.insert(value.place, true);
                }
                AbstractOperation::PackedIntegerBinary { left, right, .. }
                | AbstractOperation::PackedFloatBinary { left, right, .. } => {
                    live_places.insert(left.place, true);
                    live_places.insert(right.place, true);
                }
                AbstractOperation::PackedIntegerTernary { a, b, c, .. }
                | AbstractOperation::PackedFloatTernary { a, b, c, .. } => {
                    live_places.insert(a.place, true);
                    live_places.insert(b.place, true);
                    live_places.insert(c.place, true);
                }
                AbstractOperation::TransformContent {
                    source, parents, ..
                } => {
                    live_places.insert(source.place, true);
                    for parent in parents {
                        live_places.insert(parent.place, true);
                    }
                }
                AbstractOperation::MergeActivationClaim { lower, upper, .. } => {
                    live_places.insert(lower.place, true);
                    live_places.insert(upper.place, true);
                }
                AbstractOperation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    live_places.insert(gdt.place, true);
                    live_places.insert(task_state.place, true);
                    live_places.insert(scratch.place, true);
                }
                AbstractOperation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    live_places.insert(gdt.place, true);
                    live_places.insert(scratch.place, true);
                }
                AbstractOperation::AtomicEvent { event, .. } => {
                    if let Some(place) = event.place() {
                        live_places.insert(place, true);
                    }
                }
                AbstractOperation::CallStructural {
                    structural_arguments,
                    ..
                }
                | AbstractOperation::BoundaryCall {
                    structural_arguments,
                    ..
                }
                | AbstractOperation::InvokeNoNormal {
                    structural_arguments,
                    ..
                }
                | AbstractOperation::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    for argument in structural_arguments {
                        live_places.insert(argument.place, true);
                    }
                }
                AbstractOperation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    for binding in structural_bindings {
                        live_places.insert(binding.argument.place, true);
                    }
                    mark_cleanup(cleanup_actions, &mut live_places);
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for successor in [when_true, when_false] {
                        for binding in &successor.structural_bindings {
                            live_places.insert(binding.argument.place, true);
                        }
                        mark_cleanup(&successor.cleanup_actions, &mut live_places);
                    }
                }
                AbstractOperation::StructuralCase { source, cases, .. } => {
                    live_places.insert(*source, true);
                    for edge in cases {
                        for binding in &edge.structural_bindings {
                            live_places.insert(binding.argument.place, true);
                        }
                        mark_cleanup(&edge.cleanup_actions, &mut live_places);
                    }
                }
                AbstractOperation::ReturnStructural {
                    source,
                    cleanup_actions,
                    ..
                } => {
                    live_places.insert(*source, true);
                    mark_cleanup(cleanup_actions, &mut live_places);
                }
                AbstractOperation::Return {
                    cleanup_actions, ..
                }
                | AbstractOperation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    mark_cleanup(cleanup_actions, &mut live_places);
                }
                AbstractOperation::PrivilegeExit {
                    restored_registers, ..
                } => {
                    if let Some(argument) = restored_registers {
                        live_places.insert(argument.place, true);
                    }
                }
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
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
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::Crash { .. } => {}
            }
        }
    }

    live_places
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::memory::NULL_GUARD_END;
    use abstract_operations::{
        AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractParameter, AbstractResult,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, ObligationId, OperationId,
    };
    use target::TargetProfile;
    use terminal_psi::{
        ArrayExtent, ElementViewRegion, SemanticFingerprint, StructuralArgument,
        StructuralMultiplicity, StructuralOperationResult, StructuralPathSegment,
        StructuralTypeDeclaration, TerminalIdentityIndex, TerminalPsiIdentity, VocabularyMarker,
    };

    fn make_type(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::default(),
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex::default(),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape,
            requires: Vec::new(),
        }
    }

    fn make_struct_result(place: u64, structural_type: u64) -> StructuralOperationResult {
        StructuralOperationResult {
            place: PlaceId::new(place).unwrap(),
            structural_type: StructuralTypeId::new(structural_type).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Default::default(),
            projected_qualifications: Default::default(),
            additional_input_qualifications: Default::default(),
            qualification_establishments: Default::default(),
            claims: Default::default(),
        }
    }

    fn make_plan(
        structural_types: Vec<StructuralTypeDeclaration>,
        functions: Vec<AbstractFunction>,
    ) -> AbstractOperationPlan {
        let entry = functions[0].machine;
        AbstractOperationPlan {
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([0u8; 32]),
            },
            entry,
            structural_types: structural_types.into(),
            boundary_machines: Vec::new(),
            provider_candidates: Vec::new(),
            callables: Default::default(),
            identities: Default::default(),
            proved_value_ranges: Default::default(),
            functions,
        }
    }

    fn make_function(
        machine: u64,
        parameters: Vec<AbstractParameter>,
        result: AbstractFunctionResult,
        operations: Vec<AbstractOperation>,
    ) -> AbstractFunction {
        let entry = BlockId::new(1).unwrap();
        AbstractFunction {
            machine: MachineId::new(machine).unwrap(),
            attachment: None,
            entry,
            parameters: parameters.into(),
            structural_parameters: std::sync::Arc::from([]),
            result,
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
            blocks: vec![AbstractBlock {
                block: entry,
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations,
            }],
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
        }
    }

    fn scalar_i32() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap())
    }

    fn scalar_u8() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap())
    }

    fn const_i32_op(op_id: u64, value_id: u64, value: i32) -> AbstractOperation {
        AbstractOperation::IntegerConstant {
            psi_operation: OperationId::new(op_id).unwrap(),
            observed: None,
            result: ValueId::new(value_id).unwrap(),
            scalar_type: scalar_i32(),
            value: IntegerValue::Signed(i128::from(value)),
        }
    }

    #[test]
    fn read_only_scalar_array_interns_into_static_data_and_deduplicates_across_functions() {
        let elem_type = make_type(1, StructuralTypeShape::PrimitiveScalar(scalar_i32()));
        let array_type = make_type(
            2,
            StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(1).unwrap(),
                length: ArrayExtent::Literal(4),
            },
        );
        let build_reader = |machine: u64| {
            let v0 = ValueId::new(1).unwrap();
            let v1 = ValueId::new(2).unwrap();
            let v2 = ValueId::new(3).unwrap();
            let v3 = ValueId::new(4).unwrap();
            let loaded = ValueId::new(5).unwrap();
            let ret = ValueId::new(6).unwrap();
            let array_place = PlaceId::new(1).unwrap();
            make_function(
                machine,
                Vec::new(),
                AbstractFunctionResult::Scalar(AbstractResult {
                    value: ret,
                    scalar_type: scalar_i32(),
                }),
                vec![
                    const_i32_op(1, 1, 10),
                    const_i32_op(2, 2, 20),
                    const_i32_op(3, 3, 30),
                    const_i32_op(4, 4, 40),
                    AbstractOperation::EstablishScalarArray {
                        psi_operation: OperationId::new(5).unwrap(),
                        result: make_struct_result(1, 2),
                        elements: vec![v0, v1, v2, v3],
                    },
                    AbstractOperation::PrimitiveScalarRead {
                        storage_scalar: scalar_i32(),
                        psi_operation: OperationId::new(6).unwrap(),
                        result: AbstractResult {
                            value: loaded,
                            scalar_type: scalar_i32(),
                        },
                        source: array_place,
                        path: vec![StructuralPathSegment::FixedIndex(2)],
                    },
                    AbstractOperation::Return {
                        psi_edge: EdgeId::new(1).unwrap(),
                        result: ret,
                        value: loaded,
                        scalar_type: scalar_i32(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )
        };

        let plan = make_plan(
            vec![elem_type, array_type],
            vec![build_reader(1), build_reader(2)],
        );
        let target = TargetProfile::Wasm32Freestanding.native_target();
        let layouts = WasmLayouts::build(&plan.structural_types, &target);
        let mut arena = MemoryArena::new(false, false, None);

        let constants = pre_intern_module_static_constants(&plan, &layouts, &mut arena);
        let place_1 = PlaceId::new(1).unwrap();
        let first_address = constants
            .for_machine(MachineId::new(1).unwrap())
            .read_only_address(place_1)
            .expect("read-only constant array must map into static .data");
        let second_address = constants
            .for_machine(MachineId::new(2).unwrap())
            .read_only_address(place_1)
            .expect("second function must reuse deduplicated .data address");

        assert_eq!(first_address, NULL_GUARD_END);
        assert_eq!(first_address, second_address);
        assert_eq!(arena.static_data_len(), 16);
        assert_eq!(
            constants
                .for_machine(MachineId::new(1).unwrap())
                .action_for_place(place_1),
            Some(StaticPlaceLowering::Elided)
        );
    }

    #[test]
    fn mutable_and_escaped_constant_arrays_fail_closed_to_copy_or_zero_fill() {
        let byte_type = make_type(1, StructuralTypeShape::PrimitiveScalar(scalar_u8()));
        let byte_array = make_type(
            2,
            StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(1).unwrap(),
                length: ArrayExtent::Literal(4),
            },
        );
        let mutable_byte_view = make_type(
            3,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        );

        let mut_array_place = PlaceId::new(1).unwrap();
        let view_place = PlaceId::new(2).unwrap();
        let zero_array_place = PlaceId::new(3).unwrap();
        let address_escaped_place = PlaceId::new(4).unwrap();

        let function = make_function(
            1,
            Vec::new(),
            AbstractFunctionResult::Unit,
            vec![
                // Non-zero constant byte array mutated through a mutable ByteSequence view.
                AbstractOperation::IntegerConstant {
                    psi_operation: OperationId::new(1).unwrap(),
                    observed: None,
                    result: ValueId::new(1).unwrap(),
                    scalar_type: scalar_u8(),
                    value: IntegerValue::Unsigned(7),
                },
                AbstractOperation::IntegerConstant {
                    psi_operation: OperationId::new(2).unwrap(),
                    observed: None,
                    result: ValueId::new(2).unwrap(),
                    scalar_type: scalar_u8(),
                    value: IntegerValue::Unsigned(0),
                },
                AbstractOperation::EstablishScalarArray {
                    psi_operation: OperationId::new(3).unwrap(),
                    result: make_struct_result(1, 2),
                    elements: vec![
                        ValueId::new(1).unwrap(),
                        ValueId::new(1).unwrap(),
                        ValueId::new(1).unwrap(),
                        ValueId::new(1).unwrap(),
                    ],
                },
                AbstractOperation::EstablishElementView {
                    psi_operation: OperationId::new(4).unwrap(),
                    result: make_struct_result(2, 3),
                    destination: view_place,
                    source: StructuralArgument {
                        place: mut_array_place,
                        access: StructuralAccess::MutableBorrow,
                        path: Vec::new().into(),
                    },
                    element: StructuralTypeId::new(1).unwrap(),
                    region: ElementViewRegion::WholeCollection,
                },
                // All-zero mutable constant array -> ZeroFill (0 bytes in static .data).
                AbstractOperation::EstablishScalarArray {
                    psi_operation: OperationId::new(5).unwrap(),
                    result: make_struct_result(3, 2),
                    elements: vec![
                        ValueId::new(2).unwrap(),
                        ValueId::new(2).unwrap(),
                        ValueId::new(2).unwrap(),
                        ValueId::new(2).unwrap(),
                    ],
                },
                AbstractOperation::ByteSequenceWrite {
                    psi_operation: OperationId::new(6).unwrap(),
                    destination: StructuralArgument {
                        place: zero_array_place,
                        access: StructuralAccess::MutableBorrow,
                        path: Vec::new().into(),
                    },
                    index: ValueId::new(2).unwrap(),
                    value: ValueId::new(1).unwrap(),
                    length: ValueId::new(1).unwrap(),
                    obligation: ObligationId::new(1).unwrap(),
                },
                // Address-observed constant array -> CopyFromStatic, never read-only .rodata.
                AbstractOperation::EstablishScalarArray {
                    psi_operation: OperationId::new(7).unwrap(),
                    result: make_struct_result(4, 2),
                    elements: vec![
                        ValueId::new(1).unwrap(),
                        ValueId::new(2).unwrap(),
                        ValueId::new(1).unwrap(),
                        ValueId::new(2).unwrap(),
                    ],
                },
                AbstractOperation::ObserveStorageLocation {
                    query: StorageLocationQuery::Address,
                    psi_operation: OperationId::new(8).unwrap(),
                    result: AbstractResult {
                        value: ValueId::new(3).unwrap(),
                        scalar_type: ScalarType::Integer(IntegerType::address(32).unwrap()),
                    },
                    source: address_escaped_place,
                    path: Vec::new(),
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new(),
                },
            ],
        );

        let plan = make_plan(
            vec![byte_type, byte_array, mutable_byte_view],
            vec![function],
        );
        let target = TargetProfile::Wasm32Freestanding.native_target();
        let layouts = WasmLayouts::build(&plan.structural_types, &target);
        let mut arena = MemoryArena::new(false, false, None);

        let constants = pre_intern_module_static_constants(&plan, &layouts, &mut arena);
        let fn_constants = constants.for_machine(MachineId::new(1).unwrap());

        assert_eq!(fn_constants.read_only_address(mut_array_place), None);
        assert!(matches!(
            fn_constants.action_for_place(mut_array_place),
            Some(StaticPlaceLowering::CopyFromStatic { byte_length: 4, .. })
        ));
        assert_eq!(fn_constants.read_only_address(zero_array_place), None);
        assert_eq!(
            fn_constants.action_for_place(zero_array_place),
            Some(StaticPlaceLowering::ZeroFill { byte_length: 4 })
        );
        assert_eq!(fn_constants.read_only_address(address_escaped_place), None);
        assert!(matches!(
            fn_constants.action_for_place(address_escaped_place),
            Some(StaticPlaceLowering::CopyFromStatic { byte_length: 4, .. })
        ));
        // Only the two 4-byte non-zero blobs were interned; the all-zero array added 0 bytes.
        assert_eq!(arena.static_data_len(), 8);
    }

    #[test]
    fn nested_structural_array_folds_into_one_static_blob_without_interning_dead_children() {
        let elem_type = make_type(1, StructuralTypeShape::PrimitiveScalar(scalar_i32()));
        let row_type = make_type(
            2,
            StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(1).unwrap(),
                length: ArrayExtent::Literal(2),
            },
        );
        let matrix_type = make_type(
            3,
            StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(2).unwrap(),
                length: ArrayExtent::Literal(2),
            },
        );
        let row_a = PlaceId::new(1).unwrap();
        let row_b = PlaceId::new(2).unwrap();
        let matrix = PlaceId::new(3).unwrap();
        let loaded = ValueId::new(5).unwrap();
        let ret = ValueId::new(6).unwrap();

        let function = make_function(
            1,
            Vec::new(),
            AbstractFunctionResult::Scalar(AbstractResult {
                value: ret,
                scalar_type: scalar_i32(),
            }),
            vec![
                const_i32_op(1, 1, 11),
                const_i32_op(2, 2, 22),
                const_i32_op(3, 3, 33),
                const_i32_op(4, 4, 44),
                AbstractOperation::EstablishScalarArray {
                    psi_operation: OperationId::new(5).unwrap(),
                    result: make_struct_result(1, 2),
                    elements: vec![ValueId::new(1).unwrap(), ValueId::new(2).unwrap()],
                },
                AbstractOperation::EstablishScalarArray {
                    psi_operation: OperationId::new(6).unwrap(),
                    result: make_struct_result(2, 2),
                    elements: vec![ValueId::new(3).unwrap(), ValueId::new(4).unwrap()],
                },
                AbstractOperation::EstablishStructuralArray {
                    psi_operation: OperationId::new(7).unwrap(),
                    result: make_struct_result(3, 3),
                    elements: vec![
                        StructuralArgument {
                            place: row_a,
                            access: StructuralAccess::Owned,
                            path: Vec::new().into(),
                        },
                        StructuralArgument {
                            place: row_b,
                            access: StructuralAccess::Owned,
                            path: Vec::new().into(),
                        },
                    ],
                },
                AbstractOperation::PrimitiveScalarRead {
                    storage_scalar: scalar_i32(),
                    psi_operation: OperationId::new(8).unwrap(),
                    result: AbstractResult {
                        value: loaded,
                        scalar_type: scalar_i32(),
                    },
                    source: matrix,
                    path: vec![
                        StructuralPathSegment::FixedIndex(1),
                        StructuralPathSegment::FixedIndex(0),
                    ],
                },
                AbstractOperation::Return {
                    psi_edge: EdgeId::new(1).unwrap(),
                    result: ret,
                    value: loaded,
                    scalar_type: scalar_i32(),
                    cleanup_actions: Vec::new(),
                },
            ],
        );

        let plan = make_plan(vec![elem_type, row_type, matrix_type], vec![function]);
        let target = TargetProfile::Wasm32Freestanding.native_target();
        let layouts = WasmLayouts::build(&plan.structural_types, &target);
        let mut arena = MemoryArena::new(false, false, None);

        let constants = pre_intern_module_static_constants(&plan, &layouts, &mut arena);
        let fn_constants = constants.for_machine(MachineId::new(1).unwrap());

        assert_eq!(fn_constants.read_only_address(row_a), None);
        assert_eq!(fn_constants.read_only_address(row_b), None);
        assert_eq!(
            fn_constants.action_for_place(row_a),
            Some(StaticPlaceLowering::Elided)
        );
        assert_eq!(
            fn_constants.action_for_place(row_b),
            Some(StaticPlaceLowering::Elided)
        );
        assert_eq!(fn_constants.read_only_address(matrix), Some(NULL_GUARD_END));
        assert_eq!(
            fn_constants.action_for_place(matrix),
            Some(StaticPlaceLowering::Elided)
        );
        // Only the 16-byte folded 2x2 matrix is interned; dead child rows consume 0 static bytes.
        assert_eq!(arena.static_data_len(), 16);
    }
}
