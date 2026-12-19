// Reconstructs scalar expressions, constant literals, and native-address origins across a `PsiOptimizationFunction`.

use super::{O, kernel};
use optimization_unit::{OptimizationEdge, OptimizationNode, PsiOptimizationFunction};
use semantic_vocabulary::{BlockId, IntegerValue, ScalarTerm as T, ScalarType, ValueId};

mod case_conditions;
struct ScalarDefinition<'function> {
    node: &'function OptimizationNode,
    position: (BlockId, usize),
}

struct IncomingEdge<'function> {
    source: (BlockId, usize),
    edge: &'function OptimizationEdge,
}

trait DenseKey: Copy + Ord {
    fn raw(self) -> u64;
}

impl DenseKey for ValueId {
    #[inline]
    fn raw(self) -> u64 {
        self.get()
    }
}

impl DenseKey for BlockId {
    #[inline]
    fn raw(self) -> u64 {
        self.get()
    }
}

fn build_first_wins<K: Copy + Ord, V>(mut rows: Vec<(K, V)>) -> Vec<(K, V)> {
    if rows.len() <= 1 || rows.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        return rows;
    }
    if !rows.is_sorted_by_key(|row| row.0) {
        rows.sort_by_key(|row| row.0);
    }
    rows.dedup_by(|later, earlier| later.0 == earlier.0);
    rows
}

fn build_last_wins<K: Copy + Ord, V>(mut rows: Vec<(K, V)>) -> Vec<(K, V)> {
    if rows.len() <= 1 || rows.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        return rows;
    }
    if !rows.is_sorted_by_key(|row| row.0) {
        rows.sort_by_key(|row| row.0);
    }
    let mut write = 0usize;
    for read in 1..rows.len() {
        if rows[write].0 == rows[read].0 {
            rows.swap(write, read);
        } else {
            write += 1;
            if write != read {
                rows.swap(write, read);
            }
        }
    }
    rows.truncate(write + 1);
    rows
}

// :DenseIdFastPath
#[inline]
fn lookup<K: DenseKey, V>(rows: &[(K, V)], key: K) -> Option<&V> {
    if let Some(direct_index) = (key.raw() as usize).checked_sub(1)
        && let Some((candidate, value)) = rows.get(direct_index)
        && *candidate == key
    {
        return Some(value);
    }
    rows.binary_search_by_key(&key, |(candidate, _)| *candidate)
        .ok()
        .map(|position| &rows[position].1)
}

fn storage_home(
    function: &PsiOptimizationFunction,
    place: semantic_vocabulary::PlaceId,
    at: terminal_semantics::storage::native_borrows::Position,
) -> terminal_semantics::storage::native_borrows::StorageHome<'_> {
    use terminal_semantics::storage::native_borrows::StorageHome;
    if let Some((ordinal, parameter)) = function
        .structural_parameters
        .iter()
        .enumerate()
        .find(|(_, p)| p.place == place)
    {
        return StorageHome::Formal(ordinal, parameter.access, parameter.structural_type);
    }
    // Recognize a fresh reference established immediately before the address
    // observation so native-borrow tracing can look through it to its source.
    if let Some(previous) = at.1.checked_sub(1)
        && let Some(node) = function
            .block(at.0)
            .and_then(|b| b.nodes.get(previous as usize))
        && let O::EstablishReference {
            result,
            source,
            storage: None,
            ..
        } = &node.operation
        && result.place == place
    {
        return StorageHome::FreshReference(source, (at.0, previous));
    }
    function
        .block_nodes()
        .find_map(|node| match &node.operation {
            O::EstablishPrimitiveLocal { result, .. }
            | O::EstablishStructuralLocal { result, .. }
            | O::EstablishZeroedStructural { result, .. }
            | O::EstablishRecord { result, .. }
            | O::EstablishCase { result, .. }
            | O::EstablishScalarArray { result, .. }
            | O::EstablishStructuralArray { result, .. }
            | O::CallStructural {
                result: abstract_operations::AbstractStructuralCallResult::Structural { result, .. },
                ..
            }
                if result.place == place =>
            {
                Some(StorageHome::Local(result.structural_type))
            }
            O::EstablishActivationClaim { .. } | O::ReleaseActivationClaim { .. } | O::SplitActivationClaim { .. } | O::MergeActivationClaim { .. } | O::EstablishNativeCodeLayout { .. } | O::MachineAddress { .. } | O::ActivateTaskRegister { .. } | O::ReloadSegmentDescriptors { .. } | O::ReadSegmentSelector { .. } | O::ReadTaskRegister { .. } | O::GlobalDescriptorTable { .. } | O::FxState { .. } | O::ObserveStorageLocation { .. } | O::EstablishScalarArray { .. } | O::EstablishStructuralArray { .. } | O::EstablishPrimitiveLocal { .. } | O::PrimitiveLocalStore { .. } | O::PrimitiveScalarRead { .. } | O::StructuralCaseMembership { .. } | O::ByteSequenceSubslice { .. } | O::ByteSequenceRead { .. } | O::ByteSequencePredicate { .. } | O::ByteSequenceEqual { .. } | O::ByteSequenceWrite { .. } | O::StructuralByteSequenceFieldByteStore { .. } | O::ByteSequenceStore { .. } | O::StructuralByteSequenceFieldStore { .. } | O::StructuralByteViewFieldStore { .. } | O::StructuralByteSequenceFieldRead { .. } | O::StructuralByteSequenceFieldLength { .. } | O::ByteSequenceLength { .. } | O::EstablishElementView { .. } | O::ElementViewLength { .. } | O::ElementViewRead { .. } | O::ElementViewWrite { .. } | O::ElementViewSubslice { .. } | O::ElementViewFixedArray { .. } | O::WriteOnlyPrimitiveStore { .. } | O::StructuralScalarFieldStore { .. } | O::MoveStructuralField { .. } | O::MoveStructuralValue { .. } | O::DecomposeStructuralValue { .. } | O::TransformContent { .. } | O::PackedIntegerUnary { .. } | O::PackedIntegerBinary { .. } | O::PackedFloatUnary { .. } | O::PackedFloatBinary { .. } | O::PackedIntegerTernary { .. } | O::PackedFloatTernary { .. } | O::StructuralLeafCopy { .. } | O::StoreStructuralField { .. } | O::AtomicEvent { .. } | O::EstablishCase { .. } | O::EstablishByteSequenceConcatenation { .. } | O::EstablishByteSequenceLiteral { .. } | O::EstablishTrivialAffineLocal { .. } | O::EstablishZeroedStructural { .. } | O::EstablishStructuralLocal { .. } | O::EstablishRecord { .. } | O::CallStructural { .. } | O::SelectMachine { .. } | O::BoundaryCall { .. } | O::PortWrite { .. } | O::RegisterAccess { .. } | O::Call { .. } | O::IntegerConstant { .. } | O::IeeeFloatConstant { .. } | O::FloatResultPolicy { .. } | O::NearestIeeeFloatFusedMultiplyAdd { .. } | O::IeeeFloatCompare { .. } | O::BooleanConstant { .. } | O::StructuralScalarFieldRead { .. } | O::BooleanNot { .. } | O::BooleanEqual { .. } | O::IntegerEqual { .. } | O::IntegerLessThan { .. } | O::IntegerLessOrEqual { .. } | O::IntegerBitwiseNot { .. } | O::IntegerBitOp { .. } | O::IntegerWiden { .. } | O::IntegerExactCast { .. } | O::ScalarRepresentationView { .. } | O::IntegerBitwiseAnd { .. } | O::IntegerBitwiseOr { .. } | O::IntegerBitwiseXor { .. } | O::IntegerShift { .. } | O::IntegerArithmetic { .. } | O::TrappingInteger { .. } | O::Jump { .. } | O::Conditional { .. } | O::StructuralCase { .. } | O::Return { .. } | O::ReturnUnit { .. } | O::ReturnStructural { .. } | O::EstablishAccessReference { .. } | O::BorrowAt { .. } | O::UpgradeMutability { .. } | O::EstablishReference { .. } | O::ReleaseReference { .. } | O::EliminateEmpty { .. } | O::InvokeNoNormal { .. } | O::ExternalCompletion { .. } | O::Crash { .. } | O::PrivilegeExit { .. } => None,
        })
        .unwrap_or(StorageHome::Other)
}

pub(crate) struct ScalarExpressions<'function> {
    entry: BlockId,
    formals: Vec<ValueId>,             // Sorted function scalar parameter IDs.
    types: Vec<(ValueId, ScalarType)>, // Sorted by `ValueId` (last-wins on duplicate IDs).
    constants: std::cell::RefCell<terminal_semantics::ScalarConstants>, // Lazy constant-propagation memo table.
    definitions: Vec<(ValueId, ScalarDefinition<'function>)>, // Sorted by `ValueId` (first-wins).
    booleans: Vec<(ValueId, bool)>,                           // Sorted by `ValueId` (first-wins).
    integers: Vec<(ValueId, (ScalarType, IntegerValue))>,     // Sorted by `ValueId` (first-wins).
    owners: Vec<(ValueId, BlockId)>, // Maps each block parameter `ValueId` to its owning block (sorted, first-wins).
    incoming: Vec<(BlockId, IncomingEdge<'function>)>, // Sorted by target `BlockId` for range lookup via `partition_point`.
    blocks: Vec<(BlockId, &'function optimization_unit::OptimizationBlock)>, // Sorted by `BlockId` (last-wins).
}

impl<'function> ScalarExpressions<'function> {
    pub(crate) fn new(function: &'function PsiOptimizationFunction) -> Self {
        let mut formals: Vec<_> = function
            .parameters
            .iter()
            .map(|formal| formal.value)
            .collect();
        if formals.len() > 1 && !formals.is_sorted() {
            formals.sort_unstable();
        }
        let mut block_param_count = 0usize;
        let mut definition_count = 0usize;
        let mut incoming_count = 0usize;
        for block in &function.blocks {
            block_param_count += block.parameters.len();
            for node in &block.nodes {
                definition_count += node.definitions.len();
                incoming_count += node.successors.len();
            }
        }
        let mut types: Vec<(ValueId, ScalarType)> =
            Vec::with_capacity(function.parameters.len() + block_param_count + definition_count);
        for parameter in &function.parameters {
            types.push((parameter.value, parameter.scalar_type));
        }
        let mut blocks = Vec::with_capacity(function.blocks.len());
        let mut owners = Vec::with_capacity(block_param_count);
        for block in &function.blocks {
            blocks.push((block.id, block));
            for parameter in &block.parameters {
                types.push((parameter.value, parameter.scalar_type));
                owners.push((parameter.value, block.id));
            }
        }
        let blocks = build_last_wins(blocks);
        let mut definitions = Vec::with_capacity(definition_count);
        let mut booleans = Vec::new();
        let mut integers = Vec::new();
        let mut incoming = Vec::with_capacity(incoming_count);
        for block in &function.blocks {
            for (index, node) in block.nodes.iter().enumerate() {
                for definition in &node.definitions {
                    types.push((definition.value, definition.scalar_type));
                    definitions.push((
                        definition.value,
                        ScalarDefinition {
                            node,
                            position: (block.id, index),
                        },
                    ));
                }
                match node.operation {
                    O::BooleanConstant { result, value, .. } => {
                        booleans.push((result, value));
                    }
                    O::IntegerConstant {
                        result,
                        scalar_type,
                        value,
                        ..
                    } => {
                        integers.push((result, (scalar_type, value)));
                    }
                    O::EstablishActivationClaim { .. }
                    | O::ReleaseActivationClaim { .. }
                    | O::SplitActivationClaim { .. }
                    | O::MergeActivationClaim { .. }
                    | O::EstablishNativeCodeLayout { .. }
                    | O::MachineAddress { .. }
                    | O::ActivateTaskRegister { .. }
                    | O::ReloadSegmentDescriptors { .. }
                    | O::ReadSegmentSelector { .. }
                    | O::ReadTaskRegister { .. }
                    | O::GlobalDescriptorTable { .. }
                    | O::FxState { .. }
                    | O::ObserveStorageLocation { .. }
                    | O::EstablishScalarArray { .. }
                    | O::EstablishStructuralArray { .. }
                    | O::EstablishPrimitiveLocal { .. }
                    | O::PrimitiveLocalStore { .. }
                    | O::PrimitiveScalarRead { .. }
                    | O::StructuralCaseMembership { .. }
                    | O::ByteSequenceSubslice { .. }
                    | O::ByteSequenceRead { .. }
                    | O::ByteSequencePredicate { .. }
                    | O::ByteSequenceEqual { .. }
                    | O::ByteSequenceWrite { .. }
                    | O::StructuralByteSequenceFieldByteStore { .. }
                    | O::ByteSequenceStore { .. }
                    | O::StructuralByteSequenceFieldStore { .. }
                    | O::StructuralByteViewFieldStore { .. }
                    | O::StructuralByteSequenceFieldRead { .. }
                    | O::StructuralByteSequenceFieldLength { .. }
                    | O::ByteSequenceLength { .. }
                    | O::EstablishElementView { .. }
                    | O::ElementViewLength { .. }
                    | O::ElementViewRead { .. }
                    | O::ElementViewWrite { .. }
                    | O::ElementViewSubslice { .. }
                    | O::ElementViewFixedArray { .. }
                    | O::WriteOnlyPrimitiveStore { .. }
                    | O::StructuralScalarFieldStore { .. }
                    | O::MoveStructuralField { .. }
                    | O::MoveStructuralValue { .. }
                    | O::DecomposeStructuralValue { .. }
                    | O::TransformContent { .. }
                    | O::PackedIntegerUnary { .. }
                    | O::PackedIntegerBinary { .. }
                    | O::PackedFloatUnary { .. }
                    | O::PackedFloatBinary { .. }
                    | O::PackedIntegerTernary { .. }
                    | O::PackedFloatTernary { .. }
                    | O::StructuralLeafCopy { .. }
                    | O::StoreStructuralField { .. }
                    | O::AtomicEvent { .. }
                    | O::EstablishCase { .. }
                    | O::EstablishByteSequenceConcatenation { .. }
                    | O::EstablishByteSequenceLiteral { .. }
                    | O::EstablishTrivialAffineLocal { .. }
                    | O::EstablishZeroedStructural { .. }
                    | O::EstablishStructuralLocal { .. }
                    | O::EstablishRecord { .. }
                    | O::CallStructural { .. }
                    | O::SelectMachine { .. }
                    | O::BoundaryCall { .. }
                    | O::PortWrite { .. }
                    | O::RegisterAccess { .. }
                    | O::Call { .. }
                    | O::IeeeFloatConstant { .. }
                    | O::FloatResultPolicy { .. }
                    | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | O::IeeeFloatCompare { .. }
                    | O::StructuralScalarFieldRead { .. }
                    | O::BooleanNot { .. }
                    | O::BooleanEqual { .. }
                    | O::IntegerEqual { .. }
                    | O::IntegerLessThan { .. }
                    | O::IntegerLessOrEqual { .. }
                    | O::IntegerBitwiseNot { .. }
                    | O::IntegerBitOp { .. }
                    | O::IntegerWiden { .. }
                    | O::IntegerExactCast { .. }
                    | O::ScalarRepresentationView { .. }
                    | O::IntegerBitwiseAnd { .. }
                    | O::IntegerBitwiseOr { .. }
                    | O::IntegerBitwiseXor { .. }
                    | O::IntegerShift { .. }
                    | O::IntegerArithmetic { .. }
                    | O::TrappingInteger { .. }
                    | O::Jump { .. }
                    | O::Conditional { .. }
                    | O::StructuralCase { .. }
                    | O::Return { .. }
                    | O::ReturnUnit { .. }
                    | O::ReturnStructural { .. }
                    | O::EstablishAccessReference { .. }
                    | O::BorrowAt { .. }
                    | O::UpgradeMutability { .. }
                    | O::EstablishReference { .. }
                    | O::ReleaseReference { .. }
                    | O::EliminateEmpty { .. }
                    | O::InvokeNoNormal { .. }
                    | O::ExternalCompletion { .. }
                    | O::Crash { .. }
                    | O::PrivilegeExit { .. } => {}
                }
                for edge in &node.successors {
                    incoming.push((
                        edge.target,
                        IncomingEdge {
                            source: (block.id, index),
                            edge,
                        },
                    ));
                }
            }
        }
        let types = build_last_wins(types);
        let constants =
            terminal_semantics::ScalarConstants::for_values(types.iter().map(|(value, _)| *value));
        if incoming.len() > 1 && !incoming.is_sorted_by_key(|row| row.0) {
            incoming.sort_by_key(|row| row.0);
        }
        Self {
            entry: function.entry,
            formals,
            types,
            constants: std::cell::RefCell::new(constants),
            definitions: build_first_wins(definitions),
            booleans: build_first_wins(booleans),
            integers: build_first_wins(integers),
            owners: build_first_wins(owners),
            incoming,
            blocks,
        }
    }

    fn scalar_type(&self, value: ValueId) -> Option<ScalarType> {
        lookup(&self.types, value).copied()
    }

    fn definition(&self, value: ValueId) -> Option<&ScalarDefinition<'function>> {
        lookup(&self.definitions, value)
    }

    fn owner(&self, value: ValueId) -> Option<BlockId> {
        lookup(&self.owners, value).copied()
    }

    fn incoming_edges(&self, block: BlockId) -> &[(BlockId, IncomingEdge<'function>)] {
        let start = self
            .incoming
            .partition_point(|(candidate, _)| *candidate < block);
        let end =
            start + self.incoming[start..].partition_point(|(candidate, _)| *candidate <= block);
        &self.incoming[start..end]
    }

    fn block(&self, block: BlockId) -> Option<&'function optimization_unit::OptimizationBlock> {
        lookup(&self.blocks, block).copied()
    }

    pub(super) fn is_formal(&self, value: ValueId) -> bool {
        let direct_hit = (value.get() as usize)
            .checked_sub(1)
            .is_some_and(|index| self.formals.get(index) == Some(&value));
        direct_hit || self.formals.binary_search(&value).is_ok()
    }

    pub(super) fn native_address(
        &self,
        functions: &[&PsiOptimizationFunction],
        shapes: &[terminal_psi::StructuralTypeDeclaration],
        value: ValueId,
    ) -> terminal_semantics::storage::native_borrows::NativeAddressOrigin<
        terminal_psi::StructuralArgument,
    > {
        use terminal_semantics::storage::native_borrows::{
            AddressReturnBody, ReturnedStorage, trace_address,
        };
        trace_address(
            value,
            |v| self.address_definition(v),
            |id| {
                let mut matching = functions
                    .iter()
                    .copied()
                    .filter(|function| function.machine == id);
                let callee = matching.next()?;
                if matching.next().is_some() {
                    return None;
                }
                let results = callee
                    .block_nodes()
                    .filter_map(|node| match &node.operation {
                        O::Return { value, .. } => Some(*value),
                        O::EstablishActivationClaim { .. }
                        | O::ReleaseActivationClaim { .. }
                        | O::SplitActivationClaim { .. }
                        | O::MergeActivationClaim { .. }
                        | O::EstablishNativeCodeLayout { .. }
                        | O::MachineAddress { .. }
                        | O::ActivateTaskRegister { .. }
                        | O::ReloadSegmentDescriptors { .. }
                        | O::ReadSegmentSelector { .. }
                        | O::ReadTaskRegister { .. }
                        | O::GlobalDescriptorTable { .. }
                        | O::FxState { .. }
                        | O::ObserveStorageLocation { .. }
                        | O::EstablishScalarArray { .. }
                        | O::EstablishStructuralArray { .. }
                        | O::EstablishPrimitiveLocal { .. }
                        | O::PrimitiveLocalStore { .. }
                        | O::PrimitiveScalarRead { .. }
                        | O::StructuralCaseMembership { .. }
                        | O::ByteSequenceSubslice { .. }
                        | O::ByteSequenceRead { .. }
                        | O::ByteSequencePredicate { .. }
                        | O::ByteSequenceEqual { .. }
                        | O::ByteSequenceWrite { .. }
                        | O::StructuralByteSequenceFieldByteStore { .. }
                        | O::ByteSequenceStore { .. }
                        | O::StructuralByteSequenceFieldStore { .. }
                        | O::StructuralByteViewFieldStore { .. }
                        | O::StructuralByteSequenceFieldRead { .. }
                        | O::StructuralByteSequenceFieldLength { .. }
                        | O::ByteSequenceLength { .. }
                        | O::EstablishElementView { .. }
                        | O::ElementViewLength { .. }
                        | O::ElementViewRead { .. }
                        | O::ElementViewWrite { .. }
                        | O::ElementViewSubslice { .. }
                        | O::ElementViewFixedArray { .. }
                        | O::WriteOnlyPrimitiveStore { .. }
                        | O::StructuralScalarFieldStore { .. }
                        | O::MoveStructuralField { .. }
                        | O::MoveStructuralValue { .. }
                        | O::DecomposeStructuralValue { .. }
                        | O::TransformContent { .. }
                        | O::PackedIntegerUnary { .. }
                        | O::PackedIntegerBinary { .. }
                        | O::PackedFloatUnary { .. }
                        | O::PackedFloatBinary { .. }
                        | O::PackedIntegerTernary { .. }
                        | O::PackedFloatTernary { .. }
                        | O::StructuralLeafCopy { .. }
                        | O::StoreStructuralField { .. }
                        | O::AtomicEvent { .. }
                        | O::EstablishCase { .. }
                        | O::EstablishByteSequenceConcatenation { .. }
                        | O::EstablishByteSequenceLiteral { .. }
                        | O::EstablishTrivialAffineLocal { .. }
                        | O::EstablishZeroedStructural { .. }
                        | O::EstablishStructuralLocal { .. }
                        | O::EstablishRecord { .. }
                        | O::CallStructural { .. }
                        | O::SelectMachine { .. }
                        | O::BoundaryCall { .. }
                        | O::PortWrite { .. }
                        | O::RegisterAccess { .. }
                        | O::Call { .. }
                        | O::IntegerConstant { .. }
                        | O::IeeeFloatConstant { .. }
                        | O::FloatResultPolicy { .. }
                        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | O::IeeeFloatCompare { .. }
                        | O::BooleanConstant { .. }
                        | O::StructuralScalarFieldRead { .. }
                        | O::BooleanNot { .. }
                        | O::BooleanEqual { .. }
                        | O::IntegerEqual { .. }
                        | O::IntegerLessThan { .. }
                        | O::IntegerLessOrEqual { .. }
                        | O::IntegerBitwiseNot { .. }
                        | O::IntegerBitOp { .. }
                        | O::IntegerWiden { .. }
                        | O::IntegerExactCast { .. }
                        | O::ScalarRepresentationView { .. }
                        | O::IntegerBitwiseAnd { .. }
                        | O::IntegerBitwiseOr { .. }
                        | O::IntegerBitwiseXor { .. }
                        | O::IntegerShift { .. }
                        | O::IntegerArithmetic { .. }
                        | O::TrappingInteger { .. }
                        | O::Jump { .. }
                        | O::Conditional { .. }
                        | O::StructuralCase { .. }
                        | O::ReturnUnit { .. }
                        | O::ReturnStructural { .. }
                        | O::EstablishAccessReference { .. }
                        | O::BorrowAt { .. }
                        | O::UpgradeMutability { .. }
                        | O::EstablishReference { .. }
                        | O::ReleaseReference { .. }
                        | O::EliminateEmpty { .. }
                        | O::InvokeNoNormal { .. }
                        | O::ExternalCompletion { .. }
                        | O::Crash { .. }
                        | O::PrivilegeExit { .. } => None,
                    })
                    .collect();
                let expressions = ScalarExpressions::new(callee);
                Some(AddressReturnBody::new(
                    callee.parameters.iter().map(|p| p.value).collect(),
                    results,
                    |v| expressions.address_definition(v),
                    |source, at| {
                        ReturnedStorage::classify(shapes, source, at, |place, cut| {
                            storage_home(callee, place, cut)
                        })
                    },
                ))
            },
        )
    }

    fn address_definition(
        &self,
        value: ValueId,
    ) -> terminal_semantics::storage::native_borrows::AddressDefinition<
        terminal_psi::StructuralArgument,
    > {
        use terminal_semantics::storage::native_borrows::{AddressCall, AddressDefinition};
        if let Some(definition) = self.definition(value) {
            if let Some(call) = definition.node.operation.module_invocation() {
                let (block, index) = definition.position;
                let Ok(index) = u32::try_from(index) else {
                    return AddressDefinition::Opaque;
                };
                return AddressDefinition::Call(AddressCall {
                    callee: call.callee,
                    scalars: call.arguments.to_vec(),
                    storage: call.structural_arguments.to_vec(),
                    at: (block, index),
                });
            }
            return match &definition.node.operation {
                O::ObserveStorageLocation {
                    query: terminal_psi::StorageLocationQuery::Address,
                    source,
                    path,
                    ..
                } => {
                    let (block, index) = definition.position;
                    let Ok(index) = u32::try_from(index) else {
                        return AddressDefinition::Opaque;
                    };
                    AddressDefinition::Storage(
                        terminal_psi::StructuralArgument {
                            place: *source,
                            path: path.clone(),
                            access: terminal_psi::StructuralAccess::SharedBorrow,
                        },
                        (block, index),
                    )
                }
                O::ScalarRepresentationView { operand, .. }
                | O::IntegerWiden { operand, .. }
                | O::IntegerExactCast { operand, .. } => AddressDefinition::Forward(*operand),
                O::IntegerArithmetic {
                    arithmetic,
                    left,
                    right,
                    ..
                } if matches!(
                    arithmetic.operator(),
                    abstract_operations::IntegerArithmeticOperator::Add
                        | abstract_operations::IntegerArithmeticOperator::Subtract
                ) =>
                {
                    AddressDefinition::Adjust(*left, *right)
                }
                O::EstablishActivationClaim { .. }
                | O::ReleaseActivationClaim { .. }
                | O::SplitActivationClaim { .. }
                | O::MergeActivationClaim { .. }
                | O::EstablishNativeCodeLayout { .. }
                | O::MachineAddress { .. }
                | O::ActivateTaskRegister { .. }
                | O::ReloadSegmentDescriptors { .. }
                | O::ReadSegmentSelector { .. }
                | O::ReadTaskRegister { .. }
                | O::GlobalDescriptorTable { .. }
                | O::FxState { .. }
                | O::ObserveStorageLocation { .. }
                | O::EstablishScalarArray { .. }
                | O::EstablishStructuralArray { .. }
                | O::EstablishPrimitiveLocal { .. }
                | O::PrimitiveLocalStore { .. }
                | O::PrimitiveScalarRead { .. }
                | O::StructuralCaseMembership { .. }
                | O::ByteSequenceSubslice { .. }
                | O::ByteSequenceRead { .. }
                | O::ByteSequencePredicate { .. }
                | O::ByteSequenceEqual { .. }
                | O::ByteSequenceWrite { .. }
                | O::StructuralByteSequenceFieldByteStore { .. }
                | O::ByteSequenceStore { .. }
                | O::StructuralByteSequenceFieldStore { .. }
                | O::StructuralByteViewFieldStore { .. }
                | O::StructuralByteSequenceFieldRead { .. }
                | O::StructuralByteSequenceFieldLength { .. }
                | O::ByteSequenceLength { .. }
                | O::EstablishElementView { .. }
                | O::ElementViewLength { .. }
                | O::ElementViewRead { .. }
                | O::ElementViewWrite { .. }
                | O::ElementViewSubslice { .. }
                | O::ElementViewFixedArray { .. }
                | O::WriteOnlyPrimitiveStore { .. }
                | O::StructuralScalarFieldStore { .. }
                | O::MoveStructuralField { .. }
                | O::MoveStructuralValue { .. }
                | O::DecomposeStructuralValue { .. }
                | O::TransformContent { .. }
                | O::PackedIntegerUnary { .. }
                | O::PackedIntegerBinary { .. }
                | O::PackedFloatUnary { .. }
                | O::PackedFloatBinary { .. }
                | O::PackedIntegerTernary { .. }
                | O::PackedFloatTernary { .. }
                | O::StructuralLeafCopy { .. }
                | O::StoreStructuralField { .. }
                | O::AtomicEvent { .. }
                | O::EstablishCase { .. }
                | O::EstablishByteSequenceConcatenation { .. }
                | O::EstablishByteSequenceLiteral { .. }
                | O::EstablishTrivialAffineLocal { .. }
                | O::EstablishZeroedStructural { .. }
                | O::EstablishStructuralLocal { .. }
                | O::EstablishRecord { .. }
                | O::CallStructural { .. }
                | O::SelectMachine { .. }
                | O::BoundaryCall { .. }
                | O::PortWrite { .. }
                | O::RegisterAccess { .. }
                | O::Call { .. }
                | O::IntegerConstant { .. }
                | O::IeeeFloatConstant { .. }
                | O::FloatResultPolicy { .. }
                | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                | O::IeeeFloatCompare { .. }
                | O::BooleanConstant { .. }
                | O::StructuralScalarFieldRead { .. }
                | O::BooleanNot { .. }
                | O::BooleanEqual { .. }
                | O::IntegerEqual { .. }
                | O::IntegerLessThan { .. }
                | O::IntegerLessOrEqual { .. }
                | O::IntegerBitwiseNot { .. }
                | O::IntegerBitOp { .. }
                | O::IntegerBitwiseAnd { .. }
                | O::IntegerBitwiseOr { .. }
                | O::IntegerBitwiseXor { .. }
                | O::IntegerShift { .. }
                | O::IntegerArithmetic { .. }
                | O::TrappingInteger { .. }
                | O::Jump { .. }
                | O::Conditional { .. }
                | O::StructuralCase { .. }
                | O::Return { .. }
                | O::ReturnUnit { .. }
                | O::ReturnStructural { .. }
                | O::EstablishAccessReference { .. }
                | O::BorrowAt { .. }
                | O::UpgradeMutability { .. }
                | O::EstablishReference { .. }
                | O::ReleaseReference { .. }
                | O::EliminateEmpty { .. }
                | O::InvokeNoNormal { .. }
                | O::ExternalCompletion { .. }
                | O::Crash { .. }
                | O::PrivilegeExit { .. } => AddressDefinition::Opaque,
            };
        }
        if self.is_formal(value) {
            return AddressDefinition::Parameter;
        }
        let Some(owner) = self.owner(value) else {
            return AddressDefinition::Opaque;
        };
        AddressDefinition::Incoming(
            self.incoming_edges(owner)
                .iter()
                .map(|(_, incoming)| incoming.edge.binding(value).map(|binding| binding.argument))
                .collect(),
        )
    }

    pub(crate) fn literal(&self, value: ValueId) -> Option<T> {
        if let Some(&literal) = lookup(&self.booleans, value) {
            return Some(T::Boolean(literal));
        }
        let (scalar_type, literal) = self.constants.borrow_mut().value(value, |value| {
            if let Some(&(scalar_type, literal)) = lookup(&self.integers, value) {
                return Some(terminal_semantics::ScalarConstantOrigin::Literal(
                    scalar_type,
                    literal,
                ));
            }
            let owner = self.owner(value)?;
            if owner == self.entry {
                return None;
            }
            let incoming = self
                .incoming_edges(owner)
                .iter()
                .map(|(_, incoming)| incoming.edge.binding(value).map(|binding| binding.argument))
                .collect::<Option<Vec<_>>>()?;
            Some(terminal_semantics::ScalarConstantOrigin::Incoming(incoming))
        })?;
        let ScalarType::Integer(integer) = scalar_type else {
            return None;
        };
        Some(T::Integer {
            scalar_type: integer,
            value: literal,
        })
    }

    pub(super) fn expression(&self, value: ValueId) -> Option<T> {
        let scalar_type = self.scalar_type(value)?;
        Some(
            kernel::scalar_payload_expression(value, &|value| {
                let scalar_type = self.scalar_type(value)?;
                if let Some(literal) = self.literal(value) {
                    return Some((scalar_type, Some(literal)));
                }
                let term = |value| Some(Box::new(T::value(value, self.scalar_type(value)?)));
                let integer = |value| self.scalar_type(value)?.as_integer();
                let denotation = self.definition(value).and_then(|definition| {
                    let node = definition.node;
                    Some(match &node.operation {
                        O::IntegerArithmetic {
                            arithmetic,
                            scalar_type,
                            left,
                            right,
                            ..
                        } => arithmetic.scalar_term(*scalar_type, *term(*left)?, *term(*right)?),
                        O::BooleanNot { operand, .. } => T::BooleanNot {
                            operand: term(*operand)?,
                        },
                        O::BooleanEqual { left, right, .. } => T::BooleanEqual {
                            left: term(*left)?,
                            right: term(*right)?,
                        },
                        O::IntegerEqual { left, right, .. } => T::IntegerEqual {
                            scalar_type: integer(*left)?,
                            left: term(*left)?,
                            right: term(*right)?,
                        },
                        O::IntegerLessThan { left, right, .. } => T::IntegerLessThan {
                            scalar_type: integer(*left)?,
                            left: term(*left)?,
                            right: term(*right)?,
                        },
                        O::IntegerLessOrEqual { left, right, .. } => T::IntegerLessOrEqual {
                            scalar_type: integer(*left)?,
                            left: term(*left)?,
                            right: term(*right)?,
                        },
                        O::EstablishActivationClaim { .. }
                        | O::ReleaseActivationClaim { .. }
                        | O::SplitActivationClaim { .. }
                        | O::MergeActivationClaim { .. }
                        | O::EstablishNativeCodeLayout { .. }
                        | O::MachineAddress { .. }
                        | O::ActivateTaskRegister { .. }
                        | O::ReloadSegmentDescriptors { .. }
                        | O::ReadSegmentSelector { .. }
                        | O::ReadTaskRegister { .. }
                        | O::GlobalDescriptorTable { .. }
                        | O::FxState { .. }
                        | O::ObserveStorageLocation { .. }
                        | O::EstablishScalarArray { .. }
                        | O::EstablishStructuralArray { .. }
                        | O::EstablishPrimitiveLocal { .. }
                        | O::PrimitiveLocalStore { .. }
                        | O::PrimitiveScalarRead { .. }
                        | O::StructuralCaseMembership { .. }
                        | O::ByteSequenceSubslice { .. }
                        | O::ByteSequenceRead { .. }
                        | O::ByteSequencePredicate { .. }
                        | O::ByteSequenceEqual { .. }
                        | O::ByteSequenceWrite { .. }
                        | O::StructuralByteSequenceFieldByteStore { .. }
                        | O::ByteSequenceStore { .. }
                        | O::StructuralByteSequenceFieldStore { .. }
                        | O::StructuralByteViewFieldStore { .. }
                        | O::StructuralByteSequenceFieldRead { .. }
                        | O::StructuralByteSequenceFieldLength { .. }
                        | O::ByteSequenceLength { .. }
                        | O::EstablishElementView { .. }
                        | O::ElementViewLength { .. }
                        | O::ElementViewRead { .. }
                        | O::ElementViewWrite { .. }
                        | O::ElementViewSubslice { .. }
                        | O::ElementViewFixedArray { .. }
                        | O::WriteOnlyPrimitiveStore { .. }
                        | O::StructuralScalarFieldStore { .. }
                        | O::MoveStructuralField { .. }
                        | O::MoveStructuralValue { .. }
                        | O::DecomposeStructuralValue { .. }
                        | O::TransformContent { .. }
                        | O::PackedIntegerUnary { .. }
                        | O::PackedIntegerBinary { .. }
                        | O::PackedFloatUnary { .. }
                        | O::PackedFloatBinary { .. }
                        | O::PackedIntegerTernary { .. }
                        | O::PackedFloatTernary { .. }
                        | O::StructuralLeafCopy { .. }
                        | O::StoreStructuralField { .. }
                        | O::AtomicEvent { .. }
                        | O::EstablishCase { .. }
                        | O::EstablishByteSequenceConcatenation { .. }
                        | O::EstablishByteSequenceLiteral { .. }
                        | O::EstablishTrivialAffineLocal { .. }
                        | O::EstablishZeroedStructural { .. }
                        | O::EstablishStructuralLocal { .. }
                        | O::EstablishRecord { .. }
                        | O::CallStructural { .. }
                        | O::SelectMachine { .. }
                        | O::BoundaryCall { .. }
                        | O::PortWrite { .. }
                        | O::RegisterAccess { .. }
                        | O::Call { .. }
                        | O::IntegerConstant { .. }
                        | O::IeeeFloatConstant { .. }
                        | O::FloatResultPolicy { .. }
                        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | O::IeeeFloatCompare { .. }
                        | O::BooleanConstant { .. }
                        | O::StructuralScalarFieldRead { .. }
                        | O::IntegerBitwiseNot { .. }
                        | O::IntegerBitOp { .. }
                        | O::IntegerWiden { .. }
                        | O::IntegerExactCast { .. }
                        | O::ScalarRepresentationView { .. }
                        | O::IntegerBitwiseAnd { .. }
                        | O::IntegerBitwiseOr { .. }
                        | O::IntegerBitwiseXor { .. }
                        | O::IntegerShift { .. }
                        | O::TrappingInteger { .. }
                        | O::Jump { .. }
                        | O::Conditional { .. }
                        | O::StructuralCase { .. }
                        | O::Return { .. }
                        | O::ReturnUnit { .. }
                        | O::ReturnStructural { .. }
                        | O::EstablishAccessReference { .. }
                        | O::BorrowAt { .. }
                        | O::UpgradeMutability { .. }
                        | O::EstablishReference { .. }
                        | O::ReleaseReference { .. }
                        | O::EliminateEmpty { .. }
                        | O::InvokeNoNormal { .. }
                        | O::ExternalCompletion { .. }
                        | O::Crash { .. }
                        | O::PrivilegeExit { .. } => return None,
                    })
                });
                Some((scalar_type, denotation))
            })
            .unwrap_or_else(|| T::value(value, scalar_type)),
        )
    }
}

#[cfg(test)]
mod lookup_tests {
    use super::{build_first_wins, build_last_wins, lookup};
    use semantic_vocabulary::ValueId;

    #[test]
    fn dense_one_based_lookup_and_large_first_last_wins_tables() {
        let mut raw = Vec::new();
        // 80 keys (>64) in reverse order with duplicate entries for even keys.
        for key in (1u64..=80).rev() {
            let id = ValueId::new(key).unwrap();
            raw.push((id, key * 10 + 1));
            if key % 2 == 0 {
                raw.push((id, key * 10 + 2));
            }
        }
        let first = build_first_wins(raw.clone());
        let last = build_last_wins(raw);
        assert_eq!(first.len(), 80);
        assert_eq!(last.len(), 80);
        for key in 1u64..=80 {
            let id = ValueId::new(key).unwrap();
            assert_eq!(lookup(&first, id), Some(&(key * 10 + 1)));
            let expected_last = if key % 2 == 0 {
                key * 10 + 2
            } else {
                key * 10 + 1
            };
            assert_eq!(lookup(&last, id), Some(&expected_last));
        }
        assert_eq!(lookup(&first, ValueId::new(81).unwrap()), None);

        // Sparse keys fall back to binary search cleanly.
        let sparse: Vec<_> = (1u64..=80)
            .map(|i| (ValueId::new(i * 5).unwrap(), i))
            .collect();
        assert_eq!(lookup(&sparse, ValueId::new(400).unwrap()), Some(&80));
        assert_eq!(lookup(&sparse, ValueId::new(399).unwrap()), None);
    }
}
