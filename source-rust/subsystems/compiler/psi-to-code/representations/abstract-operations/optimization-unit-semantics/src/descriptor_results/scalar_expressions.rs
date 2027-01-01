// Reconstructs scalar expressions, constant literals, and native-address origins across a `PsiOptimizationFunction`.

use super::{O, kernel};
use optimization_unit::{OptimizationEdge, PsiOptimizationFunction};
use semantic_vocabulary::{BlockId, IntegerValue, ScalarTerm as T, ScalarType, ValueId};

mod case_conditions;
struct ScalarDefinition<'function> {
    operation: &'function O,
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
        && let Some(operation) = function
            .block(at.0)
            .and_then(|block| block.operations().get(previous as usize))
        && let O::EstablishReference {
            result,
            source,
            storage: None,
            ..
        } = operation
        && result.place == place
    {
        return StorageHome::FreshReference(source, (at.0, previous));
    }
    function
        .operations()
        .find_map(|operation| {
            if let O::EstablishPrimitiveLocal { result, .. }
            | O::EstablishStructuralLocal { result, .. }
            | O::EstablishZeroedStructural { result, .. }
            | O::EstablishRecord { result, .. }
            | O::EstablishCase { result, .. }
            | O::EstablishScalarArray { result, .. }
            | O::EstablishStructuralArray { result, .. }
            | O::CallStructural {
                result: abstract_operations::AbstractStructuralCallResult::Structural { result, .. },
                ..
            } = operation
                && result.place == place
            {
                Some(StorageHome::Local(result.structural_type))
            } else {
                None
            }
        })
        .unwrap_or(StorageHome::Other)
}

struct ScalarExpressionTables<'function> {
    formals: Vec<ValueId>, // Sorted function scalar parameter IDs.
    definitions: Vec<(ValueId, ScalarDefinition<'function>)>, // Sorted by `ValueId` (first-wins).
    booleans: Vec<(ValueId, bool)>, // Sorted by `ValueId` (first-wins).
    integers: Vec<(ValueId, (ScalarType, IntegerValue))>, // Sorted by `ValueId` (first-wins).
    owners: Vec<(ValueId, BlockId)>, // Maps each block parameter `ValueId` to its owning block (sorted, first-wins).
}

pub(crate) struct ScalarExpressions<'function> {
    function: &'function PsiOptimizationFunction,
    entry: BlockId,
    blocks: &'function [optimization_unit::OptimizationBlock], // Borrowed directly when strictly sorted by `BlockId`.
    blocks_strictly_sorted: bool,
    types: std::cell::OnceCell<Vec<(ValueId, ScalarType)>>, // Sorted by `ValueId` (last-wins on duplicate IDs).
    exprs: std::cell::OnceCell<ScalarExpressionTables<'function>>,
    constants: std::cell::OnceCell<std::cell::RefCell<terminal_semantics::ScalarConstants>>, // Allocated only when integer constants exist and `literal` is queried.
    incoming: std::cell::OnceCell<Vec<(BlockId, IncomingEdge<'function>)>>, // Sorted by target `BlockId`; built only if block-parameter tracing runs.
    fallback_blocks:
        std::cell::OnceCell<Vec<(BlockId, &'function optimization_unit::OptimizationBlock)>>, // Populated only when `blocks` is not strictly sorted.
}

impl<'function> ScalarExpressions<'function> {
    pub(crate) fn new(function: &'function PsiOptimizationFunction) -> Self {
        let blocks_strictly_sorted = function
            .blocks
            .windows(2)
            .all(|pair| pair[0].id < pair[1].id);
        Self {
            function,
            entry: function.entry,
            blocks: function.blocks.as_slice(),
            blocks_strictly_sorted,
            types: std::cell::OnceCell::new(),
            exprs: std::cell::OnceCell::new(),
            constants: std::cell::OnceCell::new(),
            incoming: std::cell::OnceCell::new(),
            fallback_blocks: std::cell::OnceCell::new(),
        }
    }

    fn types(&self) -> &[(ValueId, ScalarType)] {
        self.types
            .get_or_init(|| {
                let mut total_nodes = 0usize;
                let mut total_block_params = 0usize;
                for block in self.blocks {
                    total_nodes += block.operations().len();
                    total_block_params += block.parameters.len();
                }
                let mut types: Vec<(ValueId, ScalarType)> = Vec::with_capacity(
                    self.function.parameters.len() + total_block_params + total_nodes,
                );
                for parameter in &self.function.parameters {
                    types.push((parameter.value, parameter.scalar_type));
                }
                for block in self.blocks {
                    for parameter in &block.parameters {
                        types.push((parameter.value, parameter.scalar_type));
                    }
                    for node in &block.metadata {
                        for definition in &node.definitions {
                            types.push((definition.value, definition.scalar_type));
                        }
                    }
                }
                build_last_wins(types)
            })
            .as_slice()
    }

    fn exprs(&self) -> &ScalarExpressionTables<'function> {
        self.exprs.get_or_init(|| {
            let mut formals: Vec<_> = self
                .function
                .parameters
                .iter()
                .map(|formal| formal.value)
                .collect();
            if formals.len() > 1 && !formals.is_sorted() {
                formals.sort_unstable();
            }
            let mut total_nodes = 0usize;
            let mut total_block_params = 0usize;
            for block in self.blocks {
                total_nodes += block.operations().len();
                total_block_params += block.parameters.len();
            }
            let build_types = self.types.get().is_none();
            let mut types: Vec<(ValueId, ScalarType)> = if build_types {
                let mut rows = Vec::with_capacity(
                    self.function.parameters.len() + total_block_params + total_nodes,
                );
                for parameter in &self.function.parameters {
                    rows.push((parameter.value, parameter.scalar_type));
                }
                rows
            } else {
                Vec::new()
            };
            let mut owners = Vec::with_capacity(total_block_params);
            let mut definitions = Vec::with_capacity(total_nodes);
            let mut booleans = Vec::new();
            let mut integers = Vec::new();
            for block in self.blocks {
                for parameter in &block.parameters {
                    if build_types {
                        types.push((parameter.value, parameter.scalar_type));
                    }
                    owners.push((parameter.value, block.id));
                }
                for (index, node) in block.nodes().enumerate() {
                    for definition in &node.definitions {
                        if build_types {
                            types.push((definition.value, definition.scalar_type));
                        }
                        definitions.push((
                            definition.value,
                            ScalarDefinition {
                                operation: node.operation,
                                position: (block.id, index),
                            },
                        ));
                    }
                    if let O::BooleanConstant { result, value, .. } = *node.operation {
                        booleans.push((result, value));
                    } else if let O::IntegerConstant {
                        result,
                        scalar_type,
                        value,
                        ..
                    } = *node.operation
                    {
                        integers.push((result, (scalar_type, value)));
                    }
                }
            }
            if build_types {
                let _ = self.types.set(build_last_wins(types));
            }
            ScalarExpressionTables {
                formals,
                definitions: build_first_wins(definitions),
                booleans: build_first_wins(booleans),
                integers: build_first_wins(integers),
                owners: build_first_wins(owners),
            }
        })
    }

    pub(super) fn scalar_type(&self, value: ValueId) -> Option<ScalarType> {
        lookup(self.types(), value).copied()
    }

    fn definition(&self, value: ValueId) -> Option<&ScalarDefinition<'function>> {
        lookup(&self.exprs().definitions, value)
    }

    fn owner(&self, value: ValueId) -> Option<BlockId> {
        lookup(&self.exprs().owners, value).copied()
    }

    fn incoming_edges(&self, block: BlockId) -> &[(BlockId, IncomingEdge<'function>)] {
        let incoming = self.incoming.get_or_init(|| {
            let mut rows = Vec::with_capacity(self.blocks.len().saturating_mul(2));
            for block in self.blocks {
                for (index, node) in block.metadata.iter().enumerate() {
                    for edge in &node.successors {
                        rows.push((
                            edge.target,
                            IncomingEdge {
                                source: (block.id, index),
                                edge,
                            },
                        ));
                    }
                }
            }
            if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.0) {
                rows.sort_by_key(|row| row.0);
            }
            rows
        });
        let start = incoming.partition_point(|(candidate, _)| *candidate < block);
        let end = start + incoming[start..].partition_point(|(candidate, _)| *candidate <= block);
        &incoming[start..end]
    }

    fn block(&self, block: BlockId) -> Option<&'function optimization_unit::OptimizationBlock> {
        if self.blocks_strictly_sorted {
            if let Some(direct_index) = (block.get() as usize).checked_sub(1)
                && let Some(candidate) = self.blocks.get(direct_index)
                && candidate.id == block
            {
                return Some(candidate);
            }
            return self
                .blocks
                .binary_search_by_key(&block, |candidate| candidate.id)
                .ok()
                .map(|position| &self.blocks[position]);
        }
        let fallback = self.fallback_blocks.get_or_init(|| {
            build_last_wins(self.blocks.iter().map(|block| (block.id, block)).collect())
        });
        lookup(fallback, block).copied()
    }

    pub(super) fn is_formal(&self, value: ValueId) -> bool {
        let formals = &self.exprs().formals;
        let direct_hit = (value.get() as usize)
            .checked_sub(1)
            .is_some_and(|index| formals.get(index) == Some(&value));
        direct_hit || formals.binary_search(&value).is_ok()
    }

    pub(super) fn entry_selector(&self, value: ValueId) -> Option<T> {
        kernel::entry_selector(self.expression(value)?, |candidate| {
            self.is_formal(candidate)
        })
    }

    pub(super) fn native_address<'callee>(
        &self,
        find_function: impl Fn(
            semantic_vocabulary::MachineId,
        ) -> Option<&'callee PsiOptimizationFunction>,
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
            |candidate| self.address_definition(candidate),
            |id| {
                // Callers construct `find_function` over a deduplicated machine table,
                // turning every callee hop from O(total_functions) into an O(1) slot probe.
                let callee = find_function(id)?;
                let results = callee
                    .operations()
                    .filter_map(|operation| {
                        let O::Return { value, .. } = operation else {
                            return None;
                        };
                        Some(*value)
                    })
                    .collect();
                let expressions = ScalarExpressions::new(callee);
                Some(AddressReturnBody::new(
                    callee
                        .parameters
                        .iter()
                        .map(|parameter| parameter.value)
                        .collect(),
                    results,
                    |candidate| expressions.address_definition(candidate),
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
            if let Some(call) = definition.operation.module_invocation() {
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
            return match definition.operation {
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
                            path: path.clone().into(),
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
                | O::ScalarSelect { .. }
                | O::ScalarClassify { .. }
                | O::ScalarDeclassify { .. }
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
                | O::IntegerConstant { .. }
                | O::WideIntegerConstant { .. }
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
        let exprs = self.exprs();
        if !exprs.booleans.is_empty()
            && let Some(&literal) = lookup(&exprs.booleans, value)
        {
            return Some(T::Boolean(literal));
        }
        if exprs.integers.is_empty() {
            return None;
        }
        let constants = self.constants.get_or_init(|| {
            std::cell::RefCell::new(terminal_semantics::ScalarConstants::for_values(
                self.types().iter().map(|(value, _)| *value),
            ))
        });
        let (scalar_type, literal) = constants.borrow_mut().value(value, |value| {
            if let Some(&(scalar_type, literal)) = lookup(&exprs.integers, value) {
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
                    let operation = definition.operation;
                    Some(match operation {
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
                        | O::ScalarSelect { .. }
                        | O::ScalarClassify { .. }
                        | O::ScalarDeclassify { .. }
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
                        | O::IntegerConstant { .. }
                        | O::WideIntegerConstant { .. }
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
            .map(|value_index| (ValueId::new(value_index * 5).unwrap(), value_index))
            .collect();
        assert_eq!(lookup(&sparse, ValueId::new(400).unwrap()), Some(&80));
        assert_eq!(lookup(&sparse, ValueId::new(399).unwrap()), None);
    }
}
