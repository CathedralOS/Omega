// Per-function flat lookup tables replacing repeated O(N) scans during call
// ABI validation (`scalar_value_type`, `input_site::use_cut`, and
// `input_site::producer_before_cut`). Built once per function with exact
// first-match priority for scalar types and fail-closed `Ambiguous` markers
// for duplicate `OperationId` rows.

use crate::instruction_selection::native_geometry::NativeFunction;
use semantic_vocabulary::{BlockId, ClosedScalarType, InvocationSite, OperationId, ValueId};

const DENSE_RANGE_LIMIT: u64 = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OperationCut {
    Missing,
    Unique {
        block_index: u32,
        instruction_index: u32,
    },
    Ambiguous,
}

#[derive(Debug)]
enum ScalarTypeMap {
    Dense {
        base: u64,
        slots: Vec<Option<ClosedScalarType>>,
    },
    Sorted(Box<[(ValueId, ClosedScalarType)]>),
}

#[derive(Debug)]
enum OperationCutMap {
    Dense { base: u64, slots: Vec<OperationCut> },
    Sorted(Box<[(OperationId, OperationCut)]>),
}

#[derive(Debug)]
pub(crate) struct FunctionCallTables {
    scalar_types: ScalarTypeMap,
    operation_cuts: OperationCutMap,
}

impl FunctionCallTables {
    pub(crate) fn empty() -> Self {
        Self {
            scalar_types: ScalarTypeMap::Sorted(Box::new([])),
            operation_cuts: OperationCutMap::Sorted(Box::new([])),
        }
    }

    #[cfg(test)]
    pub(crate) fn new(source: &NativeFunction<'_>) -> Self {
        Self::build(source, &mut Vec::new(), &mut Vec::new())
    }

    pub(crate) fn recycle(
        self,
        types: &mut Vec<Option<ClosedScalarType>>,
        cuts: &mut Vec<OperationCut>,
    ) {
        if let ScalarTypeMap::Dense { slots, .. } = self.scalar_types {
            *types = slots;
        }
        if let OperationCutMap::Dense { slots, .. } = self.operation_cuts {
            *cuts = slots;
        }
    }

    pub(crate) fn build(
        source: &NativeFunction<'_>,
        types: &mut Vec<Option<ClosedScalarType>>,
        cuts: &mut Vec<OperationCut>,
    ) -> Self {
        let mut min_value = u64::MAX;
        let mut max_value = 0u64;
        let mut value_count = 0usize;

        for parameter in &source.parameters {
            let raw = parameter.value.get();
            min_value = min_value.min(raw);
            max_value = max_value.max(raw);
            value_count += 1;
        }
        for block in &source.blocks {
            for parameter in &block.parameters {
                let raw = parameter.value.get();
                min_value = min_value.min(raw);
                max_value = max_value.max(raw);
                value_count += 1;
            }
        }

        let mut min_op = u64::MAX;
        let mut max_op = 0u64;
        let mut op_count = 0usize;
        for block in &source.blocks {
            for instruction in block.instructions.iter() {
                let op_raw = instruction.operation.get();
                min_op = min_op.min(op_raw);
                max_op = max_op.max(op_raw);
                op_count += 1;
                if let Some(result) = instruction.result {
                    let raw = result.value.get();
                    min_value = min_value.min(raw);
                    max_value = max_value.max(raw);
                    value_count += 1;
                }
            }
        }

        // Preserve exact first-match priority: parameters, block_parameters, instructions.
        let scalar_types = if value_count == 0 {
            ScalarTypeMap::Sorted(Box::new([]))
        } else if max_value - min_value < DENSE_RANGE_LIMIT {
            let span = (max_value - min_value + 1) as usize;
            let mut slots = std::mem::take(types);
            slots.resize(span, None);
            for parameter in &source.parameters {
                let slot = &mut slots[(parameter.value.get() - min_value) as usize];
                if slot.is_none() {
                    *slot = Some(parameter.scalar_type);
                }
            }
            for block in &source.blocks {
                for parameter in &block.parameters {
                    let slot = &mut slots[(parameter.value.get() - min_value) as usize];
                    if slot.is_none() {
                        *slot = Some(parameter.scalar_type);
                    }
                }
            }
            for block in &source.blocks {
                for instruction in block.instructions.iter() {
                    if let Some(result) = instruction.result {
                        let slot = &mut slots[(result.value.get() - min_value) as usize];
                        if slot.is_none() {
                            *slot = Some(result.scalar_type);
                        }
                    }
                }
            }
            ScalarTypeMap::Dense {
                base: min_value,
                slots,
            }
        } else {
            let mut rows = Vec::with_capacity(value_count);
            let mut priority = 0usize;
            for parameter in &source.parameters {
                rows.push((parameter.value, priority, parameter.scalar_type));
                priority += 1;
            }
            for block in &source.blocks {
                for parameter in &block.parameters {
                    rows.push((parameter.value, priority, parameter.scalar_type));
                    priority += 1;
                }
            }
            for block in &source.blocks {
                for instruction in block.instructions.iter() {
                    if let Some(result) = instruction.result {
                        rows.push((result.value, priority, result.scalar_type));
                        priority += 1;
                    }
                }
            }
            rows.sort_unstable_by_key(|&(value, order, _)| (value, order));
            rows.dedup_by_key(|(value, _, _)| *value);
            let compacted = rows
                .into_iter()
                .map(|(value, _, scalar_type)| (value, scalar_type))
                .collect::<Vec<_>>()
                .into_boxed_slice();
            ScalarTypeMap::Sorted(compacted)
        };

        let operation_cuts = if op_count == 0 {
            OperationCutMap::Sorted(Box::new([]))
        } else if max_op - min_op < DENSE_RANGE_LIMIT {
            let span = (max_op - min_op + 1) as usize;
            let mut slots = std::mem::take(cuts);
            slots.resize(span, OperationCut::Missing);
            for (block_index, block) in source.blocks.iter().enumerate() {
                for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                    let slot = &mut slots[(instruction.operation.get() - min_op) as usize];
                    *slot = match *slot {
                        OperationCut::Missing => OperationCut::Unique {
                            block_index: block_index as u32,
                            instruction_index: instruction_index as u32,
                        },
                        OperationCut::Unique { .. } | OperationCut::Ambiguous => {
                            OperationCut::Ambiguous
                        }
                    };
                }
            }
            OperationCutMap::Dense {
                base: min_op,
                slots,
            }
        } else {
            let mut rows = Vec::with_capacity(op_count);
            for (block_index, block) in source.blocks.iter().enumerate() {
                for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                    rows.push((
                        instruction.operation,
                        OperationCut::Unique {
                            block_index: block_index as u32,
                            instruction_index: instruction_index as u32,
                        },
                    ));
                }
            }
            rows.sort_unstable_by_key(|&(operation, _)| operation);
            let mut compacted: Vec<(OperationId, OperationCut)> = Vec::with_capacity(rows.len());
            for (operation, cut) in rows {
                if let Some((previous_op, previous_cut)) = compacted.last_mut()
                    && *previous_op == operation
                {
                    *previous_cut = OperationCut::Ambiguous;
                    continue;
                }
                compacted.push((operation, cut));
            }
            OperationCutMap::Sorted(compacted.into_boxed_slice())
        };

        Self {
            scalar_types,
            operation_cuts,
        }
    }

    #[inline]
    pub(crate) fn scalar_type(&self, value: ValueId) -> Option<ClosedScalarType> {
        match &self.scalar_types {
            ScalarTypeMap::Dense { base, slots } => {
                let raw = value.get();
                if raw < *base {
                    return None;
                }
                slots.get((raw - *base) as usize).copied().flatten()
            }
            ScalarTypeMap::Sorted(rows) => rows
                .binary_search_by_key(&value, |&(entry_value, _)| entry_value)
                .ok()
                .map(|index| rows[index].1),
        }
    }

    #[inline]
    fn operation_cut(&self, operation: OperationId) -> OperationCut {
        match &self.operation_cuts {
            OperationCutMap::Dense { base, slots } => {
                let raw = operation.get();
                if raw < *base {
                    return OperationCut::Missing;
                }
                slots
                    .get((raw - *base) as usize)
                    .copied()
                    .unwrap_or(OperationCut::Missing)
            }
            OperationCutMap::Sorted(rows) => rows
                .binary_search_by_key(&operation, |&(entry_op, _)| entry_op)
                .ok()
                .map_or(OperationCut::Missing, |index| rows[index].1),
        }
    }

    #[inline]
    pub(crate) fn use_cut(
        &self,
        source: &NativeFunction<'_>,
        site: InvocationSite,
    ) -> Option<(BlockId, usize)> {
        match site {
            InvocationSite::Operation(operation) => match self.operation_cut(operation) {
                OperationCut::Unique {
                    block_index,
                    instruction_index,
                } => Some((
                    source.blocks[block_index as usize].id,
                    instruction_index as usize,
                )),
                OperationCut::Missing | OperationCut::Ambiguous => None,
            },
            InvocationSite::InvokeNoNormal(_)
            | InvocationSite::Cleanup { .. }
            | InvocationSite::ExternalCompletion(_) => super::input_site::use_cut(source, site),
        }
    }

    #[inline]
    pub(crate) fn producer_before_cut<'input>(
        &self,
        source: &'input NativeFunction<'input>,
        producer: OperationId,
        used: (BlockId, usize),
    ) -> Option<(
        BlockId,
        usize,
        legalized_operations::native_geometry::NativeRow<'input>,
    )> {
        let OperationCut::Unique {
            block_index,
            instruction_index,
        } = self.operation_cut(producer)
        else {
            return None;
        };
        let block = &source.blocks[block_index as usize];
        let position = instruction_index as usize;
        if block.id == used.0 && position >= used.1 {
            return None;
        }
        Some((block.id, position, block.instructions.at(position)))
    }
}
