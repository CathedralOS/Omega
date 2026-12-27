// Maps each SSA float `ValueId` in a machine to its exact `FloatMeaningSource` producer class (machine parameter, block parameter, call result, or operation result) for meaning projection and validation.

use semantic_vocabulary::{ScalarTerm, ScalarType, ValueId};
use terminal_psi::{
    DirectBlockFloatParameter, DirectCallFloatResult, DirectMachineFloatParameter,
    DirectOperationFloatResult, FloatMeaningSource, TerminalMachine,
};

pub struct Sources {
    values: Vec<(ValueId, FloatMeaningSource)>, // Strictly ascending by `ValueId` with no duplicates.
}

impl Sources {
    /// The checker supplies its validated machine reference. Runtime value
    /// membership and unique operation IDs are checked before Storage exists;
    /// declaration result placeholders are not executable scalar producers.
    pub fn for_machine(machine: &TerminalMachine) -> Result<Self, &'static str> {
        let owner = machine.id;
        let mut sources = Self { values: Vec::new() };
        for parameter in &machine.parameters {
            if let ScalarType::IeeeFloat(format) = parameter.scalar_type {
                sources.insert(
                    parameter.id,
                    FloatMeaningSource::DirectMachineParameter(DirectMachineFloatParameter {
                        owner,
                        parameter: parameter.id,
                        format,
                    }),
                );
            }
        }
        for block in &machine.blocks {
            // Some entry forms repeat the complete direct scalar header. They
            // describe machine inputs, not a second block-parameter producer.
            let entry_header =
                block.id == machine.entry && block.parameters.as_slice() == machine.parameters;
            if !entry_header {
                for parameter in &block.parameters {
                    if let ScalarType::IeeeFloat(format) = parameter.scalar_type {
                        sources.insert(
                            parameter.id,
                            FloatMeaningSource::DirectBlockParameter(DirectBlockFloatParameter {
                                owner,
                                block: block.id,
                                parameter: parameter.id,
                                format,
                            }),
                        );
                    }
                }
            }
            for operation in &block.operations {
                let Some(result) = operation.result.scalar_ref() else {
                    continue;
                };
                let ScalarType::IeeeFloat(format) = result.scalar_type else {
                    continue;
                };
                let semantic = crate::operation_semantic_row(&operation.kind)
                    .map_err(|_| "float meaning producer has no unique operation semantic row")?;
                let source =
                    if semantic.custody() == crate::OperationSemanticCustody::CallComposition {
                        FloatMeaningSource::DirectCallResult(DirectCallFloatResult {
                            owner,
                            producer: operation.id,
                            result: result.id,
                            format,
                        })
                    } else {
                        FloatMeaningSource::DirectOperationResult(DirectOperationFloatResult {
                            owner,
                            producer: operation.id,
                            result: result.id,
                            format,
                        })
                    };
                sources.insert(result.id, source);
            }
        }
        if sources.values.len() > 1 {
            // SSA producer IDs normally arrive strictly ascending; check sortedness
            // and uniqueness in one pass before falling back to sorting.
            if sources.values.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
                sources.values.sort_unstable_by_key(|(value, _)| *value);
                if sources.values.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                    return Err("float meaning source has more than one actual producer");
                }
            }
        }
        Ok(sources)
    }

    fn insert(&mut self, value: ValueId, source: FloatMeaningSource) {
        self.values.push((value, source));
    }

    fn lookup_value_source(
        &self,
        id: ValueId,
        format: semantic_vocabulary::IeeeFloatFormat,
    ) -> Result<&FloatMeaningSource, &'static str> {
        let position = self
            .find_value_position(id)
            .ok_or("float meaning projection has no actual scalar producer")?;
        let source = &self.values[position].1;
        if source.format() != format {
            return Err("float meaning projection changes its actual source format");
        }
        Ok(source)
    }

    fn find_value_position(&self, id: ValueId) -> Option<usize> {
        let first = self.values.first()?.0;
        if id <= first {
            return (id == first).then_some(0);
        }
        let last_index = self.values.len() - 1;
        let last = self.values[last_index].0;
        if id >= last {
            return (id == last).then_some(last_index);
        }
        if last_index <= 1 {
            return None;
        }
        // Probe direct 1-based and first-relative slots before falling back to binary search;
        // dense SSA value tables hit in O(1) without touching the rest of the slice.
        if let Some(slot) = id
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && self.values.get(slot).is_some_and(|(value, _)| *value == id)
        {
            return Some(slot);
        }
        if let Some(offset) = id
            .get()
            .checked_sub(first.get())
            .and_then(|slot| usize::try_from(slot).ok())
            && self
                .values
                .get(offset)
                .is_some_and(|(value, _)| *value == id)
        {
            return Some(offset);
        }
        self.values[1..last_index]
            .binary_search_by_key(&id, |(value, _)| *value)
            .ok()
            .map(|offset| 1 + offset)
    }

    pub fn source(&self, term: &ScalarTerm) -> Result<FloatMeaningSource, &'static str> {
        match term {
            ScalarTerm::IeeeFloatLiteral(semantic_vocabulary::IeeeFloatValue::Binary32(bits)) => {
                Ok(FloatMeaningSource::ExactBinary32Literal(*bits))
            }
            ScalarTerm::IeeeFloatLiteral(semantic_vocabulary::IeeeFloatValue::Binary64(bits)) => {
                Ok(FloatMeaningSource::ExactBinary64Literal(*bits))
            }
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::IeeeFloat(format),
            } => Ok(self.lookup_value_source(*id, *format)?.clone()),
            // Resolve Entry/Current through the existing consumer-owned storage
            // binding first. A bare path does not identify its captured value.
            ScalarTerm::IeeeFloatField { .. } => {
                Err("float meaning projection needs the exact captured storage observation")
            }
            _ => Err("float meaning projection has no IEEE scalar source"),
        }
    }

    pub fn validate_source(
        &self,
        term: &ScalarTerm,
        claimed: &FloatMeaningSource,
    ) -> Result<(), &'static str> {
        let matches = match term {
            ScalarTerm::IeeeFloatLiteral(semantic_vocabulary::IeeeFloatValue::Binary32(bits)) => {
                *claimed == FloatMeaningSource::ExactBinary32Literal(*bits)
            }
            ScalarTerm::IeeeFloatLiteral(semantic_vocabulary::IeeeFloatValue::Binary64(bits)) => {
                *claimed == FloatMeaningSource::ExactBinary64Literal(*bits)
            }
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::IeeeFloat(format),
            } => self.lookup_value_source(*id, *format)? == claimed,
            ScalarTerm::IeeeFloatField { .. } => {
                return Err(
                    "float meaning projection needs the exact captured storage observation",
                );
            }
            _ => return Err("float meaning projection has no IEEE scalar source"),
        };
        if !matches {
            return Err("float meaning source differs from its actual owner or producer class");
        }
        Ok(())
    }
}
