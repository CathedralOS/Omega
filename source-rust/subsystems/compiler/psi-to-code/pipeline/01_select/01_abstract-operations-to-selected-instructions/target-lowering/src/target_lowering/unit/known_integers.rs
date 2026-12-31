// Track dominating integer definitions (`KnownUnitInteger`) and scalar homes inside unit-operation lowering without allowing duplicate value IDs.

use crate::target_lowering::LoweringError;
use semantic_vocabulary::{BlockId, IntegerType, IntegerValue, OperationId, ScalarType, ValueId};
use target_operations::{TargetUnitScalarArgumentSource, TargetUnitScalarHomeRequirement};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum KnownUnitInteger {
    Parameter {
        parameter_index: u32,
        scalar_type: IntegerType,
    },
    Immediate {
        defining_operation: OperationId,
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    Home(TargetUnitScalarHomeRequirement), // Invariant: `home.scalar_type` is always `ScalarType::Integer(_)`.
    BlockParameter {
        block: BlockId,
        value: ValueId,
        scalar_type: IntegerType,
    },
}

impl KnownUnitInteger {
    pub(crate) fn scalar_type(self) -> IntegerType {
        match self {
            Self::Parameter { scalar_type, .. } => scalar_type,
            Self::Immediate { scalar_type, .. } => scalar_type,
            Self::Home(home) => match home.scalar_type {
                ScalarType::Integer(integer) => integer,
                ScalarType::UnsizedBoolean
                | ScalarType::BooleanBits(_)
                | ScalarType::IeeeFloat(_)
                | ScalarType::Callable(_) => {
                    unreachable!("known Unit integer home retains an integer type")
                }
            },
            Self::BlockParameter { scalar_type, .. } => scalar_type,
        }
    }

    pub(crate) const fn into_target_source(
        self,
        source_value: ValueId,
    ) -> TargetUnitScalarArgumentSource {
        match self {
            Self::Parameter {
                parameter_index,
                scalar_type,
            } => TargetUnitScalarArgumentSource::Parameter {
                parameter_index,
                source_value,
                scalar_type: ScalarType::Integer(scalar_type),
            },
            Self::Immediate {
                defining_operation,
                scalar_type,
                value,
            } => TargetUnitScalarArgumentSource::IntegerImmediate {
                defining_operation,
                source_value,
                scalar_type,
                value,
            },
            Self::Home(home) => TargetUnitScalarArgumentSource::Home(home),
            Self::BlockParameter {
                block,
                value,
                scalar_type,
            } => TargetUnitScalarArgumentSource::BlockParameter(
                target_operations::TargetScalarBlockValue {
                    block,
                    value,
                    scalar_type: ScalarType::Integer(scalar_type),
                },
            ),
        }
    }
}

pub(crate) fn insert_known_unit_integer(
    values: &mut crate::target_lowering::dense_id_map::ScopedDenseIdMap<ValueId, KnownUnitInteger>,
    value: ValueId,
    known: KnownUnitInteger,
) -> Result<(), LoweringError> {
    if values.insert(value, known).is_some() {
        return Err(LoweringError::DuplicateValue(value));
    }
    Ok(())
}

pub(crate) fn insert_scalar_home(
    integers: &mut crate::target_lowering::dense_id_map::ScopedDenseIdMap<
        ValueId,
        KnownUnitInteger,
    >,
    scalar_homes: &mut crate::target_lowering::control_flow::ScalarHomes,
    home: TargetUnitScalarHomeRequirement,
) -> Result<(), LoweringError> {
    match home.scalar_type {
        ScalarType::Integer(_) => {
            insert_known_unit_integer(integers, home.source_value, KnownUnitInteger::Home(home))
        }
        ScalarType::Callable(_)
        | ScalarType::UnsizedBoolean
        | ScalarType::BooleanBits(_)
        | ScalarType::IeeeFloat(_) => {
            if scalar_homes.get(&home.source_value).is_some() {
                return Err(LoweringError::DuplicateValue(home.source_value));
            }
            scalar_homes.insert(home.source_value, home);
            Ok(())
        }
    }
}
