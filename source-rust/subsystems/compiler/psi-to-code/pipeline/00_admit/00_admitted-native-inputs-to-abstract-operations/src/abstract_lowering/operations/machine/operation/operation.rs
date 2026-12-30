// Mechanism:
// We lower one `terminal_psi::Operation` at a time and append the resulting
// `AbstractOperation` to the current block's operation list. This file is the
// `operation` module entry point: it re-exports the `scalars` and `storage`
// lowering helpers, provides `unsigned_scalar` for width-checked unsigned
// results, and dispatches every operation through `routing::lower` (which in
// turn delegates calls to `calls::lower`, system/write-only effects to
// `effects::lower`, and scalar/storage families to their respective submodules).

pub(super) use crate::abstract_lowering::operations::scalars::{
    arithmetic, boolean, ieee_float, integer_bitwise, integer_constants_and_relations,
    integer_conversion, scalar_applications, shifts, trapping_integer,
};
pub(super) use crate::abstract_lowering::operations::storage::{
    borrowed_windows, primitive_projection, primitive_storage, structural_establishment,
    structural_leaf_copy, structural_scalar_fields,
};
mod calls;
mod effects;
mod routing;

use crate::abstract_lowering::operations::ValueTypeTable;

use abstract_operations::AbstractOperation;
use terminal_psi::TerminalMachine;

use super::{LoweredAffineLocal, StructuralLiteral};
use crate::abstract_lowering::operations::LoweringError;
use crate::abstract_lowering::operations::structural_result;
use semantic_vocabulary::{IntegerSign, IntegerType, OperationId, ScalarType};

fn unsigned_scalar(
    operation: &terminal_psi::Operation,
    bits: u16,
    invalid: fn(OperationId) -> LoweringError,
) -> Result<terminal_psi::ValueDeclaration, LoweringError> {
    let result = operation.result.scalar().ok_or(invalid(operation.id))?;
    if result.scalar_type.as_integer() != IntegerType::new(IntegerSign::Unsigned, bits).ok() {
        return Err(invalid(operation.id));
    }
    Ok(result)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_operation(
    operation: &terminal_psi::Operation,
    block: &terminal_psi::Block,
    machine: &TerminalMachine,
    module: &terminal_psi::TerminalModule,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    atomics: &mut crate::abstract_lowering::operations::storage::atomic_events::PreparedEvents,
    scalar_applications: Option<&psi_scalar_applications::ScalarApplicationValues>,
    access_view_plans: &[terminal_psi::TerminalAccessViewPlan],
    value_types: &ValueTypeTable,
    byte_sequence_literals: &[StructuralLiteral<'_>],
    unit_affine_locals: &[StructuralLiteral<'_>],
    lowered_unit_affine_locals: &mut Vec<LoweredAffineLocal>,
    operations: &mut Vec<AbstractOperation>,
) -> Result<(), LoweringError> {
    let lowered = routing::lower(
        operation,
        block,
        machine,
        module,
        packages,
        type_index,
        structural_types,
        atomics,
        scalar_applications,
        access_view_plans,
        value_types,
        byte_sequence_literals,
        unit_affine_locals,
        lowered_unit_affine_locals,
    )?;
    operations.push(lowered);
    Ok(())
}
