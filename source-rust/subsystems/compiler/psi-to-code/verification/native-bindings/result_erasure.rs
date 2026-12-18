// Verifies that an erased structural boundary result is justified by external
// completion or a proved-empty structural type domain.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{BoundaryMachineDeclaration, TerminalModule};
use terminal_semantics::inhabitation::{Inhabitation, Status, TerminalContracts};

pub(super) fn validate_erased_structural_result(
    boundary: &BoundaryMachineDeclaration,
    structural_type: StructuralTypeId,
    module: &TerminalModule,
) -> Result<(), String> {
    let erased_by_external = terminal_semantics::inhabitation::external_result_is_erased(
        boundary.completion,
        Some(structural_type),
        &module.types.structural_types,
    )?;
    if erased_by_external {
        return Ok(());
    }
    let contracts = TerminalContracts::new(&module.types.structural_types);
    let query = Inhabitation::prepare(&contracts)
        .map_err(|error| format!("native calling result domain is malformed: {error:?}"))?;
    if query.status(structural_type) != Status::ProvedEmpty {
        return Err("native calling result erased a type without external completion".into());
    }
    Ok(())
}
