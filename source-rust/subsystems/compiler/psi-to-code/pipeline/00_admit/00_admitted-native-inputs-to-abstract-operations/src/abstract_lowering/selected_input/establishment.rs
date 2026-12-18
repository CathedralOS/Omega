// Support module for `abstract_lowering::selected_input`: validates caller-supplied `TerminalAccessViewEstablishment` entries against the entry machine's declared access-view inputs and enforces exclusive-borrow non-aliasing.

pub use terminal_semantics::entry_values::TerminalAccessViewEstablishment;

use super::ArtifactLoweringError;
use terminal_psi::{StructuralAccess, TerminalModule};
use terminal_semantics::entry_values::TerminalStructuralValue;

const fn exclusive(access: StructuralAccess) -> bool {
    matches!(access, terminal_psi::exclusive_borrow_pair_pattern!())
}

// Two views alias if they share an opaque referent identity and either path is a prefix of the other (including identical paths).
fn referent_overlaps(left: &TerminalStructuralValue, right: &TerminalStructuralValue) -> bool {
    left.opaque_identity == right.opaque_identity
        && (left.path.starts_with(&right.path) || right.path.starts_with(&left.path))
}

pub(super) fn establish_native_access_view_inputs(
    module: &TerminalModule,
    entry: semantic_vocabulary::MachineId,
    establishments: &[TerminalAccessViewEstablishment],
) -> Result<Vec<TerminalAccessViewEstablishment>, ArtifactLoweringError> {
    if establishments.is_empty()
        && module
            .access
            .access_view_inputs
            .iter()
            .all(|row| row.machine != entry)
    {
        return Ok(Vec::new());
    }
    let entry_rows = module
        .access
        .access_view_inputs
        .iter()
        .filter(|row| row.machine == entry)
        .collect::<Vec<_>>();
    // Slot establishments into the entry machine's declared `access_view_inputs` order so every input is matched exactly once and downstream stages see a deterministic order.
    let mut matched: Vec<Option<&TerminalAccessViewEstablishment>> = vec![None; entry_rows.len()];
    for establishment in establishments {
        let Some(slot) = entry_rows
            .iter()
            .position(|row| **row == establishment.input)
        else {
            return Err(ArtifactLoweringError::AccessViewEstablishmentUnexpected {
                machine: establishment.input.machine,
                position: establishment.input.position,
            });
        };
        if matched[slot].replace(establishment).is_some() {
            return Err(ArtifactLoweringError::AccessViewEstablishmentDuplicate {
                machine: establishment.input.machine,
                position: establishment.input.position,
            });
        }
        let referent = &establishment.referent;
        terminal_semantics::validate_access_view_referent(
            module,
            referent.structural_type,
            &referent.path,
            &referent.qualifications,
        )
        .map_err(|error| match error {
            terminal_semantics::AccessViewReferentError::QualificationsNonCanonical => {
                ArtifactLoweringError::AccessViewEstablishmentQualificationsNonCanonical
            }
            terminal_semantics::AccessViewReferentError::BackingUndeclared(carrier) => {
                ArtifactLoweringError::AccessViewEstablishmentBackingUndeclared(carrier)
            }
            terminal_semantics::AccessViewReferentError::RangeUnresolved => {
                ArtifactLoweringError::AccessViewEstablishmentRangeUnresolved
            }
            terminal_semantics::AccessViewReferentError::QualificationUndeclared(domain) => {
                ArtifactLoweringError::AccessViewEstablishmentQualificationUndeclared(domain)
            }
            terminal_semantics::AccessViewReferentError::QualificationCarrier(domain) => {
                ArtifactLoweringError::AccessViewEstablishmentQualificationCarrier(domain)
            }
        })?;
    }
    let mut result: Vec<TerminalAccessViewEstablishment> = Vec::with_capacity(entry_rows.len());
    for (index, (row, establishment)) in entry_rows.iter().zip(matched).enumerate() {
        let Some(establishment) = establishment else {
            return Err(ArtifactLoweringError::AccessViewInputsRequireCustodyLowering);
        };
        for (previous_row, previous) in entry_rows[..index].iter().zip(&result) {
            if (exclusive(row.access) || exclusive(previous_row.access))
                && referent_overlaps(&establishment.referent, &previous.referent)
            {
                return Err(ArtifactLoweringError::AccessViewEstablishmentAliasing(
                    establishment.referent.opaque_identity,
                ));
            }
        }
        result.push(establishment.clone());
    }
    Ok(result)
}
