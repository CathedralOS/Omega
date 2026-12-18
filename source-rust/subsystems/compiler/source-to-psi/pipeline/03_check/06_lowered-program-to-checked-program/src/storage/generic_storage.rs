// Verifies that every `TypeParameter` structural type in an elaboration matches its declared source generic binder and carries no fabricated copy, cleanup, or domain permissions.

use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::StructuralTypeShape;

pub(crate) fn declared(elaboration: &crate::Elaboration) -> Checked<()> {
    let machine = MachineId::new(1).expect("one is nonzero");
    let fault = |detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            detail,
        )
    };
    let types = &elaboration.module.types.structural_types;
    if elaboration.generic_storage.is_empty() {
        let mut previous_id = None;
        for row in types {
            if previous_id.is_some_and(|previous| previous >= row.id) {
                return Err(fault(
                    "symbolic storage requires the ordered type declaration roster",
                ));
            }
            previous_id = Some(row.id);
            if matches!(row.shape, StructuralTypeShape::TypeParameter) {
                return Err(fault(
                    "symbolic storage has no complete source binder context",
                ));
            }
        }
        return Ok(());
    }
    if types.windows(2).any(|pair| pair[0].id >= pair[1].id) {
        return Err(fault(
            "symbolic storage requires the ordered type declaration roster",
        ));
    }
    let sorted_carriers = if elaboration
        .generic_storage
        .windows(2)
        .all(|pair| pair[0].storage < pair[1].storage)
    {
        None
    } else {
        let mut declared = elaboration
            .generic_storage
            .iter()
            .map(|source| source.storage)
            .collect::<Vec<_>>();
        declared.sort_unstable();
        if declared.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(fault("symbolic storage repeats a source binder carrier"));
        }
        Some(declared)
    };
    for source in &elaboration.generic_storage {
        if !source.parameter.is_valid()
            || elaboration.generic_binders.get(source.ordinal as usize) != Some(&source.parameter)
        {
            return Err(fault("symbolic storage changed its exact source binder"));
        }
        // Probe the dense 1-based slot first; fall back to binary search only if type IDs have gaps.
        let direct_slot = (source.storage.get() as usize).wrapping_sub(1);
        let row = types
            .get(direct_slot)
            .filter(|candidate| candidate.id == source.storage)
            .or_else(|| {
                types
                    .binary_search_by_key(&source.storage, |candidate| candidate.id)
                    .ok()
                    .and_then(|position| types.get(position))
            })
            .ok_or_else(|| fault("symbolic storage lost its declared carrier"))?;
        let identity = elaboration.module.identities.text(row.identity);
        let declaration = elaboration.module.identities.text(row.declaration_identity);
        if !matches!(row.shape, StructuralTypeShape::TypeParameter)
            || source.identity.is_empty()
            || identity != Some(source.identity.as_str())
            || declaration != identity
            || row.multiplicity != source.multiplicity
            || row.owns_linear_claim
            || row.no_code_affine_cleanup
            || row.descriptor_cleanup
            || row.nominal_cleanup.is_some()
            || row.quotient_carrier.is_some()
            || row.scalar_restriction.is_some()
            || !row.requires.is_empty()
        {
            return Err(fault(
                "symbolic storage changed its declared bound or unknown contents",
            ));
        }
    }
    let has_unbacked = types.iter().any(|row| {
        if !matches!(row.shape, StructuralTypeShape::TypeParameter) {
            return false;
        }
        if let Some(declared) = sorted_carriers.as_deref() {
            declared.binary_search(&row.id).is_err()
        } else {
            elaboration
                .generic_storage
                .binary_search_by_key(&row.id, |source| source.storage)
                .is_err()
        }
    });
    if has_unbacked {
        return Err(fault(
            "symbolic storage has no complete source binder context",
        ));
    }
    Ok(())
}
