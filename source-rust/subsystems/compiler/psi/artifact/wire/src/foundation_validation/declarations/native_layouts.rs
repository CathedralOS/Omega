// Validates that the `native_layouts` catalog matches the module's ordered record inventory,
// field declarations, target-layout realizations, and private callback slot placements.

use crate::codec_error::CodecError;
use terminal_psi::{StructuralRecordStorage, StructuralTypeShape, TerminalModule};

// @Volatile: Slot identity formatting (`{declaration_identity}#{fingerprint:016x}`) must stay
// synchronized with the layout producer that constructs private callback demands.
fn slot_identity_matches(
    slot_identity: &str,
    declaration_identity: &str,
    fingerprint: u64,
) -> bool {
    // The wire spelling is the canonical encoding of both typed coordinates.
    slot_identity == format!("{declaration_identity}#{fingerprint:016x}")
}

pub(crate) fn validate(module: &TerminalModule) -> Result<(), CodecError> {
    let fail = |reason: &str| CodecError::NativeLayout(reason.into());
    let mut expected = module.types.structural_types.iter().filter_map(|row| {
        matches!(row.shape, StructuralTypeShape::Record { .. }).then_some(row.id)
    });
    let mut observed = module
        .layouts
        .native_layouts
        .records()
        .map(|row| row.record);
    let mut prev = None;
    loop {
        match (expected.next(), observed.next()) {
            (None, None) => break,
            (Some(exp), Some(obs))
                if exp == obs && !prev.is_some_and(|previous| previous >= obs) =>
            {
                prev = Some(obs);
            }
            _ => {
                return Err(fail(
                    "native layout catalog differs from the complete ordered record inventory",
                ));
            }
        }
    }
    for native in module.layouts.native_layouts.records() {
        let record = module
            .structural_type(native.record)
            .ok_or_else(|| fail("native layout has no semantic record"))?;
        let StructuralTypeShape::Record { fields, storage } = &record.shape else {
            return Err(fail("native layout names a non-record"));
        };
        for identity in [
            native.data_identity,
            native.policy_identity,
            native.semantic_identity,
        ] {
            if module.identities.text(identity).is_none() {
                return Err(fail("native layout has an out-of-range nominal identity"));
            }
        }
        let nominal_fields = module
            .layouts
            .native_layouts
            .fields(native)
            .map_err(|error| CodecError::NativeLayout(error.into()))?;
        if nominal_fields.len() != fields.len()
            || nominal_fields.iter().zip(fields).any(|(nominal, field)| {
                nominal.field != field.id
                    || module
                        .identities
                        .text(nominal.declaration_identity)
                        .is_none()
            })
        {
            return Err(fail(
                "native layout nominal field inventory differs from its record",
            ));
        }
        let realizations = module
            .layouts
            .native_layouts
            .realizations(native)
            .map_err(|error| CodecError::NativeLayout(error.into()))?;
        if native.policy_identity.is_absent() {
            if !realizations.is_empty()
                || matches!(storage, StructuralRecordStorage::TargetLayout(_))
            {
                return Err(fail(
                    "natural native layout carries authored policy storage",
                ));
            }
            continue;
        }
        let semantic = match storage {
            StructuralRecordStorage::TargetLayout(id) => Some(
                module
                    .layouts
                    .target_layout_applications
                    .iter()
                    .find(|application| {
                        application.id == *id && application.record == native.record
                    })
                    .ok_or_else(|| fail("native layout lost its exact semantic application"))?,
            ),
            StructuralRecordStorage::Authored(_) => None,
            StructuralRecordStorage::Packed
            | StructuralRecordStorage::FiniteFamily
            | StructuralRecordStorage::AccessView(_)
            | StructuralRecordStorage::Accessor(_) => {
                return Err(fail(
                    "planned native layout has no authored semantic storage",
                ));
            }
        };
        if semantic.is_some_and(|application| application.policy_identity != native.policy_identity)
        {
            return Err(fail("native layout changed its selected semantic policy"));
        }
        let roster_matches = match semantic {
            Some(application) => {
                application.realizations.len() == realizations.len()
                    && application
                        .realizations
                        .iter()
                        .zip(realizations)
                        .all(|(exp, act)| {
                            act.target
                                .as_ref()
                                .is_some_and(|target| target.target == exp.target)
                        })
            }
            None => realizations.len() == 1 && realizations[0].target.is_none(),
        };
        if !roster_matches {
            return Err(fail(
                "native layout alternatives differ from their complete semantic roster",
            ));
        }
        let policy = module
            .identities
            .text(native.policy_identity)
            .ok_or_else(|| fail("native layout lost its policy identity"))?;
        let semantic_identity = module
            .identities
            .text(native.semantic_identity)
            .ok_or_else(|| fail("native layout lost its semantic argument identity"))?;
        for (realization_index, realization) in realizations.iter().enumerate() {
            let report = &realization.report;
            let physical = match &realization.target {
                Some(target) => {
                    let selected = semantic
                        .and_then(|application| {
                            application
                                .realizations
                                .get(realization_index)
                                .filter(|row| row.target == target.target)
                                .or_else(|| {
                                    application
                                        .realizations
                                        .iter()
                                        .find(|row| row.target == target.target)
                                })
                        })
                        .ok_or_else(|| fail("native target member lost its semantic storage"))?;
                    if selected.pointer_size != target.pointer_size
                        || selected.pointer_alignment != target.pointer_alignment
                        || selected.case_tag_size != target.case_tag_size
                        || selected.case_tag_alignment != target.case_tag_alignment
                        || selected.little_endian != target.little_endian
                    {
                        return Err(fail("native layout changed its exact target facts"));
                    }
                    selected.storage
                }
                None => {
                    let StructuralRecordStorage::Authored(storage) = storage else {
                        return Err(fail("invariant native layout has pending semantic storage"));
                    };
                    *storage
                }
            };
            if report.layout.size != Some(physical.byte_size)
                || report.layout.align != physical.byte_alignment
            {
                return Err(fail(
                    "native layout report differs from semantic extent or alignment",
                ));
            }
            let slots = &report.private_callback_demands;
            if slots
                .windows(2)
                .any(|pair| pair[0].slot_identity >= pair[1].slot_identity)
            {
                return Err(fail("native layout slots are not uniquely ordered"));
            }
            for slot in slots {
                slot.slot_application
                    .validate_identity_encoding()
                    .map_err(|error| CodecError::NativeLayout(error.into()))?;
                if semantic_identity.is_empty()
                    || !slot_identity_matches(
                        &slot.slot_identity,
                        &slot.slot_application.declaration_identity,
                        slot.slot_application.application_report_fingerprint,
                    )
                    || slot.layout_subject_identity.as_ref() != policy
                    || slot.slot_application.layout_identity.as_ref() != policy
                    || slot.slot_application.semantic_identity.as_ref() != semantic_identity
                    || slot.callback_requirement_identity
                        != slot.slot_application.requirement_identity
                {
                    return Err(fail(
                        "native layout slot changed its selected nominal application or roles",
                    ));
                }
                if slot.placements.is_empty()
                    || slot.placements.windows(2).any(|pair| {
                        layout_plans::layout_placement_sort_key(&pair[0])
                            >= layout_plans::layout_placement_sort_key(&pair[1])
                    })
                {
                    return Err(fail(
                        "native layout slot placements are empty, duplicated or unordered",
                    ));
                }
                for placement in &slot.placements {
                    match *placement {
                        layout_plans::LayoutPlacementReport::At { offset } => {
                            if slot.placements.len() != 1 || offset > physical.byte_size {
                                return Err(fail(
                                    "native layout whole-slot placement is repeated or outside storage",
                                ));
                            }
                        }
                        layout_plans::LayoutPlacementReport::Bits {
                            container,
                            container_width,
                            destination_lsb,
                            source_lsb,
                            width,
                        } => {
                            let narrow = |value| {
                                u16::try_from(value).map_err(|_| fail("private callback fragment width exceeds its representation"))
                            };
                            layout_plans::validate_fragment(
                                usize::try_from(physical.byte_size).map_err(|_| {
                                    fail("private callback storage exceeds host range")
                                })?,
                                "private callback",
                                container,
                                narrow(container_width)?,
                                narrow(destination_lsb)?,
                                narrow(source_lsb)?,
                                narrow(width)?,
                            )
                            .map_err(|error| fail(&error.to_string()))?;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}
