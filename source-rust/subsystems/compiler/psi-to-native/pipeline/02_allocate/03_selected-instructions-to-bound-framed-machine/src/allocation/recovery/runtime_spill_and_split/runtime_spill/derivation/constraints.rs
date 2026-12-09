//! Target spill-instruction constraint verification and clobber/cost derivation.

use super::super::{BitsConversion, RuntimeSpillError, SpillWidth, slot};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterInstructionConstraint, RegisterOperandAccess, RegisterUnitId,
};
use selected_instructions::VirtualRegister;

pub(super) struct SpillAccessConstraints<'source> {
    pub address: &'source RegisterInstructionConstraint,
    pub load: &'source RegisterInstructionConstraint,
    pub store: &'source RegisterInstructionConstraint,
    pub direct_frame_load: bool,
    pub direct_frame_store: bool,
    pub direct_float_frame: bool,
    pub carrier_class: RegisterClassId,
    pub bits_conversion: Option<BitsConversion<'source>>,
    pub reload_clobbers: Vec<RegisterUnitId>,
    pub store_clobbers: Vec<RegisterUnitId>,
    pub store_cost: usize,
    pub has_access_clobbers: bool,
}

pub(super) fn verify_spill_constraints<'source>(
    environment: &'source ValidatedTargetRegisterEnvironment,
    victim: &VirtualRegister,
    width: SpillWidth,
    scalar_float_scratch_def: bool,
) -> Result<SpillAccessConstraints<'source>, RuntimeSpillError> {
    use slot::bits_transport;
    let packed = width.is_packed();
    let keys = environment.selected_keys();
    let address = environment
        .constraint(
            keys.frame_address
                .ok_or(RuntimeSpillError::ConstraintMismatch)?,
        )
        .ok_or(RuntimeSpillError::ConstraintMismatch)?;
    let carrier_class = address
        .operands
        .first()
        .map_or(Err(RuntimeSpillError::ConstraintMismatch), |operand| {
            Ok(operand.class)
        })?;
    let direct_float_keys = if width == SpillWidth::Word
        && victim.class != carrier_class
        && matches!(
            victim.scalar_type,
            semantic_vocabulary::ScalarType::IeeeFloat(_)
        ) {
        match (keys.load_float64_frame, keys.store_float64_frame) {
            (Some(load_key), Some(store_key))
                if environment.constraint(load_key).is_some_and(|row| {
                    row.operands
                        .first()
                        .is_some_and(|operand| operand.class == victim.class)
                }) && environment.constraint(store_key).is_some_and(|row| {
                    row.operands
                        .first()
                        .is_some_and(|operand| operand.class == victim.class)
                }) =>
            {
                Some((load_key, store_key))
            }
            _ => None,
        }
    } else {
        None
    };
    let (load_key, store_key, direct_packed_load, direct_packed_store, direct_float_frame) =
        match width {
            SpillWidth::Word => {
                if let Some((load, store)) = direct_float_keys {
                    (load, store, false, false, true)
                } else {
                    (
                        keys.load64_frame
                            .or(keys.load64)
                            .ok_or(RuntimeSpillError::ConstraintMismatch)?,
                        keys.store64.ok_or(RuntimeSpillError::ConstraintMismatch)?,
                        false,
                        false,
                        false,
                    )
                }
            }
            // Prefer direct stack-relative 128-bit frame loads/stores when the target
            // exposes them, avoiding an extra `FrameAddress` instruction per spill/reload.
            SpillWidth::Packed128 => match (
                keys.packed_load_128_frame.or(keys.packed_load_128),
                keys.packed_store_128_frame.or(keys.packed_store_128),
            ) {
                (Some(load), Some(store)) => (
                    load,
                    store,
                    keys.packed_load_128_frame.is_some(),
                    keys.packed_store_128_frame.is_some(),
                    false,
                ),
                _ => return Err(RuntimeSpillError::UnsupportedValue),
            },
            // A target without 256-bit packed moves cannot spill a 256-bit packed vector.
            SpillWidth::Packed256 => match (keys.packed_load_256, keys.packed_store_256) {
                (Some(load), Some(store)) => (load, store, false, false, false),
                _ => return Err(RuntimeSpillError::UnsupportedValue),
            },
        };
    let load = environment
        .constraint(load_key)
        .ok_or(RuntimeSpillError::ConstraintMismatch)?;
    let store = environment
        .constraint(store_key)
        .ok_or(RuntimeSpillError::ConstraintMismatch)?;
    let direct_frame_load = (!packed && !direct_float_frame && load.operands.len() == 1)
        || direct_packed_load
        || direct_float_frame;
    let direct_frame_store = !packed || direct_packed_store || direct_float_frame;
    if direct_frame_load {
        if load.implicit_uses != address.implicit_uses {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
    } else if !load.implicit_uses.is_empty() {
        return Err(RuntimeSpillError::ConstraintMismatch);
    }
    if packed || direct_float_frame {
        if direct_frame_store {
            if store.implicit_uses != address.implicit_uses {
                return Err(RuntimeSpillError::ConstraintMismatch);
            }
        } else if !store.implicit_uses.is_empty() {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
    }
    if packed {
        let expected_bits = match width {
            SpillWidth::Packed128 => 128,
            SpillWidth::Packed256 => 256,
            SpillWidth::Word => unreachable!(),
        };
        packed_rows_fit(
            environment,
            victim,
            address,
            load,
            store,
            carrier_class,
            expected_bits,
            direct_frame_load,
            direct_frame_store,
        )?;
    } else {
        if matches!(
            victim.origin,
            selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. }
        ) && victim.class != carrier_class
        {
            let allowed_scalar_float_scratch =
                matches!(
                    victim.scalar_type,
                    semantic_vocabulary::ScalarType::IeeeFloat(_)
                ) && (super::super::class_fits_word(environment, victim.class)
                    || scalar_float_scratch_def);
            if !allowed_scalar_float_scratch {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
        }
        if direct_float_frame {
            direct_float_frame_rows_fit(victim, address, load, store, carrier_class)?;
        }
    }
    for (row, accesses) in [
        (address, &[RegisterOperandAccess::Def][..]),
        (
            load,
            if direct_frame_load {
                &[RegisterOperandAccess::Def][..]
            } else {
                &[RegisterOperandAccess::Use, RegisterOperandAccess::Def][..]
            },
        ),
        (
            store,
            if store.operands.len() == 2 {
                &[RegisterOperandAccess::Use, RegisterOperandAccess::Def][..]
            } else {
                &[RegisterOperandAccess::Use][..]
            },
        ),
    ] {
        if packed || direct_float_frame {
            break;
        }
        if row.operands.len() != accesses.len() || !row.implicit_defs.is_empty() {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
        for (ordinal, (operand, access)) in row.operands.iter().zip(accesses).enumerate() {
            if usize::from(operand.operand) != ordinal
                || operand.access != *access
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber != (row.key == store.key && ordinal == 1)
            {
                return Err(RuntimeSpillError::ConstraintMismatch);
            }
        }
    }
    if !packed
        && !direct_float_frame
        && [address, load, store]
            .iter()
            .flat_map(|row| row.operands.iter())
            .any(|operand| operand.class != carrier_class)
    {
        return Err(RuntimeSpillError::ConstraintMismatch);
    }
    let access_rows = [address, load, store];
    if access_rows.iter().any(|writer| {
        writer.clobbers.iter().any(|unit| {
            access_rows
                .iter()
                .any(|reader| reader.implicit_uses.contains(unit))
        })
    }) {
        return Err(RuntimeSpillError::ConstraintMismatch);
    }
    let bits_conversion = if packed || direct_float_frame || victim.class == carrier_class {
        None
    } else {
        Some(bits_transport(environment, victim, carrier_class)?)
    };
    // On x86-64, frame-relative memory and address instructions (`FrameAddress`,
    // `Load64Frame`, `Store64`, `PackedLoad128Frame`, `PackedStore128Frame`)
    // encode with `alignment_bytes == 1` (`lea` / `mov [rsp+disp]` / `movdqu [rsp+disp]`)
    // whenever `slot.alignment <= 16` (all `Word` and `Packed128` spill slots,
    // including reused 8-byte spill slots), and never modify `RFLAGS`. Only
    // overaligned slots (`Packed256`, alignment 32) emit alignment arithmetic
    // that clobbers `condition_flags`.
    let abi_stack_alignment_bytes = 16u16;
    let x86_alignment_is_one = environment.target().architecture == target::Architecture::X86_64
        && width.slot_shape().1 <= abi_stack_alignment_bytes;
    let condition_flags_units: &[RegisterUnitId] = if x86_alignment_is_one {
        environment
            .physical()
            .model()
            .view_named("condition_flags")
            .map_or(&[], |view| view.units.as_slice())
    } else {
        &[]
    };
    let effective_clobbers =
        |row: &'source RegisterInstructionConstraint| -> &'source [RegisterUnitId] {
            let flags_only = !condition_flags_units.is_empty()
                && !row.clobbers.is_empty()
                && row
                    .clobbers
                    .iter()
                    .all(|unit| condition_flags_units.contains(unit));
            if flags_only {
                &[]
            } else {
                row.clobbers.as_slice()
            }
        };
    // An indirect spill load or store takes the slot address first, so it writes
    // what `FrameAddress` writes too.
    let address_clobbers = effective_clobbers(address);
    let load_clobbers = effective_clobbers(load);
    let store_row_clobbers = effective_clobbers(store);
    let reload_clobbers: Vec<RegisterUnitId> = if direct_frame_load {
        load_clobbers.to_vec()
    } else {
        address_clobbers
            .iter()
            .chain(load_clobbers)
            .copied()
            .collect()
    };
    let store_clobbers: Vec<RegisterUnitId> = if direct_frame_store {
        store_row_clobbers.to_vec()
    } else {
        address_clobbers
            .iter()
            .chain(store_row_clobbers)
            .copied()
            .collect()
    };
    let store_cost = if packed {
        if direct_frame_store {
            store.operands.len()
        } else {
            3
        }
    } else if direct_float_frame {
        store.operands.len()
    } else {
        (if bits_conversion.is_some() { 3 } else { 1 }) + store.operands.len() - 1
    };
    let has_access_clobbers = !reload_clobbers.is_empty() || !store_clobbers.is_empty();
    Ok(SpillAccessConstraints {
        address,
        load,
        store,
        direct_frame_load,
        direct_frame_store,
        direct_float_frame,
        carrier_class,
        bits_conversion,
        reload_clobbers,
        store_clobbers,
        store_cost,
        has_access_clobbers,
    })
}

/// Check the rows a direct 64-bit float spill uses (`LoadFloat64Frame` /
/// `StoreFloat64Frame` with an optional pointer-class scratch operand).
fn direct_float_frame_rows_fit(
    victim: &VirtualRegister,
    address: &RegisterInstructionConstraint,
    load: &RegisterInstructionConstraint,
    store: &RegisterInstructionConstraint,
    pointer_class: RegisterClassId,
) -> Result<(), RuntimeSpillError> {
    use register_model::RegisterOperandAccess::{Def, Use};
    let load_shape: &[(register_model::RegisterOperandAccess, RegisterClassId)] =
        if load.operands.len() == 2 {
            &[(Def, victim.class), (Def, pointer_class)]
        } else {
            &[(Def, victim.class)]
        };
    let store_shape: &[(register_model::RegisterOperandAccess, RegisterClassId)] =
        if store.operands.len() == 2 {
            &[(Use, victim.class), (Def, pointer_class)]
        } else {
            &[(Use, victim.class)]
        };
    for (row, shape) in [
        (address, &[(Def, pointer_class)][..]),
        (load, load_shape),
        (store, store_shape),
    ] {
        if row.operands.len() != shape.len() || !row.implicit_defs.is_empty() {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
        for (ordinal, (operand, (access, class))) in row.operands.iter().zip(shape).enumerate() {
            if usize::from(operand.operand) != ordinal
                || operand.access != *access
                || operand.class != *class
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber
            {
                return Err(RuntimeSpillError::ConstraintMismatch);
            }
        }
    }
    Ok(())
}

/// Check the rows a packed spill uses: either direct stack-relative
/// `PackedLoad128Frame`/`PackedStore128Frame` (with optional pointer-class scratch
/// operand) or indirect `FrameAddress` + `PackedLoad*`/`PackedStore*`. Every
/// allocatable view of the victim's class must be exactly `expected_bits` wide,
/// so the spill covers the whole register without truncation.
#[allow(clippy::too_many_arguments)]
fn packed_rows_fit(
    environment: &ValidatedTargetRegisterEnvironment,
    victim: &VirtualRegister,
    address: &RegisterInstructionConstraint,
    load: &RegisterInstructionConstraint,
    store: &RegisterInstructionConstraint,
    pointer_class: RegisterClassId,
    expected_bits: u16,
    direct_frame_load: bool,
    direct_frame_store: bool,
) -> Result<(), RuntimeSpillError> {
    use register_model::RegisterOperandAccess::{Def, Use};
    let physical = environment.physical().model();
    let class_views = physical
        .classes
        .iter()
        .find(|row| row.id == victim.class)
        .map(|row| row.views.as_slice())
        .unwrap_or_default();
    let whole_register = !class_views.is_empty()
        && class_views.iter().all(|view_id| {
            physical
                .views
                .get(usize::from(view_id.0))
                .is_some_and(|view| view.id == *view_id && view.bits == expected_bits)
        });
    if !whole_register {
        return Err(RuntimeSpillError::UnsupportedValue);
    }
    let load_shape: &[(register_model::RegisterOperandAccess, RegisterClassId)] =
        if direct_frame_load {
            if load.operands.len() == 2 {
                &[(Def, victim.class), (Def, pointer_class)]
            } else {
                &[(Def, victim.class)]
            }
        } else {
            &[(Use, pointer_class), (Def, victim.class)]
        };
    let store_shape: &[(register_model::RegisterOperandAccess, RegisterClassId)] =
        if direct_frame_store {
            if store.operands.len() == 2 {
                &[(Use, victim.class), (Def, pointer_class)]
            } else {
                &[(Use, victim.class)]
            }
        } else {
            &[(Use, pointer_class), (Use, victim.class)]
        };
    for (row, shape) in [
        (address, &[(Def, pointer_class)][..]),
        (load, load_shape),
        (store, store_shape),
    ] {
        if row.operands.len() != shape.len() || !row.implicit_defs.is_empty() {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
        for (ordinal, (operand, (access, class))) in row.operands.iter().zip(shape).enumerate() {
            if usize::from(operand.operand) != ordinal
                || operand.access != *access
                || operand.class != *class
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber
            {
                return Err(RuntimeSpillError::ConstraintMismatch);
            }
        }
    }
    Ok(())
}
