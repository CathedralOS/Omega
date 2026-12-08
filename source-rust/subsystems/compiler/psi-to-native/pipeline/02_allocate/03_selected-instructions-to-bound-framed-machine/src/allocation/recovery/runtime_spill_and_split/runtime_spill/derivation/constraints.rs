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
    let (load_key, store_key) = match width {
        SpillWidth::Word => (
            keys.load64_frame
                .or(keys.load64)
                .ok_or(RuntimeSpillError::ConstraintMismatch)?,
            keys.store64.ok_or(RuntimeSpillError::ConstraintMismatch)?,
        ),
        // A target without 128-bit packed moves cannot spill a 128-bit packed vector.
        SpillWidth::Packed128 => match (keys.packed_load_128, keys.packed_store_128) {
            (Some(load), Some(store)) => (load, store),
            _ => return Err(RuntimeSpillError::UnsupportedValue),
        },
        // A target without 256-bit packed moves cannot spill a 256-bit packed vector.
        SpillWidth::Packed256 => match (keys.packed_load_256, keys.packed_store_256) {
            (Some(load), Some(store)) => (load, store),
            _ => return Err(RuntimeSpillError::UnsupportedValue),
        },
    };
    let load = environment
        .constraint(load_key)
        .ok_or(RuntimeSpillError::ConstraintMismatch)?;
    let store = environment
        .constraint(store_key)
        .ok_or(RuntimeSpillError::ConstraintMismatch)?;
    let direct_frame_load = !packed && load.operands.len() == 1;
    if direct_frame_load {
        if load.implicit_uses != address.implicit_uses {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
    } else if !load.implicit_uses.is_empty() {
        return Err(RuntimeSpillError::ConstraintMismatch);
    }
    let carrier_class = address
        .operands
        .first()
        .map_or(Err(RuntimeSpillError::ConstraintMismatch), |operand| {
            Ok(operand.class)
        })?;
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
        )?;
    } else if matches!(
        victim.origin,
        selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. }
    ) && victim.class != carrier_class
    {
        return Err(RuntimeSpillError::UnsupportedValue);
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
        if packed {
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
    let bits_conversion = if packed || victim.class == carrier_class {
        None
    } else {
        Some(bits_transport(environment, victim, carrier_class)?)
    };
    // A packed store takes the slot address first, so it writes what
    // `FrameAddress` writes too.
    let reload_clobbers: Vec<RegisterUnitId> = if direct_frame_load {
        load.clobbers.clone()
    } else {
        address
            .clobbers
            .iter()
            .chain(&load.clobbers)
            .copied()
            .collect()
    };
    let store_clobbers: Vec<RegisterUnitId> = if packed {
        address
            .clobbers
            .iter()
            .chain(&store.clobbers)
            .copied()
            .collect()
    } else {
        store.clobbers.clone()
    };
    let store_cost = if packed {
        3
    } else {
        (if bits_conversion.is_some() { 3 } else { 1 }) + store.operands.len() - 1
    };
    let has_access_clobbers = access_rows.iter().any(|row| !row.clobbers.is_empty());
    Ok(SpillAccessConstraints {
        address,
        load,
        store,
        carrier_class,
        bits_conversion,
        reload_clobbers,
        store_clobbers,
        store_cost,
        has_access_clobbers,
    })
}

/// Check the rows a 16-byte spill uses: `FrameAddress` defines a pointer,
/// `PackedLoad128` reads 16 bytes through it into the victim's class and
/// `PackedStore128` writes 16 bytes from it. Every allocatable view of the
/// victim's class must be exactly 128 bits, so those 16 bytes are the whole
/// register: nothing is truncated and nothing wider is left behind.
fn packed_rows_fit(
    environment: &ValidatedTargetRegisterEnvironment,
    victim: &VirtualRegister,
    address: &RegisterInstructionConstraint,
    load: &RegisterInstructionConstraint,
    store: &RegisterInstructionConstraint,
    pointer_class: RegisterClassId,
    expected_bits: u16,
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
    for (row, shape) in [
        (address, &[(Def, pointer_class)][..]),
        (load, &[(Use, pointer_class), (Def, victim.class)][..]),
        (store, &[(Use, pointer_class), (Use, victim.class)][..]),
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
