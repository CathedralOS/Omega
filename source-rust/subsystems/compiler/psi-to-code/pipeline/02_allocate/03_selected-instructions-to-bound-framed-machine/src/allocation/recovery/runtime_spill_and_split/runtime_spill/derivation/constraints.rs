// Verifies target spill-instruction constraints and derives the `SpillTransferKind`, effective clobbers, and store cost.

#![deny(clippy::wildcard_enum_match_arm)]

use super::super::{BitsConversion, RuntimeSpillError, SpillWidth, slot};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterInstructionConstraint, RegisterOperandAccess, RegisterUnitId,
};
use selected_instructions::VirtualRegister;

/// Exhaustive transfer contract for spilling and reloading a virtual register
/// across `(TargetArch × RegisterClass × SpillWidth)`. Every allocatable
/// register class on x86-64 (`GPR64`, scalar `Float32`/`Float64` in `VECTOR128`,
/// packed `VECTOR128`, packed `VECTOR256`) and AArch64 (`GPR64`, `FLOAT32`,
/// `FLOAT64`, `VECTOR128`) resolves to one explicit variant with zero wildcard
/// catch-alls.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpillTransferKind {
    /// 64-bit general-purpose word via direct stack-relative `Load64Frame` / `Store64`.
    GprWordDirectFrame,
    /// 64-bit general-purpose word via `FrameAddress` + `Load64` reload and `Store64` store.
    GprWordIndirectLoad,
    /// 32-bit or 64-bit IEEE float via direct stack-relative `LoadFloat64Frame` / `StoreFloat64Frame`.
    FloatWordDirectFrame,
    /// 32-bit or 64-bit IEEE float converted through a GPR carrier (`*ToBits`/`BitsTo*`)
    /// and direct `Load64Frame` / `Store64`.
    FloatWordCarrierDirectFrame,
    /// 32-bit or 64-bit IEEE float converted through a GPR carrier with indirect `Load64` reload.
    FloatWordCarrierIndirectLoad,
    /// 128-bit vector via direct stack-relative `PackedLoad128Frame` / `PackedStore128Frame`.
    Packed128DirectFrame,
    /// 128-bit vector via `FrameAddress` + `PackedLoad128` / `PackedStore128`.
    Packed128Indirect,
    /// 256-bit vector (x86-64 AVX2 `ymm`) via `FrameAddress` + `PackedLoad256` / `PackedStore256`.
    Packed256Indirect,
    Packed512Indirect,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SpillSlotDescriptor {
    pub byte_size: u32,
    pub alignment: u16,
    pub direct_frame_load: bool,
    pub direct_frame_store: bool,
    pub direct_float_frame: bool,
}

impl SpillTransferKind {
    pub(crate) const fn descriptor(self) -> SpillSlotDescriptor {
        match self {
            Self::GprWordDirectFrame | Self::FloatWordCarrierDirectFrame => SpillSlotDescriptor {
                byte_size: 8,
                alignment: 8,
                direct_frame_load: true,
                direct_frame_store: true,
                direct_float_frame: false,
            },
            Self::GprWordIndirectLoad | Self::FloatWordCarrierIndirectLoad => SpillSlotDescriptor {
                byte_size: 8,
                alignment: 8,
                direct_frame_load: false,
                direct_frame_store: true,
                direct_float_frame: false,
            },
            Self::FloatWordDirectFrame => SpillSlotDescriptor {
                byte_size: 8,
                alignment: 8,
                direct_frame_load: true,
                direct_frame_store: true,
                direct_float_frame: true,
            },
            Self::Packed128DirectFrame => SpillSlotDescriptor {
                byte_size: 16,
                alignment: 16,
                direct_frame_load: true,
                direct_frame_store: true,
                direct_float_frame: false,
            },
            Self::Packed128Indirect => SpillSlotDescriptor {
                byte_size: 16,
                alignment: 16,
                direct_frame_load: false,
                direct_frame_store: false,
                direct_float_frame: false,
            },
            Self::Packed256Indirect => SpillSlotDescriptor {
                byte_size: 32,
                alignment: 16,
                direct_frame_load: false,
                direct_frame_store: false,
                direct_float_frame: false,
            },
            Self::Packed512Indirect => SpillSlotDescriptor {
                byte_size: 64,
                alignment: 16,
                direct_frame_load: false,
                direct_frame_store: false,
                direct_float_frame: false,
            },
        }
    }
}

pub(crate) struct SpillAccessConstraints<'source> {
    pub transfer_kind: SpillTransferKind,
    pub address: &'source RegisterInstructionConstraint,
    pub load: &'source RegisterInstructionConstraint,
    pub store: &'source RegisterInstructionConstraint,
    pub direct_frame_load: bool, // True when the load addresses the stack slot directly without `FrameAddress`.
    pub direct_frame_store: bool, // True when the store addresses the stack slot directly without `FrameAddress`.
    pub direct_float_frame: bool, // True for `LoadFloat64Frame`/`StoreFloat64Frame` (no GPR carrier conversion).
    pub carrier_class: RegisterClassId, // GPR class used for `FrameAddress` and `bits_conversion` carriers.
    pub bits_conversion: Option<BitsConversion<'source>>,
    pub reload_clobbers: Vec<RegisterUnitId>, // Effective clobbers after stripping x86-64 `RFLAGS` when `slot.alignment <= 16`.
    pub store_clobbers: Vec<RegisterUnitId>,
    pub store_cost: usize, // Budget-step weight per emitted spill store.
    pub has_access_clobbers: bool,
}

pub(crate) fn verify_spill_constraints<'source>(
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
            (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) | (None, None) => None,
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
                (None, _) | (_, None) => return Err(RuntimeSpillError::UnsupportedValue),
            },
            // A target without 256-bit packed moves cannot spill a 256-bit packed vector.
            SpillWidth::Packed256 => match (keys.packed_load_256, keys.packed_store_256) {
                (Some(load), Some(store)) => (load, store, false, false, false),
                (None, _) | (_, None) => return Err(RuntimeSpillError::UnsupportedValue),
            },
            SpillWidth::Packed512 => match (keys.packed_load_512, keys.packed_store_512) {
                (Some(load), Some(store)) => (load, store, false, false, false),
                (None, _) | (_, None) => return Err(RuntimeSpillError::UnsupportedValue),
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
    let transfer_kind = match width {
        SpillWidth::Word => {
            if direct_float_frame {
                SpillTransferKind::FloatWordDirectFrame
            } else if victim.class == carrier_class {
                if direct_frame_load {
                    SpillTransferKind::GprWordDirectFrame
                } else {
                    SpillTransferKind::GprWordIndirectLoad
                }
            } else if direct_frame_load {
                SpillTransferKind::FloatWordCarrierDirectFrame
            } else {
                SpillTransferKind::FloatWordCarrierIndirectLoad
            }
        }
        SpillWidth::Packed128 => {
            if direct_packed_load && direct_packed_store {
                SpillTransferKind::Packed128DirectFrame
            } else {
                SpillTransferKind::Packed128Indirect
            }
        }
        SpillWidth::Packed256 => SpillTransferKind::Packed256Indirect,
        SpillWidth::Packed512 => SpillTransferKind::Packed512Indirect,
    };
    let descriptor = transfer_kind.descriptor();
    debug_assert_eq!(
        (descriptor.byte_size, descriptor.alignment),
        width.slot_shape()
    );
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
            SpillWidth::Packed512 => 512,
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
    if !packed && !direct_float_frame {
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
        if [address, load, store]
            .iter()
            .flat_map(|row| row.operands.iter())
            .any(|operand| operand.class != carrier_class)
        {
            return Err(RuntimeSpillError::ConstraintMismatch);
        }
    }
    let any_raw_clobbers =
        !address.clobbers.is_empty() || !load.clobbers.is_empty() || !store.clobbers.is_empty();
    let access_rows = [address, load, store];
    if any_raw_clobbers
        && access_rows.iter().any(|writer| {
            writer.clobbers.iter().any(|unit| {
                access_rows
                    .iter()
                    .any(|reader| reader.implicit_uses.contains(unit))
            })
        })
    {
        return Err(RuntimeSpillError::ConstraintMismatch);
    }
    let bits_conversion = if packed || direct_float_frame || victim.class == carrier_class {
        None
    } else {
        Some(bits_transport(environment, victim, carrier_class)?)
    };
    let (reload_clobbers, store_clobbers) = if !any_raw_clobbers {
        (Vec::new(), Vec::new())
    } else {
        // On x86-64, frame-relative memory and address instructions (`FrameAddress`,
        // `Load64Frame`, `Store64`, `PackedLoad128Frame`, `PackedStore128Frame`)
        // encode with `alignment_bytes == 1` (`lea` / `mov [rsp+disp]` / `vmovups [rsp+disp]`)
        // whenever `slot.alignment <= 16` (all `Word`, `Packed128`, `Packed256`, and
        // `Packed512` spill slots, since x86-64 VEX/EVEX unaligned loads/stores accept
        // 16-byte stack alignment directly), and never modify `RFLAGS`.
        let abi_stack_alignment_bytes = 16u16;
        let x86_alignment_is_one = match environment.target().architecture {
            target::Architecture::X86_64 => descriptor.alignment <= abi_stack_alignment_bytes,
            target::Architecture::Aarch64
            | target::Architecture::Alpha
            | target::Architecture::Riscv64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => false,
        };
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
        (reload_clobbers, store_clobbers)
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
        transfer_kind,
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
        .class(victim.class)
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
