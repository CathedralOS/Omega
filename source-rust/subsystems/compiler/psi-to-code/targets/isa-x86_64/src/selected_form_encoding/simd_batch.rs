// Kind-bucketed 16-wide SIMD x86-64 selected-form batch encoders, 16-wide
// declared-size validators, and canonical effect templates for Native 07.
//
// Each kernel processes homogeneous instruction columns in 16-lane vectors
// (AVX-512 -> AVX2 -> SSE2 on x86-64; NEON on AArch64), padding any final
// partial chunk to 16 lanes so tail items run through the same vectorized
// path with zero unvectorized paths. Every emitted byte sequence matches the
// corresponding scalar encoder bit-for-bit, verified exhaustively by unit tests.

use super::request_validation::{
    canonical_gpr64_code as lookup_gpr64_code, canonical_view_tables,
    canonical_xmm128_code as lookup_xmm128_code,
};
use register_model::{RegisterConstraintKey, RegisterViewId};
use selected_instructions::{
    ImplicitMachineState, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
};
use std::sync::OnceLock;

/// Canonical O(1) GPR64 hardware code lookup (`0..=15`, excluding `4`/`rsp`).
#[inline(always)]
pub fn canonical_gpr64_code(view_id: RegisterViewId) -> Option<u8> {
    lookup_gpr64_code(view_id)
}

/// Canonical O(1) XMM 128-bit hardware code lookup (`0..=31`).
#[inline(always)]
pub fn canonical_xmm128_code(view_id: RegisterViewId) -> Option<u8> {
    lookup_xmm128_code(view_id)
}

/// Canonical `xmm0` register view ID.
#[inline(always)]
pub fn canonical_xmm0_view_id() -> RegisterViewId {
    canonical_view_tables().xmm0_view
}

/// Canonical `rsp` register view ID.
#[inline(always)]
pub fn canonical_rsp_view_id() -> RegisterViewId {
    canonical_view_tables().rsp_view
}

/// Narrow stack-frame load/store sub-forms (`alignment == 1`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum FrameNarrowForm {
    Load32,
    Load16,
    Load8,
    Store32,
    Store16,
    Store8,
}

/// Narrow ordinary pointer memory sub-forms (`byte_size < 8`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum OrdinaryMemNarrowForm {
    Load32,
    Load16,
    Load8,
    Store32,
    Store16,
    Store8,
}

/// Canonical effect templates shared across all homogeneous batch buckets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(usize)]
pub enum BatchEffectsTemplate {
    CopyI64 = 0,
    MaterializeI64Imm = 1,
    MaterializeI64Zero = 2,
    CompareI64Zero = 3,
    CompareI64 = 4,
    CompareI64Immediate = 5,
    ImageAddress = 6,
    Return = 7,
    FrameAddress = 8,
    Load64Frame = 9,
    Load32Frame = 10,
    Load16Frame = 11,
    Load8Frame = 12,
    Store64 = 13,
    Store32Frame = 14,
    Store16Frame = 15,
    Store8Frame = 16,
    PackedLoad128Frame = 17,
    PackedStore128Frame = 18,
    Load64 = 19,
    Load32 = 20,
    Load16 = 21,
    Load8 = 22,
    Store = 23,
    AddressOffset = 24,
    CopyBytes = 25,
    VectorCopyBytes = 26,
}

pub const BATCH_EFFECTS_TEMPLATE_COUNT: usize = 27;

struct CanonicalBatchEffectsTable {
    entries: [MachineEncodedEffects; BATCH_EFFECTS_TEMPLATE_COUNT],
}

fn build_constraint_effects(
    catalog: &register_model::RegisterConstraintCatalog,
    key: RegisterConstraintKey,
    reads: &[u16],
    writes: &[u16],
    memory: MachineEncodedMemoryEffect,
    trap: MachineEncodedTrapBehavior,
) -> MachineEncodedEffects {
    let constraint = catalog
        .constraint(key)
        .expect("canonical x86-64 batch constraint");
    MachineEncodedEffects {
        external_operand_reads: reads.to_vec(),
        external_operand_writes: writes.to_vec(),
        implicit_state: ImplicitMachineState::None,
        implicit_unit_uses: constraint.implicit_uses.clone(),
        implicit_unit_defs: constraint.implicit_defs.clone(),
        implicit_unit_clobbers: constraint.clobbers.clone(),
        memory,
        stack: MachineEncodedStackEffect::UnchangedV1,
        trap,
        control: MachineEncodedControlEffect::FallThroughV1,
    }
}

/// Returns the canonical `MachineEncodedEffects` for `template`, initialized once
/// from the canonical x86-64 register model and constraint catalog.
#[inline(always)]
pub fn canonical_batch_effects(template: BatchEffectsTemplate) -> &'static MachineEncodedEffects {
    static TABLE: OnceLock<CanonicalBatchEffectsTable> = OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let physical = crate::validated_x86_64_physical_register_model();
        let catalog_cow = crate::x86_64_register_constraint_catalog_for(physical);
        let catalog = catalog_cow.as_ref();
        let views = canonical_view_tables();
        let rsp = views.rsp_view;

        let make_scalar = |reads: &[u16],
                           writes: &[u16],
                           defs: &[register_model::RegisterUnitId],
                           clobbers: &[register_model::RegisterUnitId]| {
            MachineEncodedEffects {
                external_operand_reads: reads.to_vec(),
                external_operand_writes: writes.to_vec(),
                implicit_state: ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: defs.to_vec(),
                implicit_unit_clobbers: clobbers.to_vec(),
                memory: MachineEncodedMemoryEffect::NoneV1,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::NeverV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            }
        };

        let make_copy_bytes = |clobbers: &[register_model::RegisterUnitId]| MachineEncodedEffects {
            external_operand_reads: vec![0, 1, 2],
            external_operand_writes: vec![3, 4],
            implicit_state: ImplicitMachineState::None,
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: clobbers.to_vec(),
            memory: MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
                count_operand: 2,
            },
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        };

        let entries = [
            // CopyI64
            make_scalar(&[0], &[1], &[], &[]),
            // MaterializeI64Imm
            make_scalar(&[], &[0], &[], &[]),
            // MaterializeI64Zero
            make_scalar(&[], &[0], &[], &views.condition_flags_units),
            // CompareI64Zero
            make_scalar(&[0], &[], &views.condition_flags_units, &[]),
            // CompareI64
            make_scalar(&[0, 1], &[], &views.condition_flags_units, &[]),
            // CompareI64Immediate
            make_scalar(&[0], &[], &views.condition_flags_units, &[]),
            // ImageAddress
            make_scalar(&[], &[0], &[], &[]),
            // Return
            MachineEncodedEffects {
                external_operand_reads: Vec::new(),
                external_operand_writes: Vec::new(),
                implicit_state: ImplicitMachineState::None,
                implicit_unit_uses: views.rsp_units.clone(),
                implicit_unit_defs: views.rsp_and_rip_units.clone(),
                implicit_unit_clobbers: Vec::new(),
                memory: MachineEncodedMemoryEffect::ReadActivationStackV1 {
                    stack_pointer: rsp,
                    byte_count: 8,
                },
                stack: MachineEncodedStackEffect::PopBytesV1 {
                    stack_pointer: rsp,
                    byte_count: 8,
                },
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::ReturnFromActivationStackV1,
            },
            // FrameAddress
            build_constraint_effects(
                catalog,
                crate::X86_64_FRAME_ADDRESS,
                &[],
                &[0],
                MachineEncodedMemoryEffect::NoneV1,
                MachineEncodedTrapBehavior::NeverV1,
            ),
            // Load64Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_LOAD64_FRAME,
                &[],
                &[0],
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 8,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Load32Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_LOAD32_FRAME,
                &[],
                &[0],
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 4,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Load16Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_LOAD16_FRAME,
                &[],
                &[0],
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 2,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Load8Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_LOAD8_FRAME,
                &[],
                &[0],
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 1,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Store64
            build_constraint_effects(
                catalog,
                crate::X86_64_STORE64,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 8,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Store32Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_STORE32_FRAME,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 4,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Store16Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_STORE16_FRAME,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 2,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Store8Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_STORE8_FRAME,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 1,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // PackedLoad128Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_PACKED_LOAD_128_FRAME,
                &[],
                &[0, 1],
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 16,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // PackedStore128Frame
            build_constraint_effects(
                catalog,
                crate::X86_64_PACKED_STORE_128_FRAME,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer: rsp,
                    byte_count: 16,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Load64
            build_constraint_effects(
                catalog,
                crate::X86_64_LOAD64,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: 8,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Load32
            build_constraint_effects(
                catalog,
                crate::X86_64_LOAD32,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: 4,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Load16
            build_constraint_effects(
                catalog,
                crate::X86_64_LOAD16,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: 2,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Load8
            build_constraint_effects(
                catalog,
                crate::X86_64_LOAD8,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: 1,
                },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // Store
            build_constraint_effects(
                catalog,
                crate::X86_64_STORE,
                &[0, 1],
                &[],
                MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            ),
            // AddressOffset
            build_constraint_effects(
                catalog,
                crate::X86_64_ADDRESS_OFFSET,
                &[0],
                &[1],
                MachineEncodedMemoryEffect::NoneV1,
                MachineEncodedTrapBehavior::NeverV1,
            ),
            // CopyBytes
            make_copy_bytes(&views.condition_flags_units),
            // VectorCopyBytes
            make_copy_bytes(&views.ymm0_and_flags_units),
        ];
        CanonicalBatchEffectsTable { entries }
    });
    &table.entries[template as usize]
}

// --- SIMD architecture dispatch ---

#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, PartialEq, Eq)]
enum X86SimdTier {
    Avx512,
    Avx2,
    Sse2,
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn detect_x86_tier() -> X86SimdTier {
    static TIER: OnceLock<X86SimdTier> = OnceLock::new();
    *TIER.get_or_init(|| {
        if std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512bw")
            && std::is_x86_feature_detected!("avx512vl")
        {
            X86SimdTier::Avx512
        } else if std::is_x86_feature_detected!("avx2") {
            X86SimdTier::Avx2
        } else {
            X86SimdTier::Sse2
        }
    })
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
compile_error!("isa_x86_64::simd_batch requires x86_64 (AVX-512/AVX2/SSE2) or aarch64 (NEON) SIMD");

// --- 16-wide SIMD declared-size validation ---

/// Validates `min_sizes[lane] <= actual_sizes[lane] <= max_sizes[lane]` across
/// all entries using 16-wide SIMD comparisons, returning the first failing
/// index if any entry violates its declared bounds.
pub fn validate_declared_sizes_batch(
    actual_sizes: &[u16],
    min_sizes: &[u16],
    max_sizes: &[u16],
) -> Option<usize> {
    let total = actual_sizes.len();
    debug_assert_eq!(min_sizes.len(), total);
    debug_assert_eq!(max_sizes.len(), total);
    if total == 0 {
        return None;
    }

    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86SimdTier::Avx512 => {
                // SAFETY: AVX-512 F/BW/VL verified by `detect_x86_tier`.
                unsafe { x86_64_kernels::validate_sizes_avx512(actual_sizes, min_sizes, max_sizes) }
            }
            X86SimdTier::Avx2 => {
                // SAFETY: AVX2 verified by `detect_x86_tier`.
                unsafe { x86_64_kernels::validate_sizes_avx2(actual_sizes, min_sizes, max_sizes) }
            }
            X86SimdTier::Sse2 => {
                // SAFETY: SSE2 is mandatory on x86-64.
                unsafe { x86_64_kernels::validate_sizes_sse2(actual_sizes, min_sizes, max_sizes) }
            }
        }
    }

    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe { aarch64_kernels::validate_sizes_neon(actual_sizes, min_sizes, max_sizes) }
    }
}

// --- 16-wide SIMD instruction-field kernels ---

/// Computes 16-lane `CopyI64` REX, ModRM, and byte-length vectors in SIMD.
#[inline(always)]
fn compute_copy_i64_chunk16(
    source_block: &[u8; 16],
    destination_block: &[u8; 16],
    out_rex: &mut [u8; 16],
    out_modrm: &mut [u8; 16],
    out_lengths: &mut [u8; 16],
) {
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: SSE2 is mandatory on x86-64 (16 bytes fits in one 128-bit XMM register).
        unsafe {
            x86_64_kernels::copy_i64_chunk16_sse2(
                source_block,
                destination_block,
                out_rex,
                out_modrm,
                out_lengths,
            );
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe {
            aarch64_kernels::copy_i64_chunk16_neon(
                source_block,
                destination_block,
                out_rex,
                out_modrm,
                out_lengths,
            );
        }
    }
}

/// Computes 16-lane 64-bit `rr64` REX (`0x48 | ((reg>>3)<<2) | (rm>>3)`) and
/// ModRM (`0xC0 | ((reg&7)<<3) | (rm&7)`) in SIMD.
#[inline(always)]
fn compute_rr64_chunk16(
    reg_block: &[u8; 16],
    rm_block: &[u8; 16],
    out_rex: &mut [u8; 16],
    out_modrm: &mut [u8; 16],
) {
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: SSE2 is mandatory on x86-64.
        unsafe {
            x86_64_kernels::rr64_chunk16_sse2(reg_block, rm_block, out_rex, out_modrm);
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe {
            aarch64_kernels::rr64_chunk16_neon(reg_block, rm_block, out_rex, out_modrm);
        }
    }
}

/// Classifies 16 `i32` displacements (`base` = RSP/4, always SIB) into ModRM
/// `mode` (`0`, `1`, or `2`) and displacement byte count (`0`, `1`, or `4`) in SIMD.
#[inline(always)]
fn classify_frame_displacements16(
    disp_block: &[i32; 16],
    out_modes: &mut [u8; 16],
    out_disp_lengths: &mut [u8; 16],
) {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86SimdTier::Avx512 => {
                // SAFETY: AVX-512 F/BW/VL verified by `detect_x86_tier`.
                unsafe {
                    x86_64_kernels::classify_frame_disp16_avx512(
                        disp_block,
                        out_modes,
                        out_disp_lengths,
                    );
                }
            }
            X86SimdTier::Avx2 => {
                // SAFETY: AVX2 verified by `detect_x86_tier`.
                unsafe {
                    x86_64_kernels::classify_frame_disp16_avx2(
                        disp_block,
                        out_modes,
                        out_disp_lengths,
                    );
                }
            }
            X86SimdTier::Sse2 => {
                // SAFETY: SSE2 is mandatory on x86-64.
                unsafe {
                    x86_64_kernels::classify_frame_disp16_sse2(
                        disp_block,
                        out_modes,
                        out_disp_lengths,
                    );
                }
            }
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe {
            aarch64_kernels::classify_frame_disp16_neon(disp_block, out_modes, out_disp_lengths);
        }
    }
}

/// Classifies 16 `(base_code, disp)` pairs for ordinary pointer memory into
/// ModRM `mode` (`0`, `1`, or `2`), displacement byte count (`0`, `1`, or `4`),
/// and `has_sib` (`0` or `1`, true iff `base & 7 == 4`) in SIMD.
#[inline(always)]
fn classify_pointer_displacements16(
    base_block: &[u8; 16],
    disp_block: &[i32; 16],
    out_modes: &mut [u8; 16],
    out_disp_lengths: &mut [u8; 16],
    out_has_sib: &mut [u8; 16],
) {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86SimdTier::Avx512 => {
                // SAFETY: AVX-512 F/BW/VL verified by `detect_x86_tier`.
                unsafe {
                    x86_64_kernels::classify_ptr_disp16_avx512(
                        base_block,
                        disp_block,
                        out_modes,
                        out_disp_lengths,
                        out_has_sib,
                    );
                }
            }
            X86SimdTier::Avx2 => {
                // SAFETY: AVX2 verified by `detect_x86_tier`.
                unsafe {
                    x86_64_kernels::classify_ptr_disp16_avx2(
                        base_block,
                        disp_block,
                        out_modes,
                        out_disp_lengths,
                        out_has_sib,
                    );
                }
            }
            X86SimdTier::Sse2 => {
                // SAFETY: SSE2 is mandatory on x86-64.
                unsafe {
                    x86_64_kernels::classify_ptr_disp16_sse2(
                        base_block,
                        disp_block,
                        out_modes,
                        out_disp_lengths,
                        out_has_sib,
                    );
                }
            }
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe {
            aarch64_kernels::classify_ptr_disp16_neon(
                base_block,
                disp_block,
                out_modes,
                out_disp_lengths,
                out_has_sib,
            );
        }
    }
}

/// Computes 16-lane packed 4-byte headers `[rex, opcode, modrm, 0x24]` and
/// instruction lengths (`4`, `5`, or `8`) for 64-bit frame operations in SIMD.
#[inline(always)]
fn pack_frame64_chunk16(
    opcode: u8,
    register_block: &[u8; 16],
    disp_block: &[i32; 16],
    out_headers: &mut [u32; 16],
    out_lengths: &mut [u8; 16],
) {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86SimdTier::Avx512 => {
                // SAFETY: AVX-512 F/BW/VL verified by `detect_x86_tier`.
                unsafe {
                    x86_64_kernels::pack_frame64_chunk16_avx512(
                        opcode,
                        register_block,
                        disp_block,
                        out_headers,
                        out_lengths,
                    );
                }
            }
            X86SimdTier::Avx2 => {
                // SAFETY: AVX2 verified by `detect_x86_tier`.
                unsafe {
                    x86_64_kernels::pack_frame64_chunk16_avx2(
                        opcode,
                        register_block,
                        disp_block,
                        out_headers,
                        out_lengths,
                    );
                }
            }
            X86SimdTier::Sse2 => {
                // SAFETY: SSE2 is mandatory on x86-64.
                unsafe {
                    x86_64_kernels::pack_frame64_chunk16_sse2(
                        opcode,
                        register_block,
                        disp_block,
                        out_headers,
                        out_lengths,
                    );
                }
            }
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe {
            aarch64_kernels::pack_frame64_chunk16_neon(
                opcode,
                register_block,
                disp_block,
                out_headers,
                out_lengths,
            );
        }
    }
}

/// Classifies 16 `u64` immediates into `MaterializeI64` sub-encoding tags:
/// `0` = zero-extended `u32`, `1` = sign-extended negative `i32`, `2` = full `u64`.
#[inline(always)]
fn classify_imm64_chunk16(imm_block: &[u64; 16], out_classes: &mut [u8; 16]) {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86SimdTier::Avx512 => {
                // SAFETY: AVX-512 F/BW/VL verified by `detect_x86_tier`.
                unsafe { x86_64_kernels::classify_imm64_chunk16_avx512(imm_block, out_classes) }
            }
            X86SimdTier::Avx2 => {
                // SAFETY: AVX2 verified by `detect_x86_tier`.
                unsafe { x86_64_kernels::classify_imm64_chunk16_avx2(imm_block, out_classes) }
            }
            X86SimdTier::Sse2 => {
                // SAFETY: SSE2 is mandatory on x86-64.
                unsafe { x86_64_kernels::classify_imm64_chunk16_sse2(imm_block, out_classes) }
            }
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe { aarch64_kernels::classify_imm64_chunk16_neon(imm_block, out_classes) }
    }
}

// --- Public 16-wide batch instruction encoders ---

/// Batch-encodes homogeneous `CopyI64` rows straight into `out_bytes`.
pub fn encode_copy_i64_batch(
    source_codes: &[u8],
    destination_codes: &[u8],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = source_codes.len();
    debug_assert_eq!(destination_codes.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 3 + 8);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut rex_block = [0u8; 16];
    let mut modrm_block = [0u8; 16];
    let mut length_block = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut src_block = [0u8; 16];
        let mut dst_block = [0u8; 16];
        src_block[..active_lanes]
            .copy_from_slice(&source_codes[chunk_start..chunk_start + active_lanes]);
        dst_block[..active_lanes]
            .copy_from_slice(&destination_codes[chunk_start..chunk_start + active_lanes]);
        compute_copy_i64_chunk16(
            &src_block,
            &dst_block,
            &mut rex_block,
            &mut modrm_block,
            &mut length_block,
        );
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let byte_count = length_block[lane] as usize;
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            let packed =
                u32::from(rex_block[lane]) | (0x89u32 << 8) | (u32::from(modrm_block[lane]) << 16);
            // SAFETY: `out_bytes` has at least `cursor + 4 <= total * 3 + 8` bytes reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u32>(), packed.to_le());
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: All bytes in `0..cursor` were initialized by the non-overlapping advancing writes.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes 64-bit RSP-relative frame operations (`FrameAddress` = `0x8d`,
/// `Load64Frame` = `0x8b`, `Store64` = `0x89`) with `alignment == 1`.
pub fn encode_frame64_batch(
    opcode: u8,
    register_codes: &[u8],
    displacements: &[i32],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = register_codes.len();
    debug_assert_eq!(displacements.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 8 + 8);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut headers = [0u32; 16];
    let mut lengths = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut reg_block = [0u8; 16];
        let mut disp_block = [0i32; 16];
        reg_block[..active_lanes]
            .copy_from_slice(&register_codes[chunk_start..chunk_start + active_lanes]);
        disp_block[..active_lanes]
            .copy_from_slice(&displacements[chunk_start..chunk_start + active_lanes]);
        pack_frame64_chunk16(opcode, &reg_block, &disp_block, &mut headers, &mut lengths);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let byte_count = lengths[lane] as usize;
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            let word = u64::from(headers[lane]) | (u64::from(disp_block[lane] as u32) << 32);
            // SAFETY: `out_bytes` has at least `cursor + 8 <= start + total * 8 + 8` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u64>(), word.to_le());
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes `PackedLoad128Frame` (`is_load = true`, `movups xmm, [rsp+d]`)
/// and `PackedStore128Frame` (`is_load = false`, `movups [rsp+d], xmm`) for
/// `xmm0..xmm15` with `alignment == 1`.
pub fn encode_frame_packed128_batch(
    is_load: bool,
    xmm_codes: &[u8],
    displacements: &[i32],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = xmm_codes.len();
    debug_assert_eq!(displacements.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    let opcode = if is_load { 0x10u32 } else { 0x11u32 };
    out_bytes.reserve(total * 9 + 16);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut modes = [0u8; 16];
    let mut disp_lengths = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut disp_block = [0i32; 16];
        disp_block[..active_lanes]
            .copy_from_slice(&displacements[chunk_start..chunk_start + active_lanes]);
        classify_frame_displacements16(&disp_block, &mut modes, &mut disp_lengths);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let xmm_code = xmm_codes[row_slot];
            let has_rex = (xmm_code >> 3) & 1;
            let modrm = (modes[lane] << 6) | ((xmm_code & 7) << 3) | 4;
            let body_header = 0x0fu32 | (opcode << 8) | (u32::from(modrm) << 16) | (0x24u32 << 24);
            let body = u64::from(body_header) | (u64::from(disp_block[lane] as u32) << 32);
            let (low_word, high_byte) = if has_rex != 0 {
                (0x44u64 | (body << 8), (body >> 56) as u8)
            } else {
                (body, 0u8)
            };
            let byte_count = 4usize + usize::from(has_rex) + usize::from(disp_lengths[lane]);
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            // SAFETY: `out_bytes` has at least `cursor + 9 <= start + total * 9 + 16` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u64>(), low_word.to_le());
                *out_ptr.add(cursor + 8) = high_byte;
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes narrow RSP-relative frame loads and stores (`alignment == 1`).
pub fn encode_frame_narrow_batch(
    form: FrameNarrowForm,
    register_codes: &[u8],
    displacements: &[i32],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = register_codes.len();
    debug_assert_eq!(displacements.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 9 + 16);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut modes = [0u8; 16];
    let mut disp_lengths = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut disp_block = [0i32; 16];
        disp_block[..active_lanes]
            .copy_from_slice(&displacements[chunk_start..chunk_start + active_lanes]);
        classify_frame_displacements16(&disp_block, &mut modes, &mut disp_lengths);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let reg = register_codes[row_slot];
            let modrm = (modes[lane] << 6) | ((reg & 7) << 3) | 4;
            let disp_len = usize::from(disp_lengths[lane]);
            let disp_bytes = disp_block[lane].to_le_bytes();
            let mut instruction_buf = [0u8; 16];
            let mut pos = 0usize;
            if matches!(form, FrameNarrowForm::Store16) {
                instruction_buf[pos] = 0x66;
                pos += 1;
            }
            let rex_byte = 0x40 | ((reg >> 3) << 2);
            if rex_byte != 0x40 || (matches!(form, FrameNarrowForm::Store8) && reg >= 4) {
                instruction_buf[pos] = rex_byte;
                pos += 1;
            }
            match form {
                FrameNarrowForm::Load8 => {
                    instruction_buf[pos] = 0x0f;
                    instruction_buf[pos + 1] = 0xb6;
                    pos += 2;
                }
                FrameNarrowForm::Load16 => {
                    instruction_buf[pos] = 0x0f;
                    instruction_buf[pos + 1] = 0xb7;
                    pos += 2;
                }
                FrameNarrowForm::Load32 => {
                    instruction_buf[pos] = 0x8b;
                    pos += 1;
                }
                FrameNarrowForm::Store8 => {
                    instruction_buf[pos] = 0x88;
                    pos += 1;
                }
                FrameNarrowForm::Store16 | FrameNarrowForm::Store32 => {
                    instruction_buf[pos] = 0x89;
                    pos += 1;
                }
            }
            instruction_buf[pos] = modrm;
            instruction_buf[pos + 1] = 0x24;
            pos += 2;
            instruction_buf[pos..pos + 4].copy_from_slice(&disp_bytes);
            let byte_count = pos + disp_len;
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            // SAFETY: `out_bytes` has at least `cursor + 16 <= start + total * 9 + 16` reserved.
            unsafe {
                std::ptr::copy_nonoverlapping(instruction_buf.as_ptr(), out_ptr.add(cursor), 16);
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes `MaterializeI64` (`alternative.variant == 1`: `xor r32, r32`).
pub fn encode_materialize_i64_zero_batch(
    register_codes: &[u8],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = register_codes.len();
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 3 + 8);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut rex_block = [0u8; 16];
    let mut modrm_block = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut reg_block = [0u8; 16];
        reg_block[..active_lanes]
            .copy_from_slice(&register_codes[chunk_start..chunk_start + active_lanes]);
        compute_rr64_chunk16(&reg_block, &reg_block, &mut rex_block, &mut modrm_block);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let reg = reg_block[lane];
            let modrm = modrm_block[lane];
            let (packed, byte_count) = if reg >= 8 {
                (0x45u32 | (0x31u32 << 8) | (u32::from(modrm) << 16), 3usize)
            } else {
                (0x31u32 | (u32::from(modrm) << 8), 2usize)
            };
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            // SAFETY: `out_bytes` has at least `cursor + 4 <= start + total * 3 + 8` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u32>(), packed.to_le());
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes `MaterializeI64` (`alternative.variant == 0`).
pub fn encode_materialize_i64_imm_batch(
    register_codes: &[u8],
    immediates: &[u64],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = register_codes.len();
    debug_assert_eq!(immediates.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 10 + 16);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut classes = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut imm_block = [0u64; 16];
        imm_block[..active_lanes]
            .copy_from_slice(&immediates[chunk_start..chunk_start + active_lanes]);
        classify_imm64_chunk16(&imm_block, &mut classes);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let reg = register_codes[row_slot];
            let bits = imm_block[lane];
            let (low_word, high_word, byte_count): (u64, u16, usize) = match classes[lane] {
                0 => {
                    let low32 = bits as u32;
                    if reg >= 8 {
                        let word = 0x41u64
                            | (u64::from(0xb8u8 | (reg & 7)) << 8)
                            | (u64::from(low32) << 16);
                        (word, 0, 6)
                    } else {
                        let word = u64::from(0xb8u8 | (reg & 7)) | (u64::from(low32) << 8);
                        (word, 0, 5)
                    }
                }
                1 => {
                    let low32 = bits as u32;
                    let word = u64::from(0x48u8 | (reg >> 3))
                        | (0xc7u64 << 8)
                        | (u64::from(0xc0u8 | (reg & 7)) << 16)
                        | (u64::from(low32) << 24);
                    (word, 0, 7)
                }
                _ => {
                    let word = u64::from(0x48u8 | (reg >> 3))
                        | (u64::from(0xb8u8 | (reg & 7)) << 8)
                        | (bits << 16);
                    let tail = (bits >> 48) as u16;
                    (word, tail, 10)
                }
            };
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            // SAFETY: `out_bytes` has at least `cursor + 10 <= start + total * 10 + 16` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u64>(), low_word.to_le());
                std::ptr::write_unaligned(out_ptr.add(cursor + 8).cast::<u16>(), high_word.to_le());
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes 64-bit ordinary pointer memory operations (`Load64` = `0x8b`,
/// `Store(8)` = `0x89`, `AddressOffset` = `0x8d` with `displacement <= i32::MAX`).
pub fn encode_ordinary_mem64_batch(
    opcode: u8,
    base_codes: &[u8],
    reg_codes: &[u8],
    displacements: &[i32],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = base_codes.len();
    debug_assert_eq!(reg_codes.len(), total);
    debug_assert_eq!(displacements.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 8 + 16);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut modes = [0u8; 16];
    let mut disp_lengths = [0u8; 16];
    let mut has_sib = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut base_block = [0u8; 16];
        let mut disp_block = [0i32; 16];
        base_block[..active_lanes]
            .copy_from_slice(&base_codes[chunk_start..chunk_start + active_lanes]);
        disp_block[..active_lanes]
            .copy_from_slice(&displacements[chunk_start..chunk_start + active_lanes]);
        classify_pointer_displacements16(
            &base_block,
            &disp_block,
            &mut modes,
            &mut disp_lengths,
            &mut has_sib,
        );
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let base = base_block[lane];
            let reg = reg_codes[row_slot];
            let rex_byte = 0x48u8 | ((reg >> 3) << 2) | (base >> 3);
            let modrm = (modes[lane] << 6) | ((reg & 7) << 3) | (base & 7);
            let sib = has_sib[lane];
            let disp_u32 = disp_block[lane] as u32;
            let word = if sib != 0 {
                u64::from(rex_byte)
                    | (u64::from(opcode) << 8)
                    | (u64::from(modrm) << 16)
                    | (0x24u64 << 24)
                    | (u64::from(disp_u32) << 32)
            } else {
                u64::from(rex_byte)
                    | (u64::from(opcode) << 8)
                    | (u64::from(modrm) << 16)
                    | (u64::from(disp_u32) << 24)
            };
            let byte_count = 3usize + usize::from(sib) + usize::from(disp_lengths[lane]);
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            // SAFETY: `out_bytes` has at least `cursor + 8 <= start + total * 8 + 16` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u64>(), word.to_le());
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes narrow ordinary pointer memory operations (`Load32`, `Load16`,
/// `Load8`, `Store(4)`, `Store(2)`, `Store(1)`).
pub fn encode_ordinary_mem_narrow_batch(
    form: OrdinaryMemNarrowForm,
    base_codes: &[u8],
    reg_codes: &[u8],
    displacements: &[i32],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = base_codes.len();
    debug_assert_eq!(reg_codes.len(), total);
    debug_assert_eq!(displacements.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 9 + 16);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut modes = [0u8; 16];
    let mut disp_lengths = [0u8; 16];
    let mut has_sib = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut base_block = [0u8; 16];
        let mut disp_block = [0i32; 16];
        base_block[..active_lanes]
            .copy_from_slice(&base_codes[chunk_start..chunk_start + active_lanes]);
        disp_block[..active_lanes]
            .copy_from_slice(&displacements[chunk_start..chunk_start + active_lanes]);
        classify_pointer_displacements16(
            &base_block,
            &disp_block,
            &mut modes,
            &mut disp_lengths,
            &mut has_sib,
        );
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let base = base_block[lane];
            let reg = reg_codes[row_slot];
            let modrm = (modes[lane] << 6) | ((reg & 7) << 3) | (base & 7);
            let disp_len = usize::from(disp_lengths[lane]);
            let disp_bytes = disp_block[lane].to_le_bytes();
            let mut instruction_buf = [0u8; 16];
            let mut pos = 0usize;
            if matches!(form, OrdinaryMemNarrowForm::Store16) {
                instruction_buf[pos] = 0x66;
                pos += 1;
            }
            let rex_byte = 0x40u8 | ((reg >> 3) << 2) | (base >> 3);
            if rex_byte != 0x40 || (matches!(form, OrdinaryMemNarrowForm::Store8) && reg >= 4) {
                instruction_buf[pos] = rex_byte;
                pos += 1;
            }
            match form {
                OrdinaryMemNarrowForm::Load8 => {
                    instruction_buf[pos] = 0x0f;
                    instruction_buf[pos + 1] = 0xb6;
                    pos += 2;
                }
                OrdinaryMemNarrowForm::Load16 => {
                    instruction_buf[pos] = 0x0f;
                    instruction_buf[pos + 1] = 0xb7;
                    pos += 2;
                }
                OrdinaryMemNarrowForm::Load32 => {
                    instruction_buf[pos] = 0x8b;
                    pos += 1;
                }
                OrdinaryMemNarrowForm::Store8 => {
                    instruction_buf[pos] = 0x88;
                    pos += 1;
                }
                OrdinaryMemNarrowForm::Store16 | OrdinaryMemNarrowForm::Store32 => {
                    instruction_buf[pos] = 0x89;
                    pos += 1;
                }
            }
            instruction_buf[pos] = modrm;
            pos += 1;
            if has_sib[lane] != 0 {
                instruction_buf[pos] = 0x24;
                pos += 1;
            }
            instruction_buf[pos..pos + 4].copy_from_slice(&disp_bytes);
            let byte_count = pos + disp_len;
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            // SAFETY: `out_bytes` has at least `cursor + 16 <= start + total * 9 + 16` reserved.
            unsafe {
                std::ptr::copy_nonoverlapping(instruction_buf.as_ptr(), out_ptr.add(cursor), 16);
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes `CompareI64Zero` (`test reg, reg`, 3 bytes each).
pub fn encode_compare_zero_batch(
    register_codes: &[u8],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = register_codes.len();
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 3 + 8);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut rex_block = [0u8; 16];
    let mut modrm_block = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut reg_block = [0u8; 16];
        reg_block[..active_lanes]
            .copy_from_slice(&register_codes[chunk_start..chunk_start + active_lanes]);
        compute_rr64_chunk16(&reg_block, &reg_block, &mut rex_block, &mut modrm_block);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let packed =
                u32::from(rex_block[lane]) | (0x85u32 << 8) | (u32::from(modrm_block[lane]) << 16);
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = 3;
            // SAFETY: `out_bytes` has at least `cursor + 4 <= start + total * 3 + 8` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u32>(), packed.to_le());
            }
            cursor += 3;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes `CompareI64` (`cmp left, right` = `39 /r` with `reg = right, rm = left`, 3 bytes each).
pub fn encode_compare_reg_batch(
    left_codes: &[u8],
    right_codes: &[u8],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = left_codes.len();
    debug_assert_eq!(right_codes.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 3 + 8);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut rex_block = [0u8; 16];
    let mut modrm_block = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut left_block = [0u8; 16];
        let mut right_block = [0u8; 16];
        left_block[..active_lanes]
            .copy_from_slice(&left_codes[chunk_start..chunk_start + active_lanes]);
        right_block[..active_lanes]
            .copy_from_slice(&right_codes[chunk_start..chunk_start + active_lanes]);
        compute_rr64_chunk16(&right_block, &left_block, &mut rex_block, &mut modrm_block);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let packed =
                u32::from(rex_block[lane]) | (0x39u32 << 8) | (u32::from(modrm_block[lane]) << 16);
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = 3;
            // SAFETY: `out_bytes` has at least `cursor + 4 <= start + total * 3 + 8` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u32>(), packed.to_le());
            }
            cursor += 3;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes `CompareI64Immediate` (`test r, r` for `0`, `cmp r, imm8`, or `cmp r, imm32`).
pub fn encode_compare_imm_batch(
    register_codes: &[u8],
    immediates: &[i32],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = register_codes.len();
    debug_assert_eq!(immediates.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 7 + 8);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut modes = [0u8; 16];
    let mut disp_lengths = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut imm_block = [0i32; 16];
        imm_block[..active_lanes]
            .copy_from_slice(&immediates[chunk_start..chunk_start + active_lanes]);
        // Reuses the 16-wide SIMD classifier: mode 0 == zero, mode 1 == fits i8, mode 2 == i32.
        classify_frame_displacements16(&imm_block, &mut modes, &mut disp_lengths);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let reg = register_codes[row_slot];
            let imm = imm_block[lane];
            let (word, byte_count): (u64, usize) = match modes[lane] {
                0 => {
                    let rex_byte = 0x48u8 | ((reg >> 3) << 2) | (reg >> 3);
                    let modrm = 0xc0u8 | ((reg & 7) << 3) | (reg & 7);
                    (
                        u64::from(rex_byte) | (0x85u64 << 8) | (u64::from(modrm) << 16),
                        3,
                    )
                }
                1 => {
                    let rex_byte = 0x48u8 | (reg >> 3);
                    let modrm = 0xf8u8 | (reg & 7);
                    (
                        u64::from(rex_byte)
                            | (0x83u64 << 8)
                            | (u64::from(modrm) << 16)
                            | (u64::from((imm as i8) as u8) << 24),
                        4,
                    )
                }
                _ => {
                    let rex_byte = 0x48u8 | (reg >> 3);
                    let modrm = 0xf8u8 | (reg & 7);
                    (
                        u64::from(rex_byte)
                            | (0x81u64 << 8)
                            | (u64::from(modrm) << 16)
                            | (u64::from(imm as u32) << 24),
                        7,
                    )
                }
            };
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = byte_count as u16;
            // SAFETY: `out_bytes` has at least `cursor + 8 <= start + total * 7 + 8` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u64>(), word.to_le());
            }
            cursor += byte_count;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes `ImageAddress` (`lea reg, [rip + 0]`, 7 bytes each).
pub fn encode_image_address_batch(
    register_codes: &[u8],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = register_codes.len();
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    out_bytes.reserve(total * 7 + 8);
    let mut cursor = out_bytes.len();
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut rex_block = [0u8; 16];
    let mut modrm_block = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut reg_block = [0u8; 16];
        let zero_block = [0u8; 16];
        reg_block[..active_lanes]
            .copy_from_slice(&register_codes[chunk_start..chunk_start + active_lanes]);
        compute_rr64_chunk16(&reg_block, &zero_block, &mut rex_block, &mut modrm_block);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let rex_byte = rex_block[lane];
            let modrm = (modrm_block[lane] & 0x38) | 0x05;
            let word = u64::from(rex_byte) | (0x8du64 << 8) | (u64::from(modrm) << 16);
            out_offsets[row_slot] = cursor as u32;
            out_lengths[row_slot] = 7;
            // SAFETY: `out_bytes` has at least `cursor + 8 <= start + total * 7 + 8` reserved.
            unsafe {
                std::ptr::write_unaligned(out_ptr.add(cursor).cast::<u64>(), word.to_le());
            }
            cursor += 7;
        }
        chunk_start += active_lanes;
    }
    // SAFETY: Bytes `0..cursor` are fully initialized.
    unsafe {
        out_bytes.set_len(cursor);
    }
}

/// Batch-encodes ordinary returns (`ret`, 1 byte `0xc3` each).
pub fn encode_return_batch(
    count: usize,
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    debug_assert_eq!(out_offsets.len(), count);
    debug_assert_eq!(out_lengths.len(), count);
    if count == 0 {
        return;
    }
    let base = out_bytes.len();
    out_bytes.resize(base + count, 0xc3);
    for lane in 0..count {
        out_offsets[lane] = (base + lane) as u32;
        out_lengths[lane] = 1;
    }
}

// Pre-baked constant 60-byte `CopyBytes` template; variable register bytes are
// stamped directly per lane from SIMD-computed arrays with zero heap allocation.
const COPY_BYTES_TEMPLATE: [u8; 60] = [
    0x40, 0xb8, 8, 0, 0, 0, // mov cursor32, 8 (0..6)
    0x48, 0x39, 0xc0, // cmp cursor, count (6..9)
    0x77, 21, // ja word_done (9..11)
    0x48, 0x8b, 0x44, 0x00, 0xf8, // mov scratch, [source + cursor - 8] (11..16)
    0x48, 0x89, 0x44, 0x00, 0xf8, // mov [destination + cursor - 8], scratch (16..21)
    0x48, 0x83, 0xc0, 8, // add cursor, 8 (21..25)
    0x72, 5, // jc word_done (25..27)
    0x48, 0x39, 0xc0, // cmp cursor, count (27..30)
    0x76, 0xeb, // jbe word_loop (30..32)
    0x48, 0x83, 0xe8, 8, // sub cursor, 8 (32..36)
    0x48, 0x39, 0xc0, // cmp cursor, count (36..39)
    0x73, 19, // jae done (39..41)
    0x48, 0x0f, 0xb6, 0x44, 0x00, 0, // movzx scratch, [source + cursor + 0] (41..47)
    0x40, 0x88, 0x44, 0x00, 0, // mov [destination + cursor + 0], scratch_b (47..52)
    0x48, 0xff, 0xc0, // inc cursor (52..55)
    0x48, 0x39, 0xc0, // cmp cursor, count (55..58)
    0x72, 0xed, // jb byte_loop (58..60)
];

// Pre-baked constant 94-byte `VectorCopyBytes` template.
const VECTOR_COPY_BYTES_TEMPLATE: [u8; 94] = [
    0x40, 0xb8, 32, 0, 0, 0, // mov cursor32, 32 (0..6)
    0x48, 0x39, 0xc0, // cmp cursor, count (6..9)
    0x77, 25, // ja vec_done (9..11)
    0xc4, 0xe1, 0x7e, 0x6f, 0x44, 0x00, 0xe0, // vmovdqu ymm0, [source + cursor - 32] (11..18)
    0xc4, 0xe1, 0x7e, 0x7f, 0x44, 0x00,
    0xe0, // vmovdqu [destination + cursor - 32], ymm0 (18..25)
    0x48, 0x83, 0xc0, 32, // add cursor, 32 (25..29)
    0x72, 5, // jc vec_done (29..31)
    0x48, 0x39, 0xc0, // cmp cursor, count (31..34)
    0x76, 0xe7, // jbe vec_loop (34..36)
    0x48, 0x83, 0xe8, 24, // sub cursor, 24 (36..40)
    0x48, 0x39, 0xc0, // cmp cursor, count (40..43)
    0x77, 21, // ja word_done (43..45)
    0x48, 0x8b, 0x44, 0x00, 0xf8, // mov scratch, [source + cursor - 8] (45..50)
    0x48, 0x89, 0x44, 0x00, 0xf8, // mov [destination + cursor - 8], scratch (50..55)
    0x48, 0x83, 0xc0, 8, // add cursor, 8 (55..59)
    0x72, 5, // jc word_done (59..61)
    0x48, 0x39, 0xc0, // cmp cursor, count (61..64)
    0x76, 0xeb, // jbe word_loop (64..66)
    0x48, 0x83, 0xe8, 8, // sub cursor, 8 (66..70)
    0x48, 0x39, 0xc0, // cmp cursor, count (70..73)
    0x73, 19, // jae done (73..75)
    0x48, 0x0f, 0xb6, 0x44, 0x00, 0, // movzx scratch, [source + cursor + 0] (75..81)
    0x40, 0x88, 0x44, 0x00, 0, // mov [destination + cursor + 0], scratch_b (81..86)
    0x48, 0xff, 0xc0, // inc cursor (86..89)
    0x48, 0x39, 0xc0, // cmp cursor, count (89..92)
    0x72, 0xed, // jb byte_loop (92..94)
];

/// Batch-encodes `CopyBytes` (60B) or `VectorCopyBytes` (94B) straight into
/// `out_bytes` using SIMD-computed register patch bytes and constant templates.
#[allow(clippy::too_many_arguments)]
pub fn encode_copy_bytes_batch(
    is_vector: bool,
    source_codes: &[u8],
    destination_codes: &[u8],
    count_codes: &[u8],
    cursor_codes: &[u8],
    scratch_codes: &[u8],
    out_bytes: &mut Vec<u8>,
    out_offsets: &mut [u32],
    out_lengths: &mut [u16],
) {
    let total = source_codes.len();
    debug_assert_eq!(destination_codes.len(), total);
    debug_assert_eq!(count_codes.len(), total);
    debug_assert_eq!(cursor_codes.len(), total);
    debug_assert_eq!(scratch_codes.len(), total);
    debug_assert_eq!(out_offsets.len(), total);
    debug_assert_eq!(out_lengths.len(), total);
    if total == 0 {
        return;
    }
    let stride = if is_vector { 94usize } else { 60usize };
    let base = out_bytes.len();
    out_bytes.reserve(total * stride);
    let out_ptr = out_bytes.as_mut_ptr();
    let mut chunk_start = 0usize;
    let mut cmp_rex = [0u8; 16];
    let mut cmp_modrm = [0u8; 16];

    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(16);
        let mut count_block = [0u8; 16];
        let mut cursor_block = [0u8; 16];
        count_block[..active_lanes]
            .copy_from_slice(&count_codes[chunk_start..chunk_start + active_lanes]);
        cursor_block[..active_lanes]
            .copy_from_slice(&cursor_codes[chunk_start..chunk_start + active_lanes]);
        compute_rr64_chunk16(&count_block, &cursor_block, &mut cmp_rex, &mut cmp_modrm);
        for lane in 0..active_lanes {
            let row_slot = chunk_start + lane;
            let source = source_codes[row_slot];
            let destination = destination_codes[row_slot];
            let cursor_reg = cursor_block[lane];
            let scratch = scratch_codes[row_slot];
            let cursor_hi = cursor_reg >> 3;
            let cursor_lo = cursor_reg & 7;
            let scratch_hi = scratch >> 3;
            let scratch_lo = scratch & 7;
            let src_sib = (cursor_lo << 3) | (source & 7);
            let dst_sib = (cursor_lo << 3) | (destination & 7);
            let rex_cursor64 = 0x48 | cursor_hi;
            let rex_cursor32 = 0x40 | cursor_hi;
            let rex_src = 0x48 | (scratch_hi << 2) | (cursor_hi << 1) | (source >> 3);
            let rex_dst = 0x48 | (scratch_hi << 2) | (cursor_hi << 1) | (destination >> 3);
            let rex_dst_byte = 0x40 | (scratch_hi << 2) | (cursor_hi << 1) | (destination >> 3);
            let modrm_scratch_sib = 0x44 | (scratch_lo << 3);
            let modrm_cursor_add = 0xc0 | cursor_lo;
            let modrm_cursor_sub = 0xe8 | cursor_lo;
            let c_rex = cmp_rex[lane];
            let c_modrm = cmp_modrm[lane];
            let offset = base + row_slot * stride;
            out_offsets[row_slot] = offset as u32;
            out_lengths[row_slot] = stride as u16;
            if is_vector {
                let mut block = VECTOR_COPY_BYTES_TEMPLATE;
                let src_vex1 = 0x81 | (u8::from(cursor_hi == 0) << 6) | (u8::from(source < 8) << 5);
                let dst_vex1 =
                    0x81 | (u8::from(cursor_hi == 0) << 6) | (u8::from(destination < 8) << 5);
                block[0] = rex_cursor32;
                block[1] = 0xb8 | cursor_lo;
                block[6] = c_rex;
                block[8] = c_modrm;
                block[12] = src_vex1;
                block[16] = src_sib;
                block[19] = dst_vex1;
                block[23] = dst_sib;
                block[25] = rex_cursor64;
                block[27] = modrm_cursor_add;
                block[31] = c_rex;
                block[33] = c_modrm;
                block[36] = rex_cursor64;
                block[38] = modrm_cursor_sub;
                block[40] = c_rex;
                block[42] = c_modrm;
                block[45] = rex_src;
                block[47] = modrm_scratch_sib;
                block[48] = src_sib;
                block[50] = rex_dst;
                block[52] = modrm_scratch_sib;
                block[53] = dst_sib;
                block[55] = rex_cursor64;
                block[57] = modrm_cursor_add;
                block[61] = c_rex;
                block[63] = c_modrm;
                block[66] = rex_cursor64;
                block[68] = modrm_cursor_sub;
                block[70] = c_rex;
                block[72] = c_modrm;
                block[75] = rex_src;
                block[78] = modrm_scratch_sib;
                block[79] = src_sib;
                block[81] = rex_dst_byte;
                block[83] = modrm_scratch_sib;
                block[84] = dst_sib;
                block[86] = rex_cursor64;
                block[88] = modrm_cursor_add;
                block[89] = c_rex;
                block[91] = c_modrm;
                // SAFETY: `out_bytes` has `base + total * 94` capacity reserved.
                unsafe {
                    std::ptr::copy_nonoverlapping(block.as_ptr(), out_ptr.add(offset), 94);
                }
            } else {
                let mut block = COPY_BYTES_TEMPLATE;
                block[0] = rex_cursor32;
                block[1] = 0xb8 | cursor_lo;
                block[6] = c_rex;
                block[8] = c_modrm;
                block[11] = rex_src;
                block[13] = modrm_scratch_sib;
                block[14] = src_sib;
                block[16] = rex_dst;
                block[18] = modrm_scratch_sib;
                block[19] = dst_sib;
                block[21] = rex_cursor64;
                block[23] = modrm_cursor_add;
                block[27] = c_rex;
                block[29] = c_modrm;
                block[32] = rex_cursor64;
                block[34] = modrm_cursor_sub;
                block[36] = c_rex;
                block[38] = c_modrm;
                block[41] = rex_src;
                block[44] = modrm_scratch_sib;
                block[45] = src_sib;
                block[47] = rex_dst_byte;
                block[49] = modrm_scratch_sib;
                block[50] = dst_sib;
                block[52] = rex_cursor64;
                block[54] = modrm_cursor_add;
                block[55] = c_rex;
                block[57] = c_modrm;
                // SAFETY: `out_bytes` has `base + total * 60` capacity reserved.
                unsafe {
                    std::ptr::copy_nonoverlapping(block.as_ptr(), out_ptr.add(offset), 60);
                }
            }
        }
        chunk_start += active_lanes;
    }
    // SAFETY: All `total * stride` bytes were written starting at `base`.
    unsafe {
        out_bytes.set_len(base + total * stride);
    }
}

// --- x86-64 SIMD implementations (AVX-512 / AVX2 / SSE2) ---

#[cfg(target_arch = "x86_64")]
mod x86_64_kernels {
    use std::arch::x86_64::*;

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn validate_sizes_avx512(
        actual: &[u16],
        min: &[u16],
        max: &[u16],
    ) -> Option<usize> {
        let total = actual.len();
        let mut index = 0usize;
        while index < total {
            let active = (total - index).min(16);
            let (actual_vec, min_vec, max_vec) = if active == 16 {
                unsafe {
                    (
                        _mm256_loadu_si256(actual.as_ptr().add(index).cast()),
                        _mm256_loadu_si256(min.as_ptr().add(index).cast()),
                        _mm256_loadu_si256(max.as_ptr().add(index).cast()),
                    )
                }
            } else {
                let mut act_pad = [0u16; 16];
                let mut min_pad = [0u16; 16];
                let mut max_pad = [0u16; 16];
                act_pad[..active].copy_from_slice(&actual[index..index + active]);
                min_pad[..active].copy_from_slice(&min[index..index + active]);
                max_pad[..active].copy_from_slice(&max[index..index + active]);
                unsafe {
                    (
                        _mm256_loadu_si256(act_pad.as_ptr().cast()),
                        _mm256_loadu_si256(min_pad.as_ptr().cast()),
                        _mm256_loadu_si256(max_pad.as_ptr().cast()),
                    )
                }
            };
            let too_small = _mm256_cmpgt_epu16_mask(min_vec, actual_vec);
            let too_large = _mm256_cmpgt_epu16_mask(actual_vec, max_vec);
            let mismatch = too_small | too_large;
            if mismatch != 0 {
                return Some(index + mismatch.trailing_zeros() as usize);
            }
            index += active;
        }
        None
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn validate_sizes_avx2(
        actual: &[u16],
        min: &[u16],
        max: &[u16],
    ) -> Option<usize> {
        let total = actual.len();
        let bias = _mm256_set1_epi16(i16::MIN);
        let mut index = 0usize;
        while index < total {
            let active = (total - index).min(16);
            let (actual_vec, min_vec, max_vec) = if active == 16 {
                unsafe {
                    (
                        _mm256_loadu_si256(actual.as_ptr().add(index).cast()),
                        _mm256_loadu_si256(min.as_ptr().add(index).cast()),
                        _mm256_loadu_si256(max.as_ptr().add(index).cast()),
                    )
                }
            } else {
                let mut act_pad = [0u16; 16];
                let mut min_pad = [0u16; 16];
                let mut max_pad = [0u16; 16];
                act_pad[..active].copy_from_slice(&actual[index..index + active]);
                min_pad[..active].copy_from_slice(&min[index..index + active]);
                max_pad[..active].copy_from_slice(&max[index..index + active]);
                unsafe {
                    (
                        _mm256_loadu_si256(act_pad.as_ptr().cast()),
                        _mm256_loadu_si256(min_pad.as_ptr().cast()),
                        _mm256_loadu_si256(max_pad.as_ptr().cast()),
                    )
                }
            };
            let act_signed = _mm256_xor_si256(actual_vec, bias);
            let min_signed = _mm256_xor_si256(min_vec, bias);
            let max_signed = _mm256_xor_si256(max_vec, bias);
            let mismatch = _mm256_or_si256(
                _mm256_cmpgt_epi16(min_signed, act_signed),
                _mm256_cmpgt_epi16(act_signed, max_signed),
            );
            let byte_mask = _mm256_movemask_epi8(mismatch) as u32;
            if byte_mask != 0 {
                return Some(index + (byte_mask.trailing_zeros() as usize) / 2);
            }
            index += active;
        }
        None
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn validate_sizes_sse2(
        actual: &[u16],
        min: &[u16],
        max: &[u16],
    ) -> Option<usize> {
        let total = actual.len();
        let bias = _mm_set1_epi16(i16::MIN);
        let mut index = 0usize;
        while index < total {
            let active = (total - index).min(8);
            let (actual_vec, min_vec, max_vec) = if active == 8 {
                unsafe {
                    (
                        _mm_loadu_si128(actual.as_ptr().add(index).cast()),
                        _mm_loadu_si128(min.as_ptr().add(index).cast()),
                        _mm_loadu_si128(max.as_ptr().add(index).cast()),
                    )
                }
            } else {
                let mut act_pad = [0u16; 8];
                let mut min_pad = [0u16; 8];
                let mut max_pad = [0u16; 8];
                act_pad[..active].copy_from_slice(&actual[index..index + active]);
                min_pad[..active].copy_from_slice(&min[index..index + active]);
                max_pad[..active].copy_from_slice(&max[index..index + active]);
                unsafe {
                    (
                        _mm_loadu_si128(act_pad.as_ptr().cast()),
                        _mm_loadu_si128(min_pad.as_ptr().cast()),
                        _mm_loadu_si128(max_pad.as_ptr().cast()),
                    )
                }
            };
            let act_signed = _mm_xor_si128(actual_vec, bias);
            let min_signed = _mm_xor_si128(min_vec, bias);
            let max_signed = _mm_xor_si128(max_vec, bias);
            let mismatch = _mm_or_si128(
                _mm_cmpgt_epi16(min_signed, act_signed),
                _mm_cmpgt_epi16(act_signed, max_signed),
            );
            let byte_mask = _mm_movemask_epi8(mismatch) as u32;
            if byte_mask != 0 {
                return Some(index + (byte_mask.trailing_zeros() as usize) / 2);
            }
            index += active;
        }
        None
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn copy_i64_chunk16_sse2(
        source_block: &[u8; 16],
        destination_block: &[u8; 16],
        out_rex: &mut [u8; 16],
        out_modrm: &mut [u8; 16],
        out_lengths: &mut [u8; 16],
    ) {
        let src = unsafe { _mm_loadu_si128(source_block.as_ptr().cast()) };
        let dst = unsafe { _mm_loadu_si128(destination_block.as_ptr().cast()) };
        let mask_low3 = _mm_set1_epi8(7);
        let mask_hi1 = _mm_set1_epi8(1);
        let src_hi = _mm_and_si128(_mm_srli_epi16::<3>(src), mask_hi1);
        let dst_hi = _mm_and_si128(_mm_srli_epi16::<3>(dst), mask_hi1);
        let rex = _mm_or_si128(
            _mm_set1_epi8(0x48),
            _mm_or_si128(_mm_slli_epi16::<2>(src_hi), dst_hi),
        );
        let src_lo = _mm_and_si128(src, mask_low3);
        let dst_lo = _mm_and_si128(dst, mask_low3);
        let modrm = _mm_or_si128(
            _mm_set1_epi8(0xc0u8 as i8),
            _mm_or_si128(_mm_slli_epi16::<3>(src_lo), dst_lo),
        );
        let same = _mm_cmpeq_epi8(src, dst);
        let lengths = _mm_andnot_si128(same, _mm_set1_epi8(3));
        unsafe {
            _mm_storeu_si128(out_rex.as_mut_ptr().cast(), rex);
            _mm_storeu_si128(out_modrm.as_mut_ptr().cast(), modrm);
            _mm_storeu_si128(out_lengths.as_mut_ptr().cast(), lengths);
        }
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn rr64_chunk16_sse2(
        reg_block: &[u8; 16],
        rm_block: &[u8; 16],
        out_rex: &mut [u8; 16],
        out_modrm: &mut [u8; 16],
    ) {
        let reg = unsafe { _mm_loadu_si128(reg_block.as_ptr().cast()) };
        let rm = unsafe { _mm_loadu_si128(rm_block.as_ptr().cast()) };
        let mask_low3 = _mm_set1_epi8(7);
        let mask_hi1 = _mm_set1_epi8(1);
        let reg_hi = _mm_and_si128(_mm_srli_epi16::<3>(reg), mask_hi1);
        let rm_hi = _mm_and_si128(_mm_srli_epi16::<3>(rm), mask_hi1);
        let rex = _mm_or_si128(
            _mm_set1_epi8(0x48),
            _mm_or_si128(_mm_slli_epi16::<2>(reg_hi), rm_hi),
        );
        let reg_lo = _mm_and_si128(reg, mask_low3);
        let rm_lo = _mm_and_si128(rm, mask_low3);
        let modrm = _mm_or_si128(
            _mm_set1_epi8(0xc0u8 as i8),
            _mm_or_si128(_mm_slli_epi16::<3>(reg_lo), rm_lo),
        );
        unsafe {
            _mm_storeu_si128(out_rex.as_mut_ptr().cast(), rex);
            _mm_storeu_si128(out_modrm.as_mut_ptr().cast(), modrm);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn pack_frame64_chunk16_avx512(
        opcode: u8,
        register_block: &[u8; 16],
        disp_block: &[i32; 16],
        out_headers: &mut [u32; 16],
        out_lengths: &mut [u8; 16],
    ) {
        let disp = unsafe { _mm512_loadu_si512(disp_block.as_ptr().cast()) };
        let reg_bytes = unsafe { _mm_loadu_si128(register_block.as_ptr().cast()) };
        let reg = _mm512_cvtepu8_epi32(reg_bytes);

        let zero = _mm512_setzero_si512();
        let is_zero = _mm512_cmpeq_epi32_mask(disp, zero);
        let sext8 = _mm512_srai_epi32::<24>(_mm512_slli_epi32::<24>(disp));
        let is_disp8 = _mm512_cmpeq_epi32_mask(disp, sext8) & !is_zero;

        let mode_after_zero =
            _mm512_mask_mov_epi32(_mm512_set1_epi32(2), is_disp8, _mm512_set1_epi32(1));
        let mode = _mm512_mask_mov_epi32(mode_after_zero, is_zero, zero);

        let len_after_zero =
            _mm512_mask_mov_epi32(_mm512_set1_epi32(8), is_disp8, _mm512_set1_epi32(5));
        let len32 = _mm512_mask_mov_epi32(len_after_zero, is_zero, _mm512_set1_epi32(4));

        let rex_r = _mm512_slli_epi32::<2>(_mm512_srli_epi32::<3>(reg));
        let rex = _mm512_or_si512(_mm512_set1_epi32(0x48), rex_r);
        let reg_low = _mm512_and_si512(reg, _mm512_set1_epi32(7));
        let modrm = _mm512_or_si512(
            _mm512_or_si512(
                _mm512_slli_epi32::<6>(mode),
                _mm512_slli_epi32::<3>(reg_low),
            ),
            _mm512_set1_epi32(4),
        );
        let fixed_op_sib = _mm512_set1_epi32(((opcode as u32) << 8 | (0x24u32 << 24)) as i32);
        let header = _mm512_or_si512(
            _mm512_or_si512(rex, fixed_op_sib),
            _mm512_slli_epi32::<16>(modrm),
        );

        unsafe {
            _mm512_storeu_si512(out_headers.as_mut_ptr().cast(), header);
            _mm_storeu_si128(out_lengths.as_mut_ptr().cast(), _mm512_cvtepi32_epi8(len32));
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn pack_frame64_chunk16_avx2(
        opcode: u8,
        register_block: &[u8; 16],
        disp_block: &[i32; 16],
        out_headers: &mut [u32; 16],
        out_lengths: &mut [u8; 16],
    ) {
        let zero = _mm256_setzero_si256();
        let fixed_op_sib = _mm256_set1_epi32(((opcode as u32) << 8 | (0x24u32 << 24)) as i32);
        let rex_base = _mm256_set1_epi32(0x48);
        let seven = _mm256_set1_epi32(7);
        let four = _mm256_set1_epi32(4);
        let one = _mm256_set1_epi32(1);
        let two = _mm256_set1_epi32(2);
        let five = _mm256_set1_epi32(5);
        let eight = _mm256_set1_epi32(8);

        for half in 0..2 {
            let offset = half * 8;
            let disp = unsafe { _mm256_loadu_si256(disp_block.as_ptr().add(offset).cast()) };
            let reg_low8 = unsafe { _mm_loadl_epi64(register_block.as_ptr().add(offset).cast()) };
            let reg = _mm256_cvtepu8_epi32(reg_low8);

            let is_zero = _mm256_cmpeq_epi32(disp, zero);
            let sext8 = _mm256_srai_epi32::<24>(_mm256_slli_epi32::<24>(disp));
            let is_disp8 = _mm256_andnot_si256(is_zero, _mm256_cmpeq_epi32(disp, sext8));

            let mode = _mm256_blendv_epi8(_mm256_blendv_epi8(two, one, is_disp8), zero, is_zero);
            let len32 =
                _mm256_blendv_epi8(_mm256_blendv_epi8(eight, five, is_disp8), four, is_zero);
            let rex = _mm256_or_si256(
                rex_base,
                _mm256_slli_epi32::<2>(_mm256_srli_epi32::<3>(reg)),
            );
            let reg_lo = _mm256_and_si256(reg, seven);
            let modrm = _mm256_or_si256(
                _mm256_or_si256(_mm256_slli_epi32::<6>(mode), _mm256_slli_epi32::<3>(reg_lo)),
                four,
            );
            let header = _mm256_or_si256(
                _mm256_or_si256(rex, fixed_op_sib),
                _mm256_slli_epi32::<16>(modrm),
            );
            let mut len_lanes = [0i32; 8];
            unsafe {
                _mm256_storeu_si256(out_headers.as_mut_ptr().add(offset).cast(), header);
                _mm256_storeu_si256(len_lanes.as_mut_ptr().cast(), len32);
            }
            for lane in 0..8 {
                out_lengths[offset + lane] = len_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn pack_frame64_chunk16_sse2(
        opcode: u8,
        register_block: &[u8; 16],
        disp_block: &[i32; 16],
        out_headers: &mut [u32; 16],
        out_lengths: &mut [u8; 16],
    ) {
        let zero = _mm_setzero_si128();
        let fixed_op_sib = _mm_set1_epi32(((opcode as u32) << 8 | (0x24u32 << 24)) as i32);
        let rex_base = _mm_set1_epi32(0x48);
        let seven = _mm_set1_epi32(7);
        let four = _mm_set1_epi32(4);
        let one = _mm_set1_epi32(1);
        let two = _mm_set1_epi32(2);
        let five = _mm_set1_epi32(5);
        let eight = _mm_set1_epi32(8);

        for quarter in 0..4 {
            let offset = quarter * 4;
            let disp = unsafe { _mm_loadu_si128(disp_block.as_ptr().add(offset).cast()) };
            let reg = _mm_set_epi32(
                i32::from(register_block[offset + 3]),
                i32::from(register_block[offset + 2]),
                i32::from(register_block[offset + 1]),
                i32::from(register_block[offset]),
            );
            let is_zero = _mm_cmpeq_epi32(disp, zero);
            let sext8 = _mm_srai_epi32::<24>(_mm_slli_epi32::<24>(disp));
            let is_disp8 = _mm_andnot_si128(is_zero, _mm_cmpeq_epi32(disp, sext8));
            let is_disp32 = _mm_andnot_si128(_mm_or_si128(is_zero, is_disp8), _mm_set1_epi32(-1));

            let mode = _mm_or_si128(_mm_and_si128(is_disp8, one), _mm_and_si128(is_disp32, two));
            let len32 = _mm_or_si128(
                _mm_or_si128(_mm_and_si128(is_zero, four), _mm_and_si128(is_disp8, five)),
                _mm_and_si128(is_disp32, eight),
            );
            let rex = _mm_or_si128(rex_base, _mm_slli_epi32::<2>(_mm_srli_epi32::<3>(reg)));
            let reg_lo = _mm_and_si128(reg, seven);
            let modrm = _mm_or_si128(
                _mm_or_si128(_mm_slli_epi32::<6>(mode), _mm_slli_epi32::<3>(reg_lo)),
                four,
            );
            let header = _mm_or_si128(_mm_or_si128(rex, fixed_op_sib), _mm_slli_epi32::<16>(modrm));
            let mut len_lanes = [0i32; 4];
            unsafe {
                _mm_storeu_si128(out_headers.as_mut_ptr().add(offset).cast(), header);
                _mm_storeu_si128(len_lanes.as_mut_ptr().cast(), len32);
            }
            for lane in 0..4 {
                out_lengths[offset + lane] = len_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn classify_frame_disp16_avx512(
        disp_block: &[i32; 16],
        out_modes: &mut [u8; 16],
        out_disp_lengths: &mut [u8; 16],
    ) {
        let disp = unsafe { _mm512_loadu_si512(disp_block.as_ptr().cast()) };
        let zero = _mm512_setzero_si512();
        let is_zero = _mm512_cmpeq_epi32_mask(disp, zero);
        let sext8 = _mm512_srai_epi32::<24>(_mm512_slli_epi32::<24>(disp));
        let is_disp8 = _mm512_cmpeq_epi32_mask(disp, sext8) & !is_zero;

        let mode = _mm512_mask_mov_epi32(
            _mm512_mask_mov_epi32(_mm512_set1_epi32(2), is_disp8, _mm512_set1_epi32(1)),
            is_zero,
            zero,
        );
        let disp_len = _mm512_mask_mov_epi32(
            _mm512_mask_mov_epi32(_mm512_set1_epi32(4), is_disp8, _mm512_set1_epi32(1)),
            is_zero,
            zero,
        );
        unsafe {
            _mm_storeu_si128(out_modes.as_mut_ptr().cast(), _mm512_cvtepi32_epi8(mode));
            _mm_storeu_si128(
                out_disp_lengths.as_mut_ptr().cast(),
                _mm512_cvtepi32_epi8(disp_len),
            );
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn classify_frame_disp16_avx2(
        disp_block: &[i32; 16],
        out_modes: &mut [u8; 16],
        out_disp_lengths: &mut [u8; 16],
    ) {
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi32(1);
        let two = _mm256_set1_epi32(2);
        let four = _mm256_set1_epi32(4);
        for half in 0..2 {
            let offset = half * 8;
            let disp = unsafe { _mm256_loadu_si256(disp_block.as_ptr().add(offset).cast()) };
            let is_zero = _mm256_cmpeq_epi32(disp, zero);
            let sext8 = _mm256_srai_epi32::<24>(_mm256_slli_epi32::<24>(disp));
            let is_disp8 = _mm256_andnot_si256(is_zero, _mm256_cmpeq_epi32(disp, sext8));
            let mode = _mm256_blendv_epi8(_mm256_blendv_epi8(two, one, is_disp8), zero, is_zero);
            let disp_len =
                _mm256_blendv_epi8(_mm256_blendv_epi8(four, one, is_disp8), zero, is_zero);
            let mut mode_lanes = [0i32; 8];
            let mut len_lanes = [0i32; 8];
            unsafe {
                _mm256_storeu_si256(mode_lanes.as_mut_ptr().cast(), mode);
                _mm256_storeu_si256(len_lanes.as_mut_ptr().cast(), disp_len);
            }
            for lane in 0..8 {
                out_modes[offset + lane] = mode_lanes[lane] as u8;
                out_disp_lengths[offset + lane] = len_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn classify_frame_disp16_sse2(
        disp_block: &[i32; 16],
        out_modes: &mut [u8; 16],
        out_disp_lengths: &mut [u8; 16],
    ) {
        let zero = _mm_setzero_si128();
        let one = _mm_set1_epi32(1);
        let two = _mm_set1_epi32(2);
        let four = _mm_set1_epi32(4);
        let all_ones = _mm_set1_epi32(-1);
        for quarter in 0..4 {
            let offset = quarter * 4;
            let disp = unsafe { _mm_loadu_si128(disp_block.as_ptr().add(offset).cast()) };
            let is_zero = _mm_cmpeq_epi32(disp, zero);
            let sext8 = _mm_srai_epi32::<24>(_mm_slli_epi32::<24>(disp));
            let is_disp8 = _mm_andnot_si128(is_zero, _mm_cmpeq_epi32(disp, sext8));
            let is_disp32 = _mm_andnot_si128(_mm_or_si128(is_zero, is_disp8), all_ones);
            let mode = _mm_or_si128(_mm_and_si128(is_disp8, one), _mm_and_si128(is_disp32, two));
            let disp_len =
                _mm_or_si128(_mm_and_si128(is_disp8, one), _mm_and_si128(is_disp32, four));
            let mut mode_lanes = [0i32; 4];
            let mut len_lanes = [0i32; 4];
            unsafe {
                _mm_storeu_si128(mode_lanes.as_mut_ptr().cast(), mode);
                _mm_storeu_si128(len_lanes.as_mut_ptr().cast(), disp_len);
            }
            for lane in 0..4 {
                out_modes[offset + lane] = mode_lanes[lane] as u8;
                out_disp_lengths[offset + lane] = len_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn classify_ptr_disp16_avx512(
        base_block: &[u8; 16],
        disp_block: &[i32; 16],
        out_modes: &mut [u8; 16],
        out_disp_lengths: &mut [u8; 16],
        out_has_sib: &mut [u8; 16],
    ) {
        let disp = unsafe { _mm512_loadu_si512(disp_block.as_ptr().cast()) };
        let base_bytes = unsafe { _mm_loadu_si128(base_block.as_ptr().cast()) };
        let base_low = _mm512_and_si512(_mm512_cvtepu8_epi32(base_bytes), _mm512_set1_epi32(7));
        let zero = _mm512_setzero_si512();
        let base_is_5 = _mm512_cmpeq_epi32_mask(base_low, _mm512_set1_epi32(5));
        let base_is_4 = _mm512_cmpeq_epi32_mask(base_low, _mm512_set1_epi32(4));
        let is_mode0 = _mm512_cmpeq_epi32_mask(disp, zero) & !base_is_5;
        let sext8 = _mm512_srai_epi32::<24>(_mm512_slli_epi32::<24>(disp));
        let is_disp8 = _mm512_cmpeq_epi32_mask(disp, sext8) & !is_mode0;

        let mode = _mm512_mask_mov_epi32(
            _mm512_mask_mov_epi32(_mm512_set1_epi32(2), is_disp8, _mm512_set1_epi32(1)),
            is_mode0,
            zero,
        );
        let disp_len = _mm512_mask_mov_epi32(
            _mm512_mask_mov_epi32(_mm512_set1_epi32(4), is_disp8, _mm512_set1_epi32(1)),
            is_mode0,
            zero,
        );
        let sib = _mm512_mask_mov_epi32(zero, base_is_4, _mm512_set1_epi32(1));
        unsafe {
            _mm_storeu_si128(out_modes.as_mut_ptr().cast(), _mm512_cvtepi32_epi8(mode));
            _mm_storeu_si128(
                out_disp_lengths.as_mut_ptr().cast(),
                _mm512_cvtepi32_epi8(disp_len),
            );
            _mm_storeu_si128(out_has_sib.as_mut_ptr().cast(), _mm512_cvtepi32_epi8(sib));
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn classify_ptr_disp16_avx2(
        base_block: &[u8; 16],
        disp_block: &[i32; 16],
        out_modes: &mut [u8; 16],
        out_disp_lengths: &mut [u8; 16],
        out_has_sib: &mut [u8; 16],
    ) {
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi32(1);
        let two = _mm256_set1_epi32(2);
        let four = _mm256_set1_epi32(4);
        let five = _mm256_set1_epi32(5);
        let seven = _mm256_set1_epi32(7);
        for half in 0..2 {
            let offset = half * 8;
            let disp = unsafe { _mm256_loadu_si256(disp_block.as_ptr().add(offset).cast()) };
            let base_low8 = unsafe { _mm_loadl_epi64(base_block.as_ptr().add(offset).cast()) };
            let base_low = _mm256_and_si256(_mm256_cvtepu8_epi32(base_low8), seven);
            let base_is_5 = _mm256_cmpeq_epi32(base_low, five);
            let base_is_4 = _mm256_cmpeq_epi32(base_low, four);
            let is_mode0 = _mm256_andnot_si256(base_is_5, _mm256_cmpeq_epi32(disp, zero));
            let sext8 = _mm256_srai_epi32::<24>(_mm256_slli_epi32::<24>(disp));
            let is_disp8 = _mm256_andnot_si256(is_mode0, _mm256_cmpeq_epi32(disp, sext8));

            let mode = _mm256_blendv_epi8(_mm256_blendv_epi8(two, one, is_disp8), zero, is_mode0);
            let disp_len =
                _mm256_blendv_epi8(_mm256_blendv_epi8(four, one, is_disp8), zero, is_mode0);
            let sib = _mm256_and_si256(base_is_4, one);
            let mut mode_lanes = [0i32; 8];
            let mut len_lanes = [0i32; 8];
            let mut sib_lanes = [0i32; 8];
            unsafe {
                _mm256_storeu_si256(mode_lanes.as_mut_ptr().cast(), mode);
                _mm256_storeu_si256(len_lanes.as_mut_ptr().cast(), disp_len);
                _mm256_storeu_si256(sib_lanes.as_mut_ptr().cast(), sib);
            }
            for lane in 0..8 {
                out_modes[offset + lane] = mode_lanes[lane] as u8;
                out_disp_lengths[offset + lane] = len_lanes[lane] as u8;
                out_has_sib[offset + lane] = sib_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn classify_ptr_disp16_sse2(
        base_block: &[u8; 16],
        disp_block: &[i32; 16],
        out_modes: &mut [u8; 16],
        out_disp_lengths: &mut [u8; 16],
        out_has_sib: &mut [u8; 16],
    ) {
        let zero = _mm_setzero_si128();
        let one = _mm_set1_epi32(1);
        let two = _mm_set1_epi32(2);
        let four = _mm_set1_epi32(4);
        let five = _mm_set1_epi32(5);
        let all_ones = _mm_set1_epi32(-1);
        for quarter in 0..4 {
            let offset = quarter * 4;
            let disp = unsafe { _mm_loadu_si128(disp_block.as_ptr().add(offset).cast()) };
            let base_low = _mm_set_epi32(
                i32::from(base_block[offset + 3] & 7),
                i32::from(base_block[offset + 2] & 7),
                i32::from(base_block[offset + 1] & 7),
                i32::from(base_block[offset] & 7),
            );
            let base_is_5 = _mm_cmpeq_epi32(base_low, five);
            let base_is_4 = _mm_cmpeq_epi32(base_low, four);
            let is_mode0 = _mm_andnot_si128(base_is_5, _mm_cmpeq_epi32(disp, zero));
            let sext8 = _mm_srai_epi32::<24>(_mm_slli_epi32::<24>(disp));
            let is_disp8 = _mm_andnot_si128(is_mode0, _mm_cmpeq_epi32(disp, sext8));
            let is_disp32 = _mm_andnot_si128(_mm_or_si128(is_mode0, is_disp8), all_ones);

            let mode = _mm_or_si128(_mm_and_si128(is_disp8, one), _mm_and_si128(is_disp32, two));
            let disp_len =
                _mm_or_si128(_mm_and_si128(is_disp8, one), _mm_and_si128(is_disp32, four));
            let sib = _mm_and_si128(base_is_4, one);
            let mut mode_lanes = [0i32; 4];
            let mut len_lanes = [0i32; 4];
            let mut sib_lanes = [0i32; 4];
            unsafe {
                _mm_storeu_si128(mode_lanes.as_mut_ptr().cast(), mode);
                _mm_storeu_si128(len_lanes.as_mut_ptr().cast(), disp_len);
                _mm_storeu_si128(sib_lanes.as_mut_ptr().cast(), sib);
            }
            for lane in 0..4 {
                out_modes[offset + lane] = mode_lanes[lane] as u8;
                out_disp_lengths[offset + lane] = len_lanes[lane] as u8;
                out_has_sib[offset + lane] = sib_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn classify_imm64_chunk16_avx512(
        imm_block: &[u64; 16],
        out_classes: &mut [u8; 16],
    ) {
        let zero = _mm512_setzero_si512();
        let neg32_top = _mm512_set1_epi64(0x1_ffff_ffffu64 as i64);
        for half in 0..2 {
            let offset = half * 8;
            let values = unsafe { _mm512_loadu_si512(imm_block.as_ptr().add(offset).cast()) };
            let hi32 = _mm512_srli_epi64::<32>(values);
            let hi33 = _mm512_srli_epi64::<31>(values);
            let is_u32 = _mm512_cmpeq_epi64_mask(hi32, zero);
            let is_sext32 = _mm512_cmpeq_epi64_mask(hi33, neg32_top) & !is_u32;
            let mut lane_index = 0usize;
            while lane_index < 8 {
                let bit = 1u8 << lane_index;
                out_classes[offset + lane_index] = if (is_u32 & bit) != 0 {
                    0
                } else if (is_sext32 & bit) != 0 {
                    1
                } else {
                    2
                };
                lane_index += 1;
            }
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn classify_imm64_chunk16_avx2(
        imm_block: &[u64; 16],
        out_classes: &mut [u8; 16],
    ) {
        let zero = _mm256_setzero_si256();
        let neg32_top = _mm256_set1_epi64x(0x1_ffff_ffffu64 as i64);
        for quarter in 0..4 {
            let offset = quarter * 4;
            let values = unsafe { _mm256_loadu_si256(imm_block.as_ptr().add(offset).cast()) };
            let hi32 = _mm256_srli_epi64::<32>(values);
            let hi33 = _mm256_srli_epi64::<31>(values);
            let is_u32 =
                _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(hi32, zero))) as u8;
            let is_sext32 =
                _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(hi33, neg32_top))) as u8
                    & !is_u32;
            for lane in 0..4 {
                let bit = 1u8 << lane;
                out_classes[offset + lane] = if (is_u32 & bit) != 0 {
                    0
                } else if (is_sext32 & bit) != 0 {
                    1
                } else {
                    2
                };
            }
        }
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn classify_imm64_chunk16_sse2(
        imm_block: &[u64; 16],
        out_classes: &mut [u8; 16],
    ) {
        let zero = _mm_setzero_si128();
        let neg32_top = _mm_set1_epi64x(0x1_ffff_ffffu64 as i64);
        for pair in 0..8 {
            let offset = pair * 2;
            let values = unsafe { _mm_loadu_si128(imm_block.as_ptr().add(offset).cast()) };
            let hi32 = _mm_srli_epi64::<32>(values);
            let hi33 = _mm_srli_epi64::<31>(values);
            // SSE2 lacks `_mm_cmpeq_epi64`; compare 32-bit halves and AND adjacent pairs.
            let eq_u32_32 = _mm_cmpeq_epi32(hi32, zero);
            let eq_u32 = _mm_and_si128(eq_u32_32, _mm_shuffle_epi32::<0xb1>(eq_u32_32));
            let eq_sext_32 = _mm_cmpeq_epi32(hi33, neg32_top);
            let eq_sext = _mm_and_si128(eq_sext_32, _mm_shuffle_epi32::<0xb1>(eq_sext_32));
            let is_u32 = _mm_movemask_pd(_mm_castsi128_pd(eq_u32)) as u8;
            let is_sext32 = _mm_movemask_pd(_mm_castsi128_pd(eq_sext)) as u8 & !is_u32;
            for lane in 0..2 {
                let bit = 1u8 << lane;
                out_classes[offset + lane] = if (is_u32 & bit) != 0 {
                    0
                } else if (is_sext32 & bit) != 0 {
                    1
                } else {
                    2
                };
            }
        }
    }
}

// --- AArch64 NEON SIMD implementations ---

#[cfg(target_arch = "aarch64")]
mod aarch64_kernels {
    use std::arch::aarch64::*;

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn validate_sizes_neon(
        actual: &[u16],
        min: &[u16],
        max: &[u16],
    ) -> Option<usize> {
        let total = actual.len();
        let mut index = 0usize;
        while index < total {
            let active = (total - index).min(8);
            let (actual_vec, min_vec, max_vec) = if active == 8 {
                unsafe {
                    (
                        vld1q_u16(actual.as_ptr().add(index)),
                        vld1q_u16(min.as_ptr().add(index)),
                        vld1q_u16(max.as_ptr().add(index)),
                    )
                }
            } else {
                let mut act_pad = [0u16; 8];
                let mut min_pad = [0u16; 8];
                let mut max_pad = [0u16; 8];
                act_pad[..active].copy_from_slice(&actual[index..index + active]);
                min_pad[..active].copy_from_slice(&min[index..index + active]);
                max_pad[..active].copy_from_slice(&max[index..index + active]);
                unsafe {
                    (
                        vld1q_u16(act_pad.as_ptr()),
                        vld1q_u16(min_pad.as_ptr()),
                        vld1q_u16(max_pad.as_ptr()),
                    )
                }
            };
            let bad = vorrq_u16(
                vcgtq_u16(min_vec, actual_vec),
                vcgtq_u16(actual_vec, max_vec),
            );
            if vmaxvq_u16(bad) != 0 {
                let mut bad_lanes = [0u16; 8];
                unsafe {
                    vst1q_u16(bad_lanes.as_mut_ptr(), bad);
                }
                for (lane, &flag) in bad_lanes.iter().enumerate() {
                    if flag != 0 {
                        return Some(index + lane);
                    }
                }
            }
            index += active;
        }
        None
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn copy_i64_chunk16_neon(
        source_block: &[u8; 16],
        destination_block: &[u8; 16],
        out_rex: &mut [u8; 16],
        out_modrm: &mut [u8; 16],
        out_lengths: &mut [u8; 16],
    ) {
        let src = unsafe { vld1q_u8(source_block.as_ptr()) };
        let dst = unsafe { vld1q_u8(destination_block.as_ptr()) };
        let mask_low3 = vdupq_n_u8(7);
        let rex = vorrq_u8(
            vdupq_n_u8(0x48),
            vorrq_u8(vshlq_n_u8::<2>(vshrq_n_u8::<3>(src)), vshrq_n_u8::<3>(dst)),
        );
        let modrm = vorrq_u8(
            vdupq_n_u8(0xc0),
            vorrq_u8(
                vshlq_n_u8::<3>(vandq_u8(src, mask_low3)),
                vandq_u8(dst, mask_low3),
            ),
        );
        let same = vceqq_u8(src, dst);
        let lengths = vbicq_u8(vdupq_n_u8(3), same);
        unsafe {
            vst1q_u8(out_rex.as_mut_ptr(), rex);
            vst1q_u8(out_modrm.as_mut_ptr(), modrm);
            vst1q_u8(out_lengths.as_mut_ptr(), lengths);
        }
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn rr64_chunk16_neon(
        reg_block: &[u8; 16],
        rm_block: &[u8; 16],
        out_rex: &mut [u8; 16],
        out_modrm: &mut [u8; 16],
    ) {
        let reg = unsafe { vld1q_u8(reg_block.as_ptr()) };
        let rm = unsafe { vld1q_u8(rm_block.as_ptr()) };
        let mask_low3 = vdupq_n_u8(7);
        let rex = vorrq_u8(
            vdupq_n_u8(0x48),
            vorrq_u8(vshlq_n_u8::<2>(vshrq_n_u8::<3>(reg)), vshrq_n_u8::<3>(rm)),
        );
        let modrm = vorrq_u8(
            vdupq_n_u8(0xc0),
            vorrq_u8(
                vshlq_n_u8::<3>(vandq_u8(reg, mask_low3)),
                vandq_u8(rm, mask_low3),
            ),
        );
        unsafe {
            vst1q_u8(out_rex.as_mut_ptr(), rex);
            vst1q_u8(out_modrm.as_mut_ptr(), modrm);
        }
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn pack_frame64_chunk16_neon(
        opcode: u8,
        register_block: &[u8; 16],
        disp_block: &[i32; 16],
        out_headers: &mut [u32; 16],
        out_lengths: &mut [u8; 16],
    ) {
        let zero = vdupq_n_s32(0);
        let fixed_op_sib = vdupq_n_u32((u32::from(opcode) << 8) | (0x24u32 << 24));
        for quarter in 0..4 {
            let offset = quarter * 4;
            let disp = unsafe { vld1q_s32(disp_block.as_ptr().add(offset)) };
            let reg_arr = [
                u32::from(register_block[offset]),
                u32::from(register_block[offset + 1]),
                u32::from(register_block[offset + 2]),
                u32::from(register_block[offset + 3]),
            ];
            let reg = unsafe { vld1q_u32(reg_arr.as_ptr()) };
            let is_zero = vceqq_s32(disp, zero);
            let sext8 = vshrq_n_s32::<24>(vshlq_n_s32::<24>(disp));
            let is_disp8 = vbicq_u32(vceqq_s32(disp, sext8), is_zero);
            let mode = vbslq_u32(
                is_zero,
                vdupq_n_u32(0),
                vbslq_u32(is_disp8, vdupq_n_u32(1), vdupq_n_u32(2)),
            );
            let len32 = vbslq_u32(
                is_zero,
                vdupq_n_u32(4),
                vbslq_u32(is_disp8, vdupq_n_u32(5), vdupq_n_u32(8)),
            );
            let rex = vorrq_u32(vdupq_n_u32(0x48), vshlq_n_u32::<2>(vshrq_n_u32::<3>(reg)));
            let reg_lo = vandq_u32(reg, vdupq_n_u32(7));
            let modrm = vorrq_u32(
                vorrq_u32(vshlq_n_u32::<6>(mode), vshlq_n_u32::<3>(reg_lo)),
                vdupq_n_u32(4),
            );
            let header = vorrq_u32(vorrq_u32(rex, fixed_op_sib), vshlq_n_u32::<16>(modrm));
            let mut len_lanes = [0u32; 4];
            unsafe {
                vst1q_u32(out_headers.as_mut_ptr().add(offset), header);
                vst1q_u32(len_lanes.as_mut_ptr(), len32);
            }
            for lane in 0..4 {
                out_lengths[offset + lane] = len_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn classify_frame_disp16_neon(
        disp_block: &[i32; 16],
        out_modes: &mut [u8; 16],
        out_disp_lengths: &mut [u8; 16],
    ) {
        let zero = vdupq_n_s32(0);
        for quarter in 0..4 {
            let offset = quarter * 4;
            let disp = unsafe { vld1q_s32(disp_block.as_ptr().add(offset)) };
            let is_zero = vceqq_s32(disp, zero);
            let sext8 = vshrq_n_s32::<24>(vshlq_n_s32::<24>(disp));
            let is_disp8 = vbicq_u32(vceqq_s32(disp, sext8), is_zero);
            let mode = vbslq_u32(
                is_zero,
                vdupq_n_u32(0),
                vbslq_u32(is_disp8, vdupq_n_u32(1), vdupq_n_u32(2)),
            );
            let disp_len = vbslq_u32(
                is_zero,
                vdupq_n_u32(0),
                vbslq_u32(is_disp8, vdupq_n_u32(1), vdupq_n_u32(4)),
            );
            let mut mode_lanes = [0u32; 4];
            let mut len_lanes = [0u32; 4];
            unsafe {
                vst1q_u32(mode_lanes.as_mut_ptr(), mode);
                vst1q_u32(len_lanes.as_mut_ptr(), disp_len);
            }
            for lane in 0..4 {
                out_modes[offset + lane] = mode_lanes[lane] as u8;
                out_disp_lengths[offset + lane] = len_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn classify_ptr_disp16_neon(
        base_block: &[u8; 16],
        disp_block: &[i32; 16],
        out_modes: &mut [u8; 16],
        out_disp_lengths: &mut [u8; 16],
        out_has_sib: &mut [u8; 16],
    ) {
        let zero = vdupq_n_s32(0);
        for quarter in 0..4 {
            let offset = quarter * 4;
            let disp = unsafe { vld1q_s32(disp_block.as_ptr().add(offset)) };
            let base_low_arr = [
                u32::from(base_block[offset] & 7),
                u32::from(base_block[offset + 1] & 7),
                u32::from(base_block[offset + 2] & 7),
                u32::from(base_block[offset + 3] & 7),
            ];
            let base_low = unsafe { vld1q_u32(base_low_arr.as_ptr()) };
            let base_is_5 = vceqq_u32(base_low, vdupq_n_u32(5));
            let base_is_4 = vceqq_u32(base_low, vdupq_n_u32(4));
            let is_mode0 = vbicq_u32(vceqq_s32(disp, zero), base_is_5);
            let sext8 = vshrq_n_s32::<24>(vshlq_n_s32::<24>(disp));
            let is_disp8 = vbicq_u32(vceqq_s32(disp, sext8), is_mode0);
            let mode = vbslq_u32(
                is_mode0,
                vdupq_n_u32(0),
                vbslq_u32(is_disp8, vdupq_n_u32(1), vdupq_n_u32(2)),
            );
            let disp_len = vbslq_u32(
                is_mode0,
                vdupq_n_u32(0),
                vbslq_u32(is_disp8, vdupq_n_u32(1), vdupq_n_u32(4)),
            );
            let sib = vandq_u32(base_is_4, vdupq_n_u32(1));
            let mut mode_lanes = [0u32; 4];
            let mut len_lanes = [0u32; 4];
            let mut sib_lanes = [0u32; 4];
            unsafe {
                vst1q_u32(mode_lanes.as_mut_ptr(), mode);
                vst1q_u32(len_lanes.as_mut_ptr(), disp_len);
                vst1q_u32(sib_lanes.as_mut_ptr(), sib);
            }
            for lane in 0..4 {
                out_modes[offset + lane] = mode_lanes[lane] as u8;
                out_disp_lengths[offset + lane] = len_lanes[lane] as u8;
                out_has_sib[offset + lane] = sib_lanes[lane] as u8;
            }
        }
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn classify_imm64_chunk16_neon(
        imm_block: &[u64; 16],
        out_classes: &mut [u8; 16],
    ) {
        let zero = vdupq_n_u64(0);
        let neg32_top = vdupq_n_u64(0x1_ffff_ffffu64);
        for pair in 0..8 {
            let offset = pair * 2;
            let values = unsafe { vld1q_u64(imm_block.as_ptr().add(offset)) };
            let hi32 = vshrq_n_u64::<32>(values);
            let hi33 = vshrq_n_u64::<31>(values);
            let is_u32 = vceqq_u64(hi32, zero);
            let is_sext32 = vbicq_u64(vceqq_u64(hi33, neg32_top), is_u32);
            let mut u32_lanes = [0u64; 2];
            let mut sext_lanes = [0u64; 2];
            unsafe {
                vst1q_u64(u32_lanes.as_mut_ptr(), is_u32);
                vst1q_u64(sext_lanes.as_mut_ptr(), is_sext32);
            }
            for lane in 0..2 {
                out_classes[offset + lane] = if u32_lanes[lane] != 0 {
                    0
                } else if sext_lanes[lane] != 0 {
                    1
                } else {
                    2
                };
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, MachineAlternativeFamily, MachineAlternativeKey,
        SelectedImageAddressReference, SelectedInstructionKind,
    };
    use semantic_vocabulary::{IntegerValue, OperationId, PlaceId};

    const GPR_NAMES: [&str; 15] = [
        "rax", "rcx", "rdx", "rbx", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
        "r14", "r15",
    ];
    const EDGE_DISPLACEMENTS: [i32; 11] = [
        0,
        1,
        -1,
        127,
        -128,
        128,
        -129,
        256,
        -4096,
        i32::MAX,
        i32::MIN,
    ];

    fn gpr_views() -> Vec<(RegisterViewId, u8)> {
        let physical = crate::validated_x86_64_physical_register_model();
        GPR_NAMES
            .iter()
            .map(|name| {
                let id = physical.model().view_named(name).unwrap().id;
                let code = canonical_gpr64_code(id).unwrap();
                (id, code)
            })
            .collect()
    }

    fn xmm_views() -> Vec<(RegisterViewId, u8)> {
        let physical = crate::validated_x86_64_physical_register_model();
        (0..16u8)
            .map(|number| {
                let name = format!("xmm{number}");
                let id = physical.model().view_named(&name).unwrap().id;
                let code = canonical_xmm128_code(id).unwrap();
                assert_eq!(code, number);
                (id, code)
            })
            .collect()
    }

    #[test]
    fn copy_i64_batch_matches_scalar_all_pairs_and_odd_lengths() {
        let physical = crate::validated_x86_64_physical_register_model();
        let views = gpr_views();
        let mut sources = Vec::new();
        let mut destinations = Vec::new();
        let mut expected = Vec::new();
        for &(src_id, src_code) in &views {
            for &(dst_id, dst_code) in &views {
                sources.push(src_code);
                destinations.push(dst_code);
                let scalar = crate::encode_x86_64_selected_form(
                    physical,
                    SelectedInstructionKind::CopyI64,
                    MachineAlternativeKey {
                        family: MachineAlternativeFamily::CopyI64,
                        variant: 0,
                    },
                    &[src_id, dst_id],
                )
                .unwrap();
                assert_eq!(
                    &scalar.footprint().encoded,
                    canonical_batch_effects(BatchEffectsTemplate::CopyI64)
                );
                expected.push(scalar.bytes().to_vec());
            }
        }
        for slice_len in [1usize, 7, 15, 16, 17, 33, sources.len()] {
            let mut bytes = Vec::new();
            let mut offsets = vec![0u32; slice_len];
            let mut lengths = vec![0u16; slice_len];
            encode_copy_i64_batch(
                &sources[..slice_len],
                &destinations[..slice_len],
                &mut bytes,
                &mut offsets,
                &mut lengths,
            );
            for slot in 0..slice_len {
                let start = offsets[slot] as usize;
                let end = start + usize::from(lengths[slot]);
                assert_eq!(&bytes[start..end], expected[slot].as_slice());
            }
        }
    }

    #[test]
    fn frame64_and_narrow_batches_match_scalar_all_registers_and_displacements() {
        let physical = crate::validated_x86_64_physical_register_model();
        let views = gpr_views();
        let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(1),
        });
        let scratch_id = views[0].0;
        let alt_scratch_id = views[1].0;

        for (opcode, kind, family, template, is_store) in [
            (
                0x8du8,
                SelectedInstructionKind::FrameAddress {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::FrameAddress,
                BatchEffectsTemplate::FrameAddress,
                false,
            ),
            (
                0x8bu8,
                SelectedInstructionKind::Load64Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::Load64Frame,
                BatchEffectsTemplate::Load64Frame,
                false,
            ),
            (
                0x89u8,
                SelectedInstructionKind::Store64 {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::Store64,
                BatchEffectsTemplate::Store64,
                true,
            ),
        ] {
            let mut regs = Vec::new();
            let mut disps = Vec::new();
            let mut expected = Vec::new();
            for &(reg_id, reg_code) in &views {
                for &disp in &EDGE_DISPLACEMENTS {
                    regs.push(reg_code);
                    disps.push(disp);
                    let operands: Vec<RegisterViewId> = if is_store {
                        let scratch = if reg_id == scratch_id {
                            alt_scratch_id
                        } else {
                            scratch_id
                        };
                        vec![reg_id, scratch]
                    } else {
                        vec![reg_id]
                    };
                    let scalar = crate::encode_x86_64_selected_frame_form(
                        physical,
                        kind,
                        MachineAlternativeKey { family, variant: 0 },
                        &operands,
                        i64::from(disp),
                        1,
                    )
                    .unwrap();
                    assert_eq!(
                        &scalar.footprint().encoded,
                        canonical_batch_effects(template)
                    );
                    expected.push(scalar.bytes().to_vec());
                }
            }
            let mut bytes = Vec::new();
            let mut offsets = vec![0u32; regs.len()];
            let mut lengths = vec![0u16; regs.len()];
            encode_frame64_batch(
                opcode,
                &regs,
                &disps,
                &mut bytes,
                &mut offsets,
                &mut lengths,
            );
            for slot_index in 0..regs.len() {
                let start = offsets[slot_index] as usize;
                let end = start + usize::from(lengths[slot_index]);
                assert_eq!(&bytes[start..end], expected[slot_index].as_slice());
            }
        }

        for (form, kind, family, template, is_store) in [
            (
                FrameNarrowForm::Load32,
                SelectedInstructionKind::Load32Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::Load32Frame,
                BatchEffectsTemplate::Load32Frame,
                false,
            ),
            (
                FrameNarrowForm::Load16,
                SelectedInstructionKind::Load16Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::Load16Frame,
                BatchEffectsTemplate::Load16Frame,
                false,
            ),
            (
                FrameNarrowForm::Load8,
                SelectedInstructionKind::Load8Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::Load8Frame,
                BatchEffectsTemplate::Load8Frame,
                false,
            ),
            (
                FrameNarrowForm::Store32,
                SelectedInstructionKind::Store32Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::Store32Frame,
                BatchEffectsTemplate::Store32Frame,
                true,
            ),
            (
                FrameNarrowForm::Store16,
                SelectedInstructionKind::Store16Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::Store16Frame,
                BatchEffectsTemplate::Store16Frame,
                true,
            ),
            (
                FrameNarrowForm::Store8,
                SelectedInstructionKind::Store8Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::Store8Frame,
                BatchEffectsTemplate::Store8Frame,
                true,
            ),
        ] {
            let mut regs = Vec::new();
            let mut disps = Vec::new();
            let mut expected = Vec::new();
            for &(reg_id, reg_code) in &views {
                for &disp in &EDGE_DISPLACEMENTS {
                    regs.push(reg_code);
                    disps.push(disp);
                    let operands: Vec<RegisterViewId> = if is_store {
                        let scratch = if reg_id == scratch_id {
                            alt_scratch_id
                        } else {
                            scratch_id
                        };
                        vec![reg_id, scratch]
                    } else {
                        vec![reg_id]
                    };
                    let scalar = crate::encode_x86_64_selected_frame_form(
                        physical,
                        kind,
                        MachineAlternativeKey { family, variant: 0 },
                        &operands,
                        i64::from(disp),
                        1,
                    )
                    .unwrap();
                    assert_eq!(
                        &scalar.footprint().encoded,
                        canonical_batch_effects(template)
                    );
                    expected.push(scalar.bytes().to_vec());
                }
            }
            let mut bytes = Vec::new();
            let mut offsets = vec![0u32; regs.len()];
            let mut lengths = vec![0u16; regs.len()];
            encode_frame_narrow_batch(form, &regs, &disps, &mut bytes, &mut offsets, &mut lengths);
            for slot_index in 0..regs.len() {
                let start = offsets[slot_index] as usize;
                let end = start + usize::from(lengths[slot_index]);
                assert_eq!(&bytes[start..end], expected[slot_index].as_slice());
            }
        }
    }

    #[test]
    fn packed128_frame_batch_matches_scalar_all_xmms_and_displacements() {
        let physical = crate::validated_x86_64_physical_register_model();
        let xmms = xmm_views();
        let scratch_id = gpr_views()[0].0;
        let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(2),
        });
        for (is_load, kind, family, template) in [
            (
                true,
                SelectedInstructionKind::PackedLoad128Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::PackedLoad128Frame,
                BatchEffectsTemplate::PackedLoad128Frame,
            ),
            (
                false,
                SelectedInstructionKind::PackedStore128Frame {
                    slot,
                    byte_offset: 0,
                },
                MachineAlternativeFamily::PackedStore128Frame,
                BatchEffectsTemplate::PackedStore128Frame,
            ),
        ] {
            let mut codes = Vec::new();
            let mut disps = Vec::new();
            let mut expected = Vec::new();
            for &(xmm_id, xmm_code) in &xmms {
                for &disp in &EDGE_DISPLACEMENTS {
                    codes.push(xmm_code);
                    disps.push(disp);
                    let scalar = crate::encode_x86_64_selected_frame_form(
                        physical,
                        kind,
                        MachineAlternativeKey { family, variant: 0 },
                        &[xmm_id, scratch_id],
                        i64::from(disp),
                        1,
                    )
                    .unwrap();
                    assert_eq!(
                        &scalar.footprint().encoded,
                        canonical_batch_effects(template)
                    );
                    expected.push(scalar.bytes().to_vec());
                }
            }
            let mut bytes = Vec::new();
            let mut offsets = vec![0u32; codes.len()];
            let mut lengths = vec![0u16; codes.len()];
            encode_frame_packed128_batch(
                is_load,
                &codes,
                &disps,
                &mut bytes,
                &mut offsets,
                &mut lengths,
            );
            for slot_index in 0..codes.len() {
                let start = offsets[slot_index] as usize;
                let end = start + usize::from(lengths[slot_index]);
                assert_eq!(&bytes[start..end], expected[slot_index].as_slice());
            }
        }
    }

    #[test]
    fn materialize_and_compare_and_address_batches_match_scalar() {
        let physical = crate::validated_x86_64_physical_register_model();
        let views = gpr_views();
        let imm64_cases: [u64; 10] = [
            0,
            1,
            127,
            u32::MAX as u64,
            (u32::MAX as u64) + 1,
            (-1i64) as u64,
            (i32::MIN as i64) as u64,
            ((i32::MIN as i64) - 1) as u64,
            i64::MAX as u64,
            0x1122_3344_5566_7788,
        ];
        let mut mat_regs = Vec::new();
        let mut mat_imms = Vec::new();
        let mut mat_expected = Vec::new();
        for &(reg_id, reg_code) in &views {
            for &bits in &imm64_cases {
                mat_regs.push(reg_code);
                mat_imms.push(bits);
                let scalar = crate::encode_x86_64_selected_form(
                    physical,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(u128::from(bits)),
                    },
                    MachineAlternativeKey {
                        family: MachineAlternativeFamily::MaterializeI64,
                        variant: 0,
                    },
                    &[reg_id],
                )
                .unwrap();
                assert_eq!(
                    &scalar.footprint().encoded,
                    canonical_batch_effects(BatchEffectsTemplate::MaterializeI64Imm)
                );
                mat_expected.push(scalar.bytes().to_vec());
            }
        }
        let mut bytes = Vec::new();
        let mut offsets = vec![0u32; mat_regs.len()];
        let mut lengths = vec![0u16; mat_regs.len()];
        encode_materialize_i64_imm_batch(
            &mat_regs,
            &mat_imms,
            &mut bytes,
            &mut offsets,
            &mut lengths,
        );
        for slot_index in 0..mat_regs.len() {
            let start = offsets[slot_index] as usize;
            let end = start + usize::from(lengths[slot_index]);
            assert_eq!(&bytes[start..end], mat_expected[slot_index].as_slice());
        }

        // MaterializeI64 variant 1 (zero self-clear)
        let zero_regs: Vec<u8> = views.iter().map(|&(_, code)| code).collect();
        bytes.clear();
        offsets.resize(zero_regs.len(), 0);
        lengths.resize(zero_regs.len(), 0);
        encode_materialize_i64_zero_batch(&zero_regs, &mut bytes, &mut offsets, &mut lengths);
        for (slot_index, &(reg_id, _)) in views.iter().enumerate() {
            let scalar = crate::encode_x86_64_selected_form(
                physical,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                MachineAlternativeKey {
                    family: MachineAlternativeFamily::MaterializeI64,
                    variant: 1,
                },
                &[reg_id],
            )
            .unwrap();
            assert_eq!(
                &scalar.footprint().encoded,
                canonical_batch_effects(BatchEffectsTemplate::MaterializeI64Zero)
            );
            let start = offsets[slot_index] as usize;
            let end = start + usize::from(lengths[slot_index]);
            assert_eq!(&bytes[start..end], scalar.bytes());
        }

        // CompareI64Zero, CompareI64, CompareI64Immediate, ImageAddress
        let mut cmp_imm_regs = Vec::new();
        let mut cmp_imm_vals = Vec::new();
        let mut cmp_imm_expected = Vec::new();
        for &(reg_id, reg_code) in &views {
            for &imm in &EDGE_DISPLACEMENTS {
                cmp_imm_regs.push(reg_code);
                cmp_imm_vals.push(imm);
                let scalar = crate::encode_x86_64_selected_form(
                    physical,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Signed(i128::from(imm)),
                    },
                    MachineAlternativeKey {
                        family: MachineAlternativeFamily::CompareI64Immediate,
                        variant: 0,
                    },
                    &[reg_id],
                )
                .unwrap();
                assert_eq!(
                    &scalar.footprint().encoded,
                    canonical_batch_effects(BatchEffectsTemplate::CompareI64Immediate)
                );
                cmp_imm_expected.push(scalar.bytes().to_vec());
            }
        }
        bytes.clear();
        offsets.resize(cmp_imm_regs.len(), 0);
        lengths.resize(cmp_imm_regs.len(), 0);
        encode_compare_imm_batch(
            &cmp_imm_regs,
            &cmp_imm_vals,
            &mut bytes,
            &mut offsets,
            &mut lengths,
        );
        for slot_index in 0..cmp_imm_regs.len() {
            let start = offsets[slot_index] as usize;
            let end = start + usize::from(lengths[slot_index]);
            assert_eq!(&bytes[start..end], cmp_imm_expected[slot_index].as_slice());
        }

        bytes.clear();
        offsets.resize(views.len(), 0);
        lengths.resize(views.len(), 0);
        encode_compare_zero_batch(&zero_regs, &mut bytes, &mut offsets, &mut lengths);
        for (slot_index, &(reg_id, _)) in views.iter().enumerate() {
            let scalar = crate::encode_x86_64_selected_form(
                physical,
                SelectedInstructionKind::CompareI64Zero,
                MachineAlternativeKey {
                    family: MachineAlternativeFamily::CompareI64Zero,
                    variant: 0,
                },
                &[reg_id],
            )
            .unwrap();
            assert_eq!(
                &scalar.footprint().encoded,
                canonical_batch_effects(BatchEffectsTemplate::CompareI64Zero)
            );
            let start = offsets[slot_index] as usize;
            let end = start + usize::from(lengths[slot_index]);
            assert_eq!(&bytes[start..end], scalar.bytes());
        }

        bytes.clear();
        offsets.resize(views.len(), 0);
        lengths.resize(views.len(), 0);
        encode_image_address_batch(&zero_regs, &mut bytes, &mut offsets, &mut lengths);
        let lit_ref = SelectedImageAddressReference::ByteLiteral {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        for (slot_index, &(reg_id, _)) in views.iter().enumerate() {
            let scalar = crate::encode_x86_64_selected_form(
                physical,
                SelectedInstructionKind::ImageAddress { reference: lit_ref },
                MachineAlternativeKey {
                    family: MachineAlternativeFamily::ImageAddress,
                    variant: 0,
                },
                &[reg_id],
            )
            .unwrap();
            assert_eq!(
                &scalar.footprint().encoded,
                canonical_batch_effects(BatchEffectsTemplate::ImageAddress)
            );
            let start = offsets[slot_index] as usize;
            let end = start + usize::from(lengths[slot_index]);
            assert_eq!(&bytes[start..end], scalar.bytes());
        }
    }

    #[test]
    fn ordinary_memory_and_copy_bytes_batches_match_scalar() {
        let physical = crate::validated_x86_64_physical_register_model();
        let views = gpr_views();
        let positive_disps: [u32; 6] = [0, 1, 127, 128, 4096, i32::MAX as u32];

        // Load64, Store(8), AddressOffset across representative bases (including rbp=5, r12=12, r13=13)
        for (opcode, make_kind, family, template) in [
            (
                0x8bu8,
                (|offset| SelectedInstructionKind::Load64 {
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::Load64,
                BatchEffectsTemplate::Load64,
            ),
            (
                0x89u8,
                (|offset| SelectedInstructionKind::Store {
                    byte_size: 8,
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::Store,
                BatchEffectsTemplate::Store,
            ),
            (
                0x8du8,
                (|offset| SelectedInstructionKind::AddressOffset {
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::AddressOffset,
                BatchEffectsTemplate::AddressOffset,
            ),
        ] {
            let mut bases = Vec::new();
            let mut regs = Vec::new();
            let mut disps = Vec::new();
            let mut expected = Vec::new();
            for &(base_id, base_code) in &views {
                for &(reg_id, reg_code) in &[views[0], views[4], views[6], views[11], views[14]] {
                    for &offset in &positive_disps {
                        bases.push(base_code);
                        regs.push(reg_code);
                        disps.push(offset as i32);
                        let scalar = crate::encode_x86_64_selected_memory_form(
                            physical,
                            make_kind(offset),
                            MachineAlternativeKey { family, variant: 0 },
                            &[base_id, reg_id],
                            i64::from(offset),
                        )
                        .unwrap();
                        assert_eq!(
                            &scalar.footprint().encoded,
                            canonical_batch_effects(template)
                        );
                        expected.push(scalar.bytes().to_vec());
                    }
                }
            }
            let mut bytes = Vec::new();
            let mut offsets = vec![0u32; bases.len()];
            let mut lengths = vec![0u16; bases.len()];
            encode_ordinary_mem64_batch(
                opcode,
                &bases,
                &regs,
                &disps,
                &mut bytes,
                &mut offsets,
                &mut lengths,
            );
            for slot_index in 0..bases.len() {
                let start = offsets[slot_index] as usize;
                let end = start + usize::from(lengths[slot_index]);
                assert_eq!(&bytes[start..end], expected[slot_index].as_slice());
            }
        }

        // Narrow ordinary memory forms (Load32/16/8, Store 4/2/1)
        for (form, make_kind, family, template) in [
            (
                OrdinaryMemNarrowForm::Load32,
                (|offset| SelectedInstructionKind::Load32 {
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::Load32,
                BatchEffectsTemplate::Load32,
            ),
            (
                OrdinaryMemNarrowForm::Load16,
                (|offset| SelectedInstructionKind::Load16 {
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::Load16,
                BatchEffectsTemplate::Load16,
            ),
            (
                OrdinaryMemNarrowForm::Load8,
                (|offset| SelectedInstructionKind::Load8 {
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::Load8,
                BatchEffectsTemplate::Load8,
            ),
            (
                OrdinaryMemNarrowForm::Store32,
                (|offset| SelectedInstructionKind::Store {
                    byte_size: 4,
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::Store,
                BatchEffectsTemplate::Store,
            ),
            (
                OrdinaryMemNarrowForm::Store16,
                (|offset| SelectedInstructionKind::Store {
                    byte_size: 2,
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::Store,
                BatchEffectsTemplate::Store,
            ),
            (
                OrdinaryMemNarrowForm::Store8,
                (|offset| SelectedInstructionKind::Store {
                    byte_size: 1,
                    byte_offset: offset,
                }) as fn(u32) -> SelectedInstructionKind,
                MachineAlternativeFamily::Store,
                BatchEffectsTemplate::Store,
            ),
        ] {
            let mut bases = Vec::new();
            let mut regs = Vec::new();
            let mut disps = Vec::new();
            let mut expected = Vec::new();
            for &(base_id, base_code) in &[views[0], views[4], views[7], views[11], views[12]] {
                for &(reg_id, reg_code) in &views {
                    for &offset in &[0u32, 1, 127, 128] {
                        bases.push(base_code);
                        regs.push(reg_code);
                        disps.push(offset as i32);
                        let scalar = crate::encode_x86_64_selected_memory_form(
                            physical,
                            make_kind(offset),
                            MachineAlternativeKey { family, variant: 0 },
                            &[base_id, reg_id],
                            i64::from(offset),
                        )
                        .unwrap();
                        assert_eq!(
                            &scalar.footprint().encoded,
                            canonical_batch_effects(template)
                        );
                        expected.push(scalar.bytes().to_vec());
                    }
                }
            }
            let mut bytes = Vec::new();
            let mut offsets = vec![0u32; bases.len()];
            let mut lengths = vec![0u16; bases.len()];
            encode_ordinary_mem_narrow_batch(
                form,
                &bases,
                &regs,
                &disps,
                &mut bytes,
                &mut offsets,
                &mut lengths,
            );
            for slot_index in 0..bases.len() {
                let start = offsets[slot_index] as usize;
                let end = start + usize::from(lengths[slot_index]);
                assert_eq!(&bytes[start..end], expected[slot_index].as_slice());
            }
        }

        // CopyBytes & VectorCopyBytes across 19 register quintuples (including high regs r8..r15)
        for (is_vector, kind, family, template) in [
            (
                false,
                SelectedInstructionKind::CopyBytes,
                MachineAlternativeFamily::CopyBytes,
                BatchEffectsTemplate::CopyBytes,
            ),
            (
                true,
                SelectedInstructionKind::VectorCopyBytes,
                MachineAlternativeFamily::VectorCopyBytes,
                BatchEffectsTemplate::VectorCopyBytes,
            ),
        ] {
            let mut sources = Vec::new();
            let mut destinations = Vec::new();
            let mut counts = Vec::new();
            let mut cursors = Vec::new();
            let mut scratches = Vec::new();
            let mut expected = Vec::new();
            for start_index in 0..19usize {
                let i0 = start_index % views.len();
                let i1 = (start_index + 3) % views.len();
                let i2 = (start_index + 5) % views.len();
                let i3 = (start_index + 7) % views.len();
                let i4 = (start_index + 11) % views.len();
                sources.push(views[i0].1);
                destinations.push(views[i1].1);
                counts.push(views[i2].1);
                cursors.push(views[i3].1);
                scratches.push(views[i4].1);
                let scalar = crate::encode_x86_64_selected_form(
                    physical,
                    kind,
                    MachineAlternativeKey { family, variant: 0 },
                    &[
                        views[i0].0,
                        views[i1].0,
                        views[i2].0,
                        views[i3].0,
                        views[i4].0,
                    ],
                )
                .unwrap();
                assert_eq!(
                    &scalar.footprint().encoded,
                    canonical_batch_effects(template)
                );
                expected.push(scalar.bytes().to_vec());
            }
            let mut bytes = Vec::new();
            let mut offsets = vec![0u32; sources.len()];
            let mut lengths = vec![0u16; sources.len()];
            encode_copy_bytes_batch(
                is_vector,
                &sources,
                &destinations,
                &counts,
                &cursors,
                &scratches,
                &mut bytes,
                &mut offsets,
                &mut lengths,
            );
            for slot_index in 0..sources.len() {
                let start = offsets[slot_index] as usize;
                let end = start + usize::from(lengths[slot_index]);
                assert_eq!(&bytes[start..end], expected[slot_index].as_slice());
            }
        }
    }

    #[test]
    fn validate_declared_sizes_batch_finds_exact_first_mismatch() {
        for length in [1usize, 7, 8, 15, 16, 17, 33] {
            let actual = vec![5u16; length];
            let min = vec![3u16; length];
            let max = vec![8u16; length];
            assert_eq!(validate_declared_sizes_batch(&actual, &min, &max), None);
            for bad_index in 0..length {
                let mut bad_actual = actual.clone();
                bad_actual[bad_index] = 2;
                assert_eq!(
                    validate_declared_sizes_batch(&bad_actual, &min, &max),
                    Some(bad_index)
                );
                bad_actual[bad_index] = 9;
                assert_eq!(
                    validate_declared_sizes_batch(&bad_actual, &min, &max),
                    Some(bad_index)
                );
            }
        }
        // High unsigned values above i16::MAX (0x8000..=u16::MAX) must compare unsigned.
        let actual = [u16::MAX, 0x8000, 0x7fff, 0];
        let min = [0x8000, 0x8000, 0, 0];
        let max = [u16::MAX, u16::MAX, 0x7fff, 0];
        assert_eq!(validate_declared_sizes_batch(&actual, &min, &max), None);
        let mut bad_max = max;
        bad_max[0] = 0xfffe;
        assert_eq!(
            validate_declared_sizes_batch(&actual, &min, &bad_max),
            Some(0)
        );
    }
}
