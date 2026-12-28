//! Proof-driven auto-vectorization (v1) for canonical counted scalar loops.
//!
//! Transforms plain unit-stride elementwise scalar loops over disjoint slices
//! (`u8`, `i16`/`u16`, `i32`/`u32`, `f32`) into full vectors. Integer fills use
//! one invariant broadcast. Slice bounds can come from the immutable descriptor
//! of the written view or a disjoint copy source. For disjoint, write-only
//! runtime NEON maps, a partial final group reuses the same body at end minus
//! its width. Short ranges use a single vector or the original scalar loop.
//! Accumulators and reductions always process each lane exactly once. Hosted x86 uses scaled
//! element indices with SSE and AVX2. AVX-512F+BW deployments can select
//! 64-byte integer maps with a shared byte offset and a scalar tail.
//! NEON shares a byte offset, or a group counter for mixed widths, and
//! also unrolls independent f32 maps and wrapping word reductions.
//! See [`idioms::reduction`] for the scalar recurrence proof.
//! Mixed-width maps count groups from zero, except that a full byte-to-word
//! input uses an element offset for a directly indexed Q load. Each base absorbs the
//! starting element once before the vector loop.
//! A widening map can accumulate the old destination at the exact same
//! index and width. Other input places must be disjoint.
//!
//! Every transformation is strictly fail-closed on four Stage-03 proof
//! guarantees:
//! 1. **Disjointness / non-aliasing:** Reductions have no output stores and
//!    can read overlapping inputs. A map's single written slice (`dst`) is a
//!    Stage-03 exclusive parameter. Inputs use distinct places, indexed
//!    fields proved disjoint for the full fixed trip range, or the same
//!    destination element read before its widening-map store.
//! 2. **Proved bounds:** Every load and store in the loop body is a unit-stride
//!    `slice[i]` access with zero inner-loop bounds traps, guarded by the
//!    overflow-free vector condition `i < n && (n - i) >= VL`.
//! 3. **Pure vectorizable element ops:** Every element computation is a pure
//!    DAG of 128-bit encodable elementwise ops (`u8` add/sub/and/or/xor,
//!    `i16`/`u16` add/sub/mul/and/or/xor, `i32`/`u32` add/sub/mul/and/or/xor,
//!    `f32` nearest-even add/sub/mul). Wrapping and bitwise operations
//!    can share one broadcast across all vector bodies. NEON supports the
//!    same reuse for f32 without changing operand order or fusing operations.
//!    Simplified signed subword conversions use two shifts per i32 vector.
//! 4. **No side effects / calls / traps:** The loop body contains zero calls,
//!    traps, atomics, barriers, work settlements, or loop-carried values other
//!    than the unit-stride induction variable and a proved modular sum.

// Scope boundary: this pass only vectorizes single-header counted loops whose
// body is a linear chain (or one proved invariant scaling diamond in
// `PromotedConversions`). Outer loops, strided/gather-scatter accesses, calls,
// traps, and unproved aliasing are left untouched so the original scalar loop
// remains the sole semantic authority.
//
// Provenance: unit and fixture suites live in `tests.rs`,
// `narrow_integer_tests.rs`, and `idioms/reduction/tests.rs`.

use register_model::{PreparedRegisterConstraintCatalog, RegisterClassId, RegisterConstraintKey};
use selected_instructions::{
    FrameStorageSlotId, IeeeFloatArithmeticOperation, LocalStorageSlotId, SelectedBlock,
    SelectedBlockId, SelectedBlockOrigin, SelectedConstraintKeys, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedInstructionProvenanceData, SelectedMemoryAccess,
    SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedOperand, SelectedSuccessor,
    SelectedSuccessorRole, SelectedTerminator, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{
    IeeeFloatFormat, IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType,
};
#[cfg(test)]
use terminal_psi::StructuralAccess;

// Directory map (mirrors `source/.../selected-instructions/analyses/auto_vectorize/`):
// - `model`: element domain, vector binary ops, base-pointer projection, DAG last-uses, LoopIsa.
// - `legality/`: loop legality analyses (`containers`, `disjointness`, `memory_index`).
// - `idioms/`: vectorizable loop idiom recognizers (`absolute_difference`, `reduction`, `saturating`, `widening`).
// - `analyze`, `transform`, `unroll`, `x86`, `straight_line`: loop analysis, width/unroll planning, and IR rewriting.

mod analyze;
mod idioms;
mod legality;
mod model;
#[cfg(test)]
mod narrow_integer_tests;
mod straight_line;
pub use straight_line::StraightLinePack;
#[cfg(test)]
mod tests;
mod transform;
mod unroll;
mod x86;

use idioms::{absolute_difference, reduction, saturating, widening};
use legality::{containers, disjointness, memory_index};

pub use disjointness::proves_stage03_disjointness;
pub use model::{LoopIsa, LoopPass, VectorizationError};

use analyze::*;
use containers::*;
use disjointness::*;
use memory_index::*;
use model::*;
use transform::*;

#[cfg(test)]
fn vectorize_scalar_loops_with_policy(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    allowed: bool,
    allow_copies: bool,
    has_neon: bool,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), VectorizationError> {
    if !allowed {
        return Ok(());
    }
    vectorize_scalar_loops(
        function,
        structural,
        LoopPass::Selection {
            allow_vector128_copy: allow_copies,
            isa: if has_neon {
                LoopIsa::Neon
            } else if catalog.architecture() == target::Architecture::X86_64 {
                LoopIsa::X86(
                    target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx)
                        .with_implied(),
                )
            } else {
                LoopIsa::Unavailable
            },
        },
        match catalog.architecture() {
            target::Architecture::X86_64 => target::NativeTarget::linux_x64(),
            target::Architecture::Aarch64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64
            | target::Architecture::Alpha
            | target::Architecture::Riscv64 => target::NativeTarget::macos_arm64(),
        },
        constraints,
        catalog,
    )
}

pub fn vectorize_scalar_loops(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    pass: LoopPass,
    target: target::NativeTarget,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), VectorizationError> {
    vectorize_scalar_loops_for_profile(
        function,
        structural,
        pass,
        target,
        target::MicroarchProfile::default_for_target(target),
        constraints,
        catalog,
    )
}

pub fn vectorize_scalar_loops_for_profile(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    pass: LoopPass,
    target: target::NativeTarget,
    microarch: target::MicroarchProfile,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), VectorizationError> {
    let (allow_vector128_copy, isa) = match pass {
        LoopPass::Selection {
            allow_vector128_copy,
            isa,
        } => (allow_vector128_copy, isa),
        LoopPass::PromotedConversions { isa } => (true, isa),
    };
    if isa == LoopIsa::Unavailable || function.blocks.len() < 2 {
        return Ok(());
    }
    let x86 = matches!(isa, LoopIsa::X86(_));
    let Some(load128_key) = constraints.packed_load_128 else {
        return Ok(());
    };
    let Some(store128_key) = constraints.packed_store_128 else {
        return Ok(());
    };
    let promoted = matches!(pass, LoopPass::PromotedConversions { .. });
    let is_promoted_trigger = |kind: SelectedInstructionKind| {
        signed_lane_width(kind).is_some()
            || is_narrow_store(kind)
            || matches!(kind, SelectedInstructionKind::SelectI64 { .. })
            || matches!(unit_stride_load_bytes(kind, true), Some(1 | 2))
    };
    // Fast pre-scan before touching CFG or memory-place tables: maps require an
    // exclusive structural output parameter, and read-only reductions require at
    // least one `WrappingAddI64` (plus a promoted trigger when running
    // `PromotedConversions`). Functions that have neither exit in one linear pass.
    // NEON and x86-64 implement read-only reductions. All maps need an
    // exclusive output, including those exposed after promotion.
    let has_unsigned_loop_branch = function.blocks.iter().any(|block| {
        matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        )
    });
    if !has_unsigned_loop_branch {
        return Ok(());
    }
    let mut checked_promoted = false;
    if !has_exclusive_structural_parameter(structural) && !has_inlined_loop_storage(structural) {
        if !matches!(isa, LoopIsa::Neon | LoopIsa::X86(_)) {
            return Ok(());
        }
        if promoted {
            let mut saw_wrapping_add = false;
            let mut saw_promoted_trigger = false;
            for instruction in function.instructions() {
                saw_wrapping_add |= instruction.kind == SelectedInstructionKind::WrappingAddI64;
                saw_promoted_trigger |= is_promoted_trigger(instruction.kind);
                if saw_wrapping_add && saw_promoted_trigger {
                    break;
                }
            }
            if !saw_wrapping_add || !saw_promoted_trigger {
                return Ok(());
            }
            checked_promoted = true;
        } else if !function
            .instructions()
            .any(|inst| inst.kind == SelectedInstructionKind::WrappingAddI64)
        {
            return Ok(());
        }
    }
    let load128_row = row(catalog, load128_key)?;
    let store128_row = row(catalog, store128_key)?;
    if load128_row.operands.len() != 2 || store128_row.operands.len() != 2 {
        return Ok(());
    }
    let gpr_class = load128_row.operands[0].class;
    let vec128_class = load128_row.operands[1].class;

    let broadcast_classes = constraints.packed_broadcast_gpr.is_some().then(|| {
        let float32 = constraints
            .float32_to_bits
            .and_then(|key| catalog.constraint(key))
            .and_then(|row| match row.operands.as_slice() {
                [input, output] if output.class == gpr_class => Some(input.class),
                _ => None,
            });
        BroadcastClasses {
            gpr: gpr_class,
            float32,
        }
    });
    // The indexed 128-bit forms share the packed indexed memory rows.
    let effective_microarch = if microarch.is_compatible_with(target.architecture) {
        microarch
    } else {
        target::MicroarchProfile::default_for_target(target)
    };
    let profile = crate::simd_cost::SimdProfile::for_microarch(effective_microarch);
    let memory = match (
        constraints.packed_load32_indexed,
        constraints.packed_store32_indexed,
    ) {
        (Some(load), Some(store)) => VectorMemory {
            profile,
            load,
            store,
            indexed: true,
            x86,
            width: VectorWidth::Bits128,
        },
        _ if x86 => return Ok(()),
        _ => VectorMemory {
            profile,
            load: load128_key,
            store: store128_key,
            indexed: false,
            x86,
            width: VectorWidth::Bits128,
        },
    };
    if promoted
        && (!memory.indexed
            || (!checked_promoted
                && !function
                    .instructions()
                    .any(|instruction| is_promoted_trigger(instruction.kind))))
    {
        return Ok(());
    }
    let initial_block_count = function.blocks.len();
    let mut cfg_index: Option<LoopCfgIndex> = None;
    let mut place_index: Option<MemoryPlaceIndex> = None;
    let mut candidates = Vec::new();
    for block_index in 0..initial_block_count {
        if let Ok(candidate) = analyze_loop_at_header(
            function,
            structural,
            block_index,
            constraints,
            &mut cfg_index,
            &mut place_index,
            broadcast_classes,
            pass,
        ) && (allow_vector128_copy
            || matches!(candidate.output, LoopOutput::Reduce(_))
            || !matches!(candidate.dag.as_slice(), [VecDagNode::Load { .. }]))
        {
            candidates.push(candidate);
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }

    let mut next_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    let place_index = place_index
        .as_ref()
        .ok_or(VectorizationError::MalformedLoop)?;
    // A loop is entered only through its header. Intersect all incoming
    // paths there, including backedges, before choosing the register width.
    let availability = match isa {
        LoopIsa::X86(guaranteed)
            if function.instructions().any(|instruction| {
                matches!(
                    instruction.kind,
                    SelectedInstructionKind::RegisterAccess {
                        operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_)
                    }
                )
            }) =>
        {
            Some(crate::feature_availability::analyze_feature_availability(
                function,
                target::TargetCpuFeaturePolicies::X86_64 {
                    guaranteed,
                    disabled: target::X86FeatureSet::EMPTY,
                },
            ))
        }
        LoopIsa::Unavailable | LoopIsa::Neon | LoopIsa::X86(_) => None,
    };
    for candidate in candidates {
        let (memory, vector_class) = match isa {
            LoopIsa::X86(features) => {
                let features = availability.as_ref().map_or(features, |facts| {
                    facts.x86_features_at_block(candidate.header_block)
                });
                let Some(plan) = x86::plan(
                    &candidate,
                    features,
                    memory,
                    vec128_class,
                    constraints,
                    catalog,
                ) else {
                    continue;
                };
                plan
            }
            LoopIsa::Unavailable | LoopIsa::Neon => (memory, vec128_class),
        };
        transform_loop(
            function,
            &candidate,
            place_index,
            constraints,
            catalog,
            memory,
            gpr_class,
            vector_class,
            &mut next_inst_id,
        )?;
    }

    Ok(())
}
