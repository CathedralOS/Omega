use super::MachineContexts;
use crate::selected_rewrites::successors::{
    terminator_successor_blocks, terminator_successors, terminator_successors_mut,
};
use selected_instruction_analyses::FunctionMachineContext;
use selected_instructions::scratch::StampMap;
#[path = "vectors/slp.rs"]
mod slp;
// We lift memory-based `Packed*` selected instructions into register-resident
// vector operations (`VECTOR128`, plus wide 256/512-bit lanes via
// `vec256_promotion`) and run the companion scalar/control-flow rewrites that
// clean up the lowered IR. Per function, we run pre-cleanup immediate/branch
// folding and non-escaping slot analysis, walk blocks in RPO tracking local
// slot bytes symbolically across unique-predecessor jump chains and promoted
// `BlockParameter`s (capped by `VectorParameterBudget` to avoid exhausting the
// vector register bank), promote scalar floats and wide vectors, hoist loop
// invariants, unroll tiny constant-bound loops, if-convert scalar diamonds
// (`SelectI64` / `ccmp`), fold addressing modes and strength-reduce scalar
// arithmetic, pair AArch64 loads/stores, and finish with interprocedural
// `VZeroUpper` insertion at x86-64 foreign ABI boundaries.
//
// This pass is optional and runs only when the build selects
// `SelectedPackedVectorPromotion` (or `SelectedScalarCleanup` for the lighter
// `normalize_baseline_addressing` path): every target already encodes the
// canonical memory-based `Packed*` forms that selection emits. Checked-assembly
// functions are never rewritten, and functions containing `NormalizedForeignCall`
// with no packed operations bypass slot/vector promotion to run only
// independent scalar aegraph optimization. Every rewrite preserves non-empty
// work, obligation, memory-access, and edge provenance.
//
// Integration suites covering each rewrite family live under `tests/mod.rs`;
// focused CFG, chunk-liveness, `VZeroUpper`, and movemask-fusion unit tests
// live under `tests/cfg_analysis_tests.rs`.

#[path = "verify_simd_lowering.rs"]
pub mod simd_lowering_verifier;

use crate::selected_rewrites::structural_rewrites::StructuralRewriteError;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
};
use selected_instructions::compaction::{
    EdgeRegister, block_instructions, prune_dead_metadata, renumber_function, successor_registers,
};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedBlocks, SelectedConstraintKeys, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedMemoryAccessRole, SelectedOperand, SelectedSuccessorRole, SelectedTerminator,
    SelectedValueBinding, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};

/// The scalar type of every `VECTOR128` register this pass creates. A promoted
/// register holds 16 raw bytes of lanes, so it carries an unsigned 128-bit type:
/// Stage 07 reads the width from this type when it spills the register, and a
/// 128-bit width selects a 16-byte packed store and reload. An 8-byte type here
/// would let a spill keep only the low half of the vector.
fn packed_vector_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).expect("u128 integer type"))
}

/// Whether the target supplies the 128-bit packed register forms promotion
/// emits (supplied by both x86-64 and AArch64).
pub(crate) fn supports_target(environment: &ValidatedTargetRegisterEnvironment) -> bool {
    PackedRegKeys::from_keys(&environment.selected_keys(), environment).is_some()
}

fn is_checked_assembly_function(
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    machine: semantic_vocabulary::MachineId,
) -> bool {
    contracts
        .and_then(|contracts| contracts.function_abi(machine))
        .is_some_and(|abi| abi.assembly_return.is_some() || abi.assembly_hardware_entry.is_some())
}

// The calling convention and deployment are invariant under body rewrites.
// Block proofs are not. Only retain the two program-level decisions below.
#[derive(Default)]
pub(super) struct PromotionFacts {
    external_win64: bool,
    late_x86_rewrites: bool,
    may_have_mutated: bool,
}

fn has_feature_probe(function: &SelectedFunction) -> bool {
    function.instructions().any(|instruction| {
        matches!(
            instruction.kind,
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_),
            }
        )
    })
}

#[derive(Default, Clone, Copy)]
pub(crate) struct PromoteAndSimplifyOptions<'a> {
    pub(crate) contracts: Option<&'a selected_instructions::SelectedProgramContracts>,
    pub(crate) search_policy: Option<crate::aegraph::dp_extract::SearchPolicy>,
}

#[cfg(test)]
pub(crate) fn promote_and_simplify(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), StructuralRewriteError> {
    let _ = promote_and_simplify_functions(
        functions,
        environment,
        PromoteAndSimplifyOptions::default(),
    )?;
    Ok(())
}

/// Runs `PackedVectorPromotion` without taking `SelectedFunction` snapshots
/// (which would bump `Arc` strong counts and trigger CoW clones on every
/// mutation), returning a fail-closed list of machines whose
/// `selected_value_ranges` must be invalidated.
pub(crate) fn promote_and_simplify_functions(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
    options: PromoteAndSimplifyOptions<'_>,
) -> Result<Vec<semantic_vocabulary::MachineId>, StructuralRewriteError> {
    let PromoteAndSimplifyOptions {
        contracts,
        search_policy,
    } = options;
    let keys = environment.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, environment).ok_or(
        StructuralRewriteError::UnsupportedTarget {
            optimization: optimization_core::Optimization::SelectedPackedVectorPromotion,
        },
    )?;
    let copy_row = constraint_row(environment, keys.copy_i64)?;
    if copy_row.operands.len() != 2 {
        return Err(StructuralRewriteError::MissingConstraint(keys.copy_i64));
    }
    let vec128_class = constraint_row(environment, packed_keys.add_reg)?.operands[2].class;
    let gpr64_class = copy_row.operands[0].class;
    let target_arch = environment.target().architecture;
    let aegraph_emit_rows = matches!(
        target_arch,
        target::Architecture::Aarch64 | target::Architecture::X86_64
    )
    .then(|| crate::aegraph::EmitRows::resolve(environment, &keys, target_arch))
    .flatten();
    encoded_scalar_specialization::specialize_encoded_scalar_codecs(
        functions,
        contracts,
        environment,
        &keys,
        gpr64_class,
    );
    use selected_instruction_analyses::auto_vectorize::LoopIsa;
    use target::X86TargetFeature;
    let entries = FunctionMachineContext::entry_features(
        functions,
        contracts,
        &[
            X86TargetFeature::Avx512vl,
            X86TargetFeature::Avx512f,
            X86TargetFeature::Avx512bw,
            X86TargetFeature::Avx512dq,
            X86TargetFeature::Avx2,
        ],
    );
    let contexts = || {
        (
            contracts.map(|program| MachineContexts::new(program, environment)),
            block_promotion::PromoteScratch::default(),
        )
    };
    let run = |(machines, promote_scratch): &mut (
        Option<MachineContexts<'_>>,
        block_promotion::PromoteScratch,
    ),
               (index, function): (usize, &mut SelectedFunction)| {
        let mut facts = PromotionFacts::default();
        let mut isa = LoopIsa::Unavailable;
        let admitted = if let (Some(program), Some(machines)) = (contracts, machines) {
            let Some(machine) = machines.for_function(function, entries[index]) else {
                facts.late_x86_rewrites = has_feature_probe(function);
                return Ok(facts);
            };
            facts.external_win64 = machine.is_external_win64();
            if is_checked_assembly_function(contracts, function.machine) {
                facts.late_x86_rewrites = has_feature_probe(function);
                return Ok(facts);
            }
            let deployment = machine.deployment_x86_features();
            facts.late_x86_rewrites = deployment.contains(X86TargetFeature::Avx512f)
                || deployment.contains(X86TargetFeature::Avx2)
                || deployment.contains(X86TargetFeature::Bmi2);
            if program.allows_auto_vectorization() {
                isa = LoopIsa::for_target(program.profile(), machine.deployment_x86_features());
                if slp::has_candidates(function) {
                    slp::pack(function, environment, &keys, machine, program.profile());
                    machine.refresh(function);
                    facts.may_have_mutated = true;
                }
            }
            Some((program, machine))
        } else {
            None
        };
        let ranges = contracts.and_then(|contracts| {
            crate::aegraph::EntryRanges::for_machine(contracts, function.machine)
        });
        let (promoted_mutated, cfg_is_acyclic) = promote_function(
            function,
            environment,
            &keys,
            &packed_keys,
            vec128_class,
            gpr64_class,
            PromotionMode::Explicit(ranges, admitted),
            search_policy,
            aegraph_emit_rows.as_ref(),
            promote_scratch,
        )?;
        facts.may_have_mutated |= promoted_mutated;
        // Inlining and packed promotion can expose a sign extension that
        // selection saw as a conversion helper. The original scalar path
        // remains responsible for the last partial vector.
        if isa != LoopIsa::Unavailable && !cfg_is_acyclic {
            use selected_instruction_analyses::auto_vectorize::{
                LoopPass, VectorizationError, vectorize_scalar_loops,
            };
            // Clone only the optional structural contract instead of `Arc::clone(&function.contracts)`
            // so `vectorize_scalar_loops` does not trigger a full CoW clone of the contract chunk.
            let structural = function.contracts.structural.clone();
            vectorize_scalar_loops(
                function,
                structural.as_ref(),
                LoopPass::PromotedConversions { isa },
                environment.target(),
                &keys,
                environment.constraints(),
            )
            .map_err(|error| match error {
                VectorizationError::MissingConstraint(key) => {
                    StructuralRewriteError::MissingConstraint(key)
                }
                VectorizationError::MalformedLoop => StructuralRewriteError::custody(),
            })?;
            facts.may_have_mutated = true;
        }
        // On AArch64, NEON is architecturally baseline; upgrade surviving scalar
        // `CopyBytes` loops to 64-byte NEON `VectorCopyBytes` in functions admitted
        // for opportunistic vector registers (interrupt handlers and no-vector
        // functions returned early above).
        if environment.target().architecture == target::Architecture::Aarch64
            && let Some(vector_copy_key) = keys.vector_copy_bytes
            && let Some(vector_copy_row) = environment.constraint(vector_copy_key)
        {
            let mut promoted_copy = false;
            for block in &mut function.blocks {
                for inst in &mut block.instructions {
                    if inst.kind == SelectedInstructionKind::CopyBytes {
                        inst.kind = SelectedInstructionKind::VectorCopyBytes;
                        inst.constraint = vector_copy_key;
                        inst.implicit_uses = (vector_copy_row.implicit_uses.as_slice()).into();
                        inst.implicit_defs = (vector_copy_row.implicit_defs.as_slice()).into();
                        inst.clobbers = (vector_copy_row.clobbers.as_slice()).into();
                        promoted_copy = true;
                    }
                }
            }
            facts.may_have_mutated |= promoted_copy;
        }
        // A probe can establish caller or local facts even in a function
        // that contains no candidate instruction of its own.
        facts.late_x86_rewrites |= contracts.is_some() && has_feature_probe(function);
        Ok(facts)
    };
    use worker_budget::prelude::*;
    // Balance promotion by the register rows its scratch tables consume.
    // Keep each worker's input and result slices contiguous and in plan order.
    let ranges = optimization_core::function_ranges::instruction_ranges(
        functions
            .iter()
            .map(|function| function.virtual_registers.len() + function.blocks.len()),
        worker_budget::current_workers(),
    );
    let mut facts: Vec<_> = (0..functions.len())
        .map(|_| PromotionFacts::default())
        .collect();
    let mut bodies = &mut functions[..];
    let mut output = &mut facts[..];
    let mut jobs = Vec::with_capacity(ranges.len());
    for (range, _) in ranges {
        let (batch, rest) = bodies.split_at_mut(range.len());
        bodies = rest;
        let (results, rest) = output.split_at_mut(range.len());
        output = rest;
        jobs.push((range, batch, results));
    }
    jobs.into_par_iter()
        .map(|(range, batch, results)| {
            let mut scratch = contexts();
            for ((index, function), result) in range.zip(batch).zip(results) {
                *result = run(&mut scratch, (index, function))?;
            }
            Ok(())
        })
        .collect::<Result<Vec<_>, StructuralRewriteError>>()?;
    let mut ran_late_x86 = false;
    if let Some(contracts) = contracts
        && environment.target().architecture == target::Architecture::X86_64
        && facts.iter().any(|function| function.late_x86_rewrites)
    {
        ran_late_x86 = true;
        let late_entries = FunctionMachineContext::entry_features(
            functions,
            Some(contracts),
            &[
                X86TargetFeature::Avx512f,
                X86TargetFeature::Avx512bw,
                X86TargetFeature::Avx2,
                X86TargetFeature::Bmi2,
            ],
        );
        zmm::promote_with_entries(functions, &late_entries, contracts, environment, &keys)?;
        promote_avx_byte_loops_with_entries(
            functions,
            &late_entries,
            Some(contracts),
            environment,
            &keys,
        );
        promote_bmi2_shifts_with_entries(
            functions,
            &late_entries,
            Some(contracts),
            environment,
            &keys,
        );
    }
    let ran_vzeroupper = facts.iter().any(|function| function.external_win64);
    insert_module_late_vzeroupper(functions, &facts, contracts, environment, &keys);
    let track_ranges = contracts
        .is_some_and(|contract_table| !contract_table.all_selected_value_ranges().is_empty());
    if !track_ranges {
        return Ok(Vec::new());
    }
    // Fail-closed: invalidate any machine whose body may have been touched by
    // codec specialization, main promotion, late x86 passes, or `VZeroUpper`.
    let has_encoded = |function: &SelectedFunction| {
        function.blocks.iter().any(|block| {
            block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                )
            })
        })
    };
    let changed = functions
        .iter()
        .zip(&facts)
        .filter(|(function, fact)| {
            fact.may_have_mutated || ran_late_x86 || ran_vzeroupper || has_encoded(function)
        })
        .map(|(function, _)| function.machine)
        .collect();
    Ok(changed)
}

#[derive(Default)]
struct BaselineScratch {
    definitions: slot_analysis::MultiDefScratch,
    multiple: selected_instructions::scratch::StampSet,
    slots: SlotMap<usize>,
    dce: cleanup::DceScratch,
}

#[cfg(test)]
fn run_baseline_dce(function: &mut SelectedFunction) {
    BaselineScratch::default().run_dce(function);
}

impl BaselineScratch {
    fn refresh_definitions(&mut self, function: &SelectedFunction) {
        self.multiple.clear();
        slot_analysis::visit_multi_def_vregs_with_scratch(
            function,
            &mut self.definitions,
            |register| {
                self.multiple.insert(register.0);
            },
        );
    }

    fn run_dce(&mut self, function: &mut SelectedFunction) {
        self.slots.clear();
        for slot in &function.local_storage_slots {
            self.slots.insert(slot.id, slot.byte_size as usize);
        }
        self.refresh_definitions(function);
        self.dce.run(
            function,
            cleanup::DceInputs {
                slot_sizes: &self.slots,
                non_escaping_slots: &FlatSet::new(),
                structural_edge_read_slots: &FlatMap::new(),
                allow_store_forwarding: false,
                run_dse: false,
            },
            &|register| self.multiple.contains(register.0),
            &|_| false,
        );
    }
}

pub(crate) fn normalize_baseline_addressing(
    program: &mut selected_instructions::SelectedProgram,
    environment: &ValidatedTargetRegisterEnvironment,
    selections: &optimization_core::OptimizationSelections,
) -> Result<(), StructuralRewriteError> {
    if !selections.contains(optimization_core::Optimization::SelectedScalarCleanup) {
        return Ok(());
    }
    if !matches!(
        environment.physical().model().architecture,
        target::Architecture::X86_64 | target::Architecture::Aarch64
    ) {
        return Ok(());
    }
    // When SelectedPackedVectorPromotion is selected, keep canonical
    // FrameAddress + Load/Store forms intact for SelectedAcyclicCallInlining,
    // local-slot scalar replacement, vector promotion, and dead local-store
    // elimination; promote_function folds addressing modes at the end of the
    // pass after all slot-level rewrites finish.
    if selections.contains(optimization_core::Optimization::SelectedPackedVectorPromotion) {
        return Ok(());
    }
    let keys = environment.selected_keys();
    let Some(gpr64_class) = environment
        .constraint(keys.materialize_i64)
        .and_then(|row| row.operands.first())
        .map(|operand| operand.class)
    else {
        return Ok(());
    };
    let normalize_scalar = selections.as_slice().iter().all(|rule| {
        matches!(
            rule,
            optimization_core::Optimization::SelectedScalarCleanup
                | optimization_core::Optimization::SelectedReductionReassociation
                | optimization_core::Optimization::SelectedPressureAwareScheduling
                | optimization_core::Optimization::AdvancedSpillRecovery
                | optimization_core::Optimization::RematerializationAlternatives
                | optimization_core::Optimization::SimultaneousObstructionCoverage
                | optimization_core::Optimization::SelectedBoundedExactExtraction
                | optimization_core::Optimization::SelectedPlacementRevisiting
                | optimization_core::Optimization::SelectedExtendedSearchBudget
                | optimization_core::Optimization::SelectedRegionLookback
        )
    });
    let allow_address_offset_fold =
        !selections.contains(optimization_core::Optimization::SelectedAddressOffsetFold);
    let contracts = std::sync::Arc::clone(&program.plan.contracts);
    use worker_budget::prelude::*;
    let scratch = || {
        (
            if_convert::IfConvertScratch::default(),
            crate::selected_rewrites::cfg_cleanup::CfgCleanupScratch::default(),
            BaselineScratch::default(),
            ScratchRows::default(),
            address_mode_fold::AddressFoldScratch::default(),
            address_cse::AddressCseScratch::default(),
            selected_instructions::compaction::CompactionScratch::default(),
            cleanup::ReconcileScratch::default(),
        )
    };
    // Mutate disjoint rows directly. The roster detaches only shared storage
    // when a validator has retained the original selection.
    let plan = std::sync::Arc::make_mut(&mut program.plan);
    let target_arch = environment.target().architecture;
    let is_aarch64 = target_arch == target::Architecture::Aarch64;
    let is_x86_64 = target_arch == target::Architecture::X86_64;
    let functions: Vec<_> = plan.functions.iter_mut().collect();
    let changes = functions.into_par_iter().map_init(scratch, |workspace, function| {
        let (
            if_convert_scratch,
            cfg_cleanup_scratch,
            baseline,
            mem_remap,
            address_fold_scratch,
            address_cse_scratch,
            compaction_scratch,
            reconcile_scratch,
        ) = workspace;
        let mut any_changed = false;
        if is_checked_assembly_function(Some(&contracts), function.machine) {
            return None;
        }
        let proved_value_ranges =
            crate::aegraph::EntryRanges::for_machine(&contracts, function.machine);
        let mut changed = false;
        baseline.refresh_definitions(function);
        if address_fold_scratch.fold_load_store_addressing_modes(
            function,
            environment,
            &keys,
            gpr64_class,
            &|register| baseline.multiple.contains(register.0),
            allow_address_offset_fold,
        ) {
            changed = true;
        }
        if is_aarch64
            && allow_address_offset_fold
            && address_cse::split_aarch64_large_address_offsets(function, environment)
        {
            changed = true;
        }
        mem_remap.clear();
        if changed {
            baseline.refresh_definitions(function);
        }
        if is_x86_64
            && address_mode_fold::fold_x86_scalar_memory_alu_operands_in(
                address_fold_scratch,
                function,
                environment,
                &keys,
                |register| baseline.multiple.contains(register.0),
                |load_id, consumer_id| {
                    let row = mem_remap.row(load_id);
                    row.clear();
                    row.push((true, consumer_id));
                },
            )
        {
            changed = true;
        }
        if is_aarch64 {
            for (old_id, entry) in
                cleanup::pair_aarch64_packed_128_frame_transfers(function, environment, &keys)
            {
                mem_remap.row(old_id).push(entry);
                changed = true;
            }
        }
        if changed {
            any_changed = true;
            baseline.run_dce(function);
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |id| mem_remap.get(&id),
                |_| false,
                reconcile_scratch,
            );
            selected_instructions::compaction::prune_dead_metadata_with_scratch(
                function,
                compaction_scratch,
            );
            selected_instructions::compaction::renumber_function_with_scratch(
                function,
                compaction_scratch,
            );
        }
        if normalize_scalar {
            let mut if_converted = false;
            for _ in 0..4 {
                // Both addressing cleanup and an earlier conversion can
                // invalidate the selector's register and block numbers.
                let ranges = proved_value_ranges
                    .filter(|_| !changed && !if_converted)
                    .and_then(crate::aegraph::EntryRanges::selected);
                if !if_convert::if_convert_diamonds_in(
                    function,
                    environment,
                    &keys,
                    gpr64_class,
                    if_convert::IfConvertOptions {
                        ranges,
                        // The baseline addressing path carries no publication facts.
                        publication: None,
                        scratch: Some(if_convert_scratch),
                    },
                ) {
                    break;
                }
                if_converted = true;
                selected_instructions::compaction::prune_dead_metadata_with_scratch(
                    function,
                    compaction_scratch,
                );
                crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                    function,
                    cfg_cleanup_scratch,
                );
                crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                    function,
                    cfg_cleanup_scratch,
                );
            }
            if if_converted {
                if_convert::fold_select_flag_reuse(function, environment, &keys);
                if ccmp::fold_select_chains_to_ccmp(function, environment, &keys) {
                    if_convert::fold_select_flag_reuse(function, environment, &keys);
                }
                baseline.run_dce(function);
                cleanup::reconcile_memory_accesses_with_scratch(
                    function,
                    |_| None,
                    |_| false,
                    reconcile_scratch,
                );
                selected_instructions::compaction::prune_dead_metadata_with_scratch(
                    function,
                    compaction_scratch,
                );
                cleanup::fuse_compare_zero_branches(function, environment, &keys);
                selected_instructions::compaction::renumber_function_with_scratch(
                    function,
                    compaction_scratch,
                );
                any_changed = true;
            }
            if loop_unroll::unroll_tiny_constant_loops(function, environment, &keys, gpr64_class) {
                baseline.run_dce(function);
                cleanup::reconcile_memory_accesses_with_scratch(
                    function,
                    |_| None,
                    |_| false,
                    reconcile_scratch,
                );
                selected_instructions::compaction::prune_dead_metadata_with_scratch(
                    function,
                    compaction_scratch,
                );
                selected_instructions::compaction::renumber_function_with_scratch(
                    function,
                    compaction_scratch,
                );
                any_changed = true;
            }
            let strength_reduced =
                strength_reduce::strength_reduce_constant_multiplies(
                    function,
                    environment,
                    &keys,
                    gpr64_class,
                ) | strength_reduce::fuse_shifted_alu_and_adds(
                    function,
                    environment,
                    &keys,
                    gpr64_class,
                ) | strength_reduce::fold_range_checks(function, environment, &keys, gpr64_class);
            if strength_reduced {
                baseline.run_dce(function);
                cleanup::reconcile_memory_accesses_with_scratch(
                    function,
                    |_| None,
                    |_| false,
                    reconcile_scratch,
                );
                selected_instructions::compaction::prune_dead_metadata_with_scratch(
                    function,
                    compaction_scratch,
                );
                selected_instructions::compaction::renumber_function_with_scratch(
                    function,
                    compaction_scratch,
                );
                any_changed = true;
            }
            if address_cse::cse_same_block_address_offsets_and_immediates_with_scratch(
                function,
                None,
                address_cse_scratch,
            ) {
                selected_instructions::compaction::prune_dead_metadata_with_scratch(
                    function,
                    compaction_scratch,
                );
                selected_instructions::compaction::renumber_function_with_scratch(
                    function,
                    compaction_scratch,
                );
                any_changed = true;
            }
            baseline.refresh_definitions(function);
            if licm::hoist_scalar_bits(function, environment, |register| {
                baseline.multiple.contains(register.0)
            }) {
                selected_instructions::compaction::renumber_function_with_scratch(
                    function,
                    compaction_scratch,
                );
                any_changed = true;
            }
            if cleanup::eliminate_redundant_extensions(
                function,
                environment,
                &keys,
                |register| baseline.multiple.contains(register.0),
                proved_value_ranges,
            ) {
                baseline.run_dce(function);
                cleanup::reconcile_memory_accesses_with_scratch(
                    function,
                    |_| None,
                    |_| false,
                    reconcile_scratch,
                );
                selected_instructions::compaction::prune_dead_metadata_with_scratch(
                    function,
                    compaction_scratch,
                );
                selected_instructions::compaction::renumber_function_with_scratch(
                    function,
                    compaction_scratch,
                );
                any_changed = true;
            }
        }
        if byte_store_fusion::fuse_with_scratch(function, environment, &keys, baseline)
            | (is_aarch64
                && pair_memory::pair_aarch64_loads_and_stores(function, environment, &keys))
        {
            selected_instructions::compaction::prune_dead_metadata_with_scratch(
                function,
                compaction_scratch,
            );
            selected_instructions::compaction::renumber_function_with_scratch(
                function,
                compaction_scratch,
            );
            any_changed = true;
        }
        (any_changed && proved_value_ranges.and_then(crate::aegraph::EntryRanges::selected).is_some()).then_some(function.machine)
    }).collect_vec();
    let mut changed: Vec<_> = changes.into_iter().flatten().collect();
    if !changed.is_empty() {
        changed.sort_unstable();
        plan.contracts = std::sync::Arc::new(contracts.without_selected_value_ranges_for(&changed));
    }
    Ok(())
}

#[path = "vectors/aarch64_bitops_pack.rs"]
mod aarch64_bitops_pack;
#[path = "addressing/address_cse.rs"]
mod address_cse;
#[path = "addressing/address_mode_fold.rs"]
mod address_mode_fold;
#[path = "addressing/byte_store_fusion.rs"]
mod byte_store_fusion;
#[path = "control_flow/ccmp.rs"]
mod ccmp;
#[path = "cleanup/cleanup.rs"]
pub(crate) mod cleanup;
#[path = "cleanup/cleanup_passes/cleanup_passes.rs"]
mod cleanup_passes;
#[path = "scalar/encoded_scalar_specialization.rs"]
mod encoded_scalar_specialization;
#[path = "control_flow/flag_reuse.rs"]
mod flag_reuse;
mod flat_collections;
#[path = "control_flow/if_convert.rs"]
mod if_convert;
#[path = "cleanup/licm/licm.rs"]
mod licm;
#[path = "control_flow/literal_speculation.rs"]
mod literal_speculation;
#[path = "control_flow/loop_unroll.rs"]
mod loop_unroll;
#[path = "addressing/pair_memory.rs"]
mod pair_memory;
mod x86_forms;
pub(crate) use x86_forms::{
    select_x86_forms, select_x86_forms_for_function, select_x86_forms_in_place,
};
#[path = "scalar/scalar_immediates.rs"]
mod scalar_immediates;
mod slot_analysis;
#[path = "scalar/strength_reduce/strength_reduce.rs"]
mod strength_reduce;
mod vec256_promotion {
    use super::SelectedInstructionKind;

    pub(super) fn is_vec256_instruction(kind: &SelectedInstructionKind) -> bool {
        kind.vector_metadata().is_some_and(|metadata| {
            metadata.width_bits == selected_instructions::VectorWidthBits::Bits256
        })
    }
}
#[path = "vectors/structure_transpose.rs"]
mod structure_transpose;
#[path = "vectors/zmm.rs"]
mod zmm;

#[cfg(test)]
use cleanup::dce_and_copy_prop;
use cleanup::{
    integer_value_to_u64, is_pure_provenance, make_operands, reconcile_memory_accesses_with,
};
pub(super) use flat_collections::ScratchArena;
use flat_collections::{
    FlatMap, FlatSet, InstMap, InstSet, ScratchRows, SlotMap, VregMap, VregSet,
};
#[cfg(test)]
use slot_analysis::analyze_non_escaping_slots;
use slot_analysis::{collect_multi_def_vregs, max_used_value_id};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PtrOrigin {
    Local {
        slot: LocalStorageSlotId,
        offset: u32,
    },
}

pub(super) fn collect_block_local_ptrs(
    instructions: &[SelectedInstruction],
    is_local_slot: impl Fn(LocalStorageSlotId) -> bool,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> StampMap<PtrOrigin> {
    let mut ptrs = StampMap::new();
    for instruction in instructions {
        // Local-pointer tracking recognizes only FrameAddress/CopyI64/AddressOffset.
        if let SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } = &instruction.kind
            && is_local_slot(*slot)
        {
            if let Some(destination) = instruction
                .operands
                .first()
                .map(|operand| operand.virtual_register)
                && !is_multi_def(destination)
            {
                ptrs.insert(
                    destination.0,
                    PtrOrigin::Local {
                        slot: *slot,
                        offset: *byte_offset,
                    },
                );
            }
        } else if let SelectedInstructionKind::CopyI64 = &instruction.kind
            && instruction.operands.len() == 2
        {
            let destination = instruction.operands[1].virtual_register;
            if !is_multi_def(destination)
                && let Some(&orig) = ptrs.get(instruction.operands[0].virtual_register.0)
            {
                ptrs.insert(destination.0, orig);
            }
        } else if let SelectedInstructionKind::AddressOffset { byte_offset } = &instruction.kind
            && instruction.operands.len() == 2
        {
            let destination = instruction.operands[1].virtual_register;
            if !is_multi_def(destination)
                && let Some(PtrOrigin::Local { slot, offset }) = ptrs
                    .get(instruction.operands[0].virtual_register.0)
                    .copied()
                && let Some(sum) = offset.checked_add(*byte_offset)
            {
                ptrs.insert(destination.0, PtrOrigin::Local { slot, offset: sum });
            }
        }
    }
    ptrs
}

pub(super) fn is_call_like_inst(kind: &SelectedInstructionKind) -> bool {
    kind.is_call_or_barrier()
}

pub(super) fn register_op_purity(kind: &SelectedInstructionKind) -> Option<bool> {
    kind.is_pure_dce_eligible()
}

pub(super) fn direct_frame_access(
    kind: &SelectedInstructionKind,
) -> Option<(FrameStorageSlotId, bool, u32, usize)> {
    kind.direct_frame_access()
}

pub(super) fn pointer_access(kind: &SelectedInstructionKind) -> Option<(bool, u32, usize)> {
    kind.pointer_access()
}

/// Non-temporal streaming stores (`movntdq` / `stnp`) are explicitly authored
/// to bypass caches and commit to memory (including cryptographic secret
/// zeroization). They must remain externally observable and never be deleted
/// by dead-store elimination or promoted away as private local storage.
pub(super) fn is_streaming_store(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::PackedStore128Streaming { .. }
            | SelectedInstructionKind::PackedStore128Pair {
                streaming: true,
                ..
            }
    )
}

pub(super) fn is_obligation_memory_role(role: &SelectedMemoryAccessRole) -> bool {
    match role {
        SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSequence { .. }
        | SelectedMemoryAccessRole::ReadByteSequence { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. } => true,
        SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::WritePlace
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::WriteBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::WriteBackingSpan
        | SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::WriteLocal { .. }
        | SelectedMemoryAccessRole::AddressLocal { .. }
        | SelectedMemoryAccessRole::WriteOutgoing { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
    }
}

pub(super) fn is_unconstrained_coalesce_inst(instruction: &SelectedInstruction) -> bool {
    !instruction.provenance.has_any_obligations()
        && instruction.implicit_uses.is_empty()
        && instruction.implicit_defs.is_empty()
        && instruction.clobbers.is_empty()
        && instruction.operands.iter().all(|operand| {
            operand.fixed_view.is_none()
                && operand.tied_to.is_none()
                && (operand.access == RegisterOperandAccess::Def || !operand.early_clobber)
        })
}

#[cfg(test)]
#[path = "tests/fixtures.rs"]
mod fixtures;
#[cfg(test)]
mod tests;

mod block_promotion;
mod movemask;
mod vzeroupper;
mod ymm_flow;

use block_promotion::{
    PackedRegKeys, PromotionMode, alloc_value_id, constraint_row, packed_op_spec,
    promote_avx_byte_loops_with_entries, promote_bmi2_shifts_with_entries, promote_function,
};
#[cfg(test)]
use block_promotion::{promote_avx_byte_loops, promote_bmi2_shifts};
use movemask::fuse_movemask_bitwise_ops;
use vzeroupper::insert_module_late_vzeroupper;
#[cfg(test)]
use vzeroupper::{VZeroUpperTarget, insert_late_vzeroupper};
#[allow(unused_imports)]
pub(crate) use ymm_flow::{
    UpperYmmState, VZeroUpperVerificationError, verify_path_sensitive_vzeroupper,
};
use ymm_flow::{
    build_block_index_map, build_vec256_vreg_table, compute_upper_ymm_states, direct_call_target,
    instruction_dirties_upper_ymm, is_indirect_callable_call, needs_vzeroupper_before_inst,
    propagate_dirty_ymm_backward_bfs, propagate_foreign_returns_forward_bfs, wide_vector_operation,
};

pub(crate) use encoded_scalar_specialization::{
    EncodedScalarAnalyzeScratch, EncodedScalarObservation, EncodedScalarPlan,
    observe_encoded_scalar_function, solve_encoded_scalar_plan,
};
pub(crate) use vzeroupper::{
    VZeroUpperFunctionSummary, VZeroUpperPlan, summarize_vzeroupper_function,
};

pub(crate) struct PackedPromotionConfig {
    pub(crate) keys: SelectedConstraintKeys,
    pub(crate) packed_keys: PackedRegKeys,
    pub(crate) vec128_class: RegisterClassId,
    pub(crate) gpr64_class: RegisterClassId,
}

impl PackedPromotionConfig {
    pub(crate) fn new(
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Result<Self, StructuralRewriteError> {
        let keys = environment.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, environment).ok_or(
            StructuralRewriteError::UnsupportedTarget {
                optimization: optimization_core::Optimization::SelectedPackedVectorPromotion,
            },
        )?;
        let copy_row = constraint_row(environment, keys.copy_i64)?;
        if copy_row.operands.len() != 2 {
            return Err(StructuralRewriteError::MissingConstraint(keys.copy_i64));
        }
        let vec128_class = constraint_row(environment, packed_keys.add_reg)?.operands[2].class;
        let gpr64_class = copy_row.operands[0].class;
        Ok(Self {
            keys,
            packed_keys,
            vec128_class,
            gpr64_class,
        })
    }
}

#[derive(Default)]
pub(crate) struct BaselineAddressingScratch {
    if_convert: if_convert::IfConvertScratch,
    cfg_cleanup: crate::selected_rewrites::cfg_cleanup::CfgCleanupScratch,
    baseline: BaselineScratch,
    mem_remap: ScratchRows<SelectedInstructionId, (bool, SelectedInstructionId)>,
    address_fold: address_mode_fold::AddressFoldScratch,
    address_cse: address_cse::AddressCseScratch,
}

#[derive(Default)]
pub(crate) struct PackedPromotionWorkerScratch {
    promote: block_promotion::PromoteScratch,
}

/// Runs `normalize_baseline_addressing` for a single streamed function.
/// Returns `true` if `function` was mutated (invalidating its `SelectedValueRanges`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn normalize_baseline_addressing_one(
    function: &mut SelectedFunction,
    contracts: &selected_instructions::SelectedProgramContracts,
    selected_value_ranges: Option<&selected_instructions::SelectedValueRanges>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    normalize_scalar: bool,
    allow_address_offset_fold: bool,
    scratch: &mut BaselineAddressingScratch,
) -> bool {
    if is_checked_assembly_function(Some(contracts), function.machine) {
        return false;
    }
    let BaselineAddressingScratch {
        if_convert: if_convert_scratch,
        cfg_cleanup: cfg_cleanup_scratch,
        baseline,
        mem_remap,
        address_fold: address_fold_scratch,
        address_cse: address_cse_scratch,
    } = scratch;
    let proved_value_ranges = crate::aegraph::EntryRanges::for_streamed_machine(
        contracts,
        function.machine,
        selected_value_ranges,
    );
    let mut any_changed = false;
    let mut changed = false;
    baseline.refresh_definitions(function);
    if address_fold_scratch.fold_load_store_addressing_modes(
        function,
        environment,
        keys,
        gpr64_class,
        &|register| baseline.multiple.contains(register.0),
        allow_address_offset_fold,
    ) {
        changed = true;
    }
    if allow_address_offset_fold
        && address_cse::split_aarch64_large_address_offsets(function, environment)
    {
        changed = true;
    }
    mem_remap.clear();
    if changed {
        baseline.refresh_definitions(function);
    }
    if address_mode_fold::fold_x86_scalar_memory_alu_operands_in(
        address_fold_scratch,
        function,
        environment,
        keys,
        |register| baseline.multiple.contains(register.0),
        |load_id, consumer_id| {
            let row = mem_remap.row(load_id);
            row.clear();
            row.push((true, consumer_id));
        },
    ) {
        changed = true;
    }
    for (old_id, entry) in
        cleanup::pair_aarch64_packed_128_frame_transfers(function, environment, keys)
    {
        mem_remap.row(old_id).push(entry);
        changed = true;
    }
    if changed {
        any_changed = true;
        baseline.run_dce(function);
        reconcile_memory_accesses_with(function, |id| mem_remap.get(&id), |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
    }
    if normalize_scalar {
        let mut if_converted = false;
        for _ in 0..4 {
            let ranges = proved_value_ranges
                .filter(|_| !changed && !if_converted)
                .and_then(crate::aegraph::EntryRanges::selected);
            if !if_convert::if_convert_diamonds_in(
                function,
                environment,
                keys,
                gpr64_class,
                if_convert::IfConvertOptions {
                    ranges,
                    publication: None,
                    scratch: Some(if_convert_scratch),
                },
            ) {
                break;
            }
            if_converted = true;
            prune_dead_metadata(function);
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
            crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        }
        if if_converted {
            if_convert::fold_select_flag_reuse(function, environment, keys);
            if ccmp::fold_select_chains_to_ccmp(function, environment, keys) {
                if_convert::fold_select_flag_reuse(function, environment, keys);
            }
            baseline.run_dce(function);
            reconcile_memory_accesses_with(function, |_| None, |_| false);
            prune_dead_metadata(function);
            cleanup::fuse_compare_zero_branches(function, environment, keys);
            renumber_function(function);
            any_changed = true;
        }
        if loop_unroll::unroll_tiny_constant_loops(function, environment, keys, gpr64_class) {
            baseline.run_dce(function);
            reconcile_memory_accesses_with(function, |_| None, |_| false);
            prune_dead_metadata(function);
            renumber_function(function);
            any_changed = true;
        }
        let strength_reduced =
            strength_reduce::strength_reduce_constant_multiplies(
                function,
                environment,
                keys,
                gpr64_class,
            ) | strength_reduce::fuse_shifted_alu_and_adds(
                function,
                environment,
                keys,
                gpr64_class,
            ) | strength_reduce::fold_range_checks(function, environment, keys, gpr64_class);
        if strength_reduced {
            baseline.run_dce(function);
            reconcile_memory_accesses_with(function, |_| None, |_| false);
            prune_dead_metadata(function);
            renumber_function(function);
            any_changed = true;
        }
        if address_cse::cse_same_block_address_offsets_and_immediates_with_scratch(
            function,
            None,
            address_cse_scratch,
        ) {
            prune_dead_metadata(function);
            renumber_function(function);
            any_changed = true;
        }
        baseline.refresh_definitions(function);
        if licm::hoist_scalar_bits(function, environment, |register| {
            baseline.multiple.contains(register.0)
        }) {
            renumber_function(function);
            any_changed = true;
        }
        if cleanup::eliminate_redundant_extensions(
            function,
            environment,
            keys,
            |register| baseline.multiple.contains(register.0),
            proved_value_ranges,
        ) {
            baseline.run_dce(function);
            reconcile_memory_accesses_with(function, |_| None, |_| false);
            prune_dead_metadata(function);
            renumber_function(function);
            any_changed = true;
        }
    }
    if byte_store_fusion::fuse_with_scratch(function, environment, keys, baseline)
        | pair_memory::pair_aarch64_loads_and_stores(function, environment, keys)
    {
        prune_dead_metadata(function);
        renumber_function(function);
        any_changed = true;
    }
    any_changed
}

pub(crate) struct StreamedPromotionOutcome {
    pub(crate) external_win64: bool,
    pub(crate) late_x86_rewrites: bool,
    pub(crate) may_have_mutated: bool,
}

/// Runs main packed-vector promotion, conversion loop vectorization, AArch64 NEON
/// bulk-copy upgrade, and late x86 passes (`zmm`, AVX byte loops, BMI2 shifts) for
/// a single streamed function.
#[allow(clippy::too_many_arguments)]
pub(crate) fn promote_and_simplify_one_function(
    function: &mut SelectedFunction,
    entry_features: target::X86FeatureSet,
    late_x86_entry_features: target::X86FeatureSet,
    run_late_x86: bool,
    contracts: &selected_instructions::SelectedProgramContracts,
    selected_value_ranges: Option<&selected_instructions::SelectedValueRanges>,
    config: &PackedPromotionConfig,
    environment: &ValidatedTargetRegisterEnvironment,
    search_policy: Option<crate::aegraph::dp_extract::SearchPolicy>,
    aegraph_emit_rows: Option<&crate::aegraph::EmitRows<'_>>,
    machines: &mut MachineContexts<'_>,
    scratch: &mut PackedPromotionWorkerScratch,
) -> Result<StreamedPromotionOutcome, StructuralRewriteError> {
    use selected_instruction_analyses::auto_vectorize::LoopIsa;
    use target::X86TargetFeature;
    let mut outcome = StreamedPromotionOutcome {
        external_win64: false,
        late_x86_rewrites: false,
        may_have_mutated: false,
    };
    let mut isa = LoopIsa::Unavailable;
    let admitted = {
        let Some(machine) = machines.for_function(function, entry_features) else {
            outcome.late_x86_rewrites = has_feature_probe(function);
            return Ok(outcome);
        };
        outcome.external_win64 = machine.is_external_win64();
        if is_checked_assembly_function(Some(contracts), function.machine) {
            outcome.late_x86_rewrites = has_feature_probe(function);
            return Ok(outcome);
        }
        let deployment = machine.deployment_x86_features();
        outcome.late_x86_rewrites = deployment.contains(X86TargetFeature::Avx512f)
            || deployment.contains(X86TargetFeature::Avx2)
            || deployment.contains(X86TargetFeature::Bmi2);
        if contracts.allows_auto_vectorization() {
            isa = LoopIsa::for_target(contracts.profile(), machine.deployment_x86_features());
            if slp::has_candidates(function) {
                slp::pack(
                    function,
                    environment,
                    &config.keys,
                    machine,
                    contracts.profile(),
                );
                machine.refresh(function);
                outcome.may_have_mutated = true;
            }
        }
        Some((contracts, machine))
    };
    let ranges = crate::aegraph::EntryRanges::for_streamed_machine(
        contracts,
        function.machine,
        selected_value_ranges,
    );
    let (promoted_mutated, cfg_is_acyclic) = promote_function(
        function,
        environment,
        &config.keys,
        &config.packed_keys,
        config.vec128_class,
        config.gpr64_class,
        PromotionMode::Explicit(ranges, admitted),
        search_policy,
        aegraph_emit_rows,
        &mut scratch.promote,
    )?;
    outcome.may_have_mutated |= promoted_mutated;
    if isa != LoopIsa::Unavailable && !cfg_is_acyclic {
        use selected_instruction_analyses::auto_vectorize::{
            LoopPass, VectorizationError, vectorize_scalar_loops,
        };
        let structural = function.contracts.structural.clone();
        vectorize_scalar_loops(
            function,
            structural.as_ref(),
            LoopPass::PromotedConversions { isa },
            environment.target(),
            &config.keys,
            environment.constraints(),
        )
        .map_err(|error| match error {
            VectorizationError::MissingConstraint(key) => {
                StructuralRewriteError::MissingConstraint(key)
            }
            VectorizationError::MalformedLoop => StructuralRewriteError::custody(),
        })?;
        outcome.may_have_mutated = true;
    }
    if environment.target().architecture == target::Architecture::Aarch64
        && let Some(vector_copy_key) = config.keys.vector_copy_bytes
        && let Some(vector_copy_row) = environment.constraint(vector_copy_key)
    {
        let mut promoted_copy = false;
        for block in &mut function.blocks {
            for inst in &mut block.instructions {
                if inst.kind == SelectedInstructionKind::CopyBytes {
                    inst.kind = SelectedInstructionKind::VectorCopyBytes;
                    inst.constraint = vector_copy_key;
                    inst.implicit_uses = (vector_copy_row.implicit_uses.as_slice()).into();
                    inst.implicit_defs = (vector_copy_row.implicit_defs.as_slice()).into();
                    inst.clobbers = (vector_copy_row.clobbers.as_slice()).into();
                    promoted_copy = true;
                }
            }
        }
        outcome.may_have_mutated |= promoted_copy;
    }
    outcome.late_x86_rewrites |= has_feature_probe(function);
    if run_late_x86 && environment.target().architecture == target::Architecture::X86_64 {
        zmm::promote_with_entries(
            std::slice::from_mut(function),
            std::slice::from_ref(&late_x86_entry_features),
            contracts,
            environment,
            &config.keys,
        )?;
        promote_avx_byte_loops_with_entries(
            std::slice::from_mut(function),
            std::slice::from_ref(&late_x86_entry_features),
            Some(contracts),
            environment,
            &config.keys,
        );
        promote_bmi2_shifts_with_entries(
            std::slice::from_mut(function),
            std::slice::from_ref(&late_x86_entry_features),
            Some(contracts),
            environment,
            &config.keys,
        );
        outcome.may_have_mutated = true;
    }
    Ok(outcome)
}

#[cfg(test)]
#[path = "tests/cfg_analysis_tests.rs"]
mod cfg_analysis_tests;
