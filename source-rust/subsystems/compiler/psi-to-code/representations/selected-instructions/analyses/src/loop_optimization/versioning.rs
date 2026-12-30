// `SelectedLoopVersioning` break-even cost planner and ISA dispatch hierarchy.
//
// Mechanism:
// Given a candidate widened loop requiring `required_feature` (for example
// `X86TargetFeature::Avx2`), we consult the function's `FeatureAvailability`
// must-analysis and `TargetCpuFeaturePolicies` in strict priority order:
//   1. `Disabled` or foreign-architecture feature -> fail closed (`Refused`).
//   2. Non-positive predicted per-group savings (`wide >= narrow`) -> `Refused`.
//   3. `Guaranteed` build policy -> `StaticGuaranteed` (0 dispatch overhead).
//   4. Dominating runtime `cpu_supports(feature)` guard proven by
//      `FeatureAvailability::is_available_at_block(loop_header, feature)` ->
//      `ReusedDominatingGuard` (0 extra dispatch overhead).
//   5. Unguarded `Runtime` loop -> compute exact break-even trip threshold:
//        `minimum_groups = ceil((probe + dispatch + setup + boundary) / savings_per_group)`
//      If a compile-time trip count is known and `< minimum_groups`, refuse
//      fail-closed (`TripCountBelowBreakEven`); otherwise emit
//      `RuntimeVersioned { feature, minimum_groups, ... }`.
//
// Scope boundary:
// This module computes deterministic versioning plans and trip-count guards.
// It does not rewrite `SelectedFunction` CFGs or emit `vzeroupper` instructions.

use crate::feature_availability::FeatureAvailability;
use selected_instructions::SelectedBlockId;
use target::{CpuFeature, CpuFeaturePolicy};

/// One-time dispatch and boundary overhead (in quarter-cycles) for runtime
/// multiversioning an unguarded loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VersioningCostBreakdown {
    /// Cached feature-bit load/test cost before loop entry (quarter-cycles).
    pub probe_quarter_cycles: u32,
    /// Conditional dispatch branch cost (quarter-cycles).
    pub dispatch_branch_quarter_cycles: u32,
    /// One-time widened-loop setup (hoisted broadcasts, end-pointer calculation).
    pub setup_quarter_cycles: u32,
    /// Path-sensitive exit boundary cost (e.g. `vzeroupper` on AVX2 exit path).
    pub boundary_quarter_cycles: u32,
}

impl VersioningCostBreakdown {
    /// Conservative x86-64 AVX2 runtime versioning overhead:
    /// ~2 cycles cached probe + ~1 cycle branch + ~2 cycles setup + ~3 cycles `vzeroupper`
    /// = 8 cycles = 32 quarter-cycles.
    pub const X86_AVX2_DEFAULT: Self = Self {
        probe_quarter_cycles: 8,
        dispatch_branch_quarter_cycles: 4,
        setup_quarter_cycles: 8,
        boundary_quarter_cycles: 12,
    };

    pub const fn total_overhead_quarter_cycles(self) -> u32 {
        self.probe_quarter_cycles
            .saturating_add(self.dispatch_branch_quarter_cycles)
            .saturating_add(self.setup_quarter_cycles)
            .saturating_add(self.boundary_quarter_cycles)
    }
}

/// Reason why `SelectedLoopVersioning` refused to version or widen a loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VersioningRefusalReason {
    /// The required CPU feature (or a prerequisite) is `Disabled` by build policy.
    FeatureDisabled,
    /// The required CPU feature does not belong to the target architecture.
    ForeignFeature,
    /// The widened candidate does not reduce quarter-cycles per group vs narrow baseline.
    NonPositiveSavings,
    /// A compile-time known trip count is strictly below the break-even threshold.
    TripCountBelowBreakEven {
        known_groups: u64,
        minimum_groups: u64,
    },
    /// The widened candidate was rejected as infeasible by Tier-2 register legality.
    WideCandidateInfeasible,
}

/// Dispatch strategy produced by `plan_loop_versioning`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VersioningDispatchPlan {
    /// Feature is statically `Guaranteed` by target build policy; zero dispatch overhead.
    StaticGuaranteed,
    /// Loop header is dominated by an existing `cpu_supports` guard; zero extra dispatch.
    ReusedDominatingGuard,
    /// Emit an outer runtime feature probe + trip-count guard (`groups >= minimum_groups`)
    /// with a path-sensitive exit boundary (e.g. `vzeroupper` on the widened path only).
    RuntimeVersioned {
        feature: CpuFeature,
        minimum_groups: u64,
        overhead_quarter_cycles: u32,
        savings_per_group_quarter_cycles: u32,
    },
    /// Do not widen or version this loop.
    Refused(VersioningRefusalReason),
}

impl VersioningDispatchPlan {
    pub const fn dispatch_overhead_quarter_cycles(self) -> u32 {
        match self {
            Self::StaticGuaranteed | Self::ReusedDominatingGuard | Self::Refused(_) => 0,
            Self::RuntimeVersioned {
                overhead_quarter_cycles,
                ..
            } => overhead_quarter_cycles,
        }
    }

    pub const fn allows_widening(self) -> bool {
        match self {
            Self::StaticGuaranteed
            | Self::ReusedDominatingGuard
            | Self::RuntimeVersioned { .. } => true,
            Self::Refused(_) => false,
        }
    }
}

/// Compute the dispatch and break-even versioning plan for widening a loop at
/// `loop_header` that requires `required_feature`.
pub fn plan_loop_versioning(
    availability: &FeatureAvailability,
    loop_header: SelectedBlockId,
    required_feature: CpuFeature,
    narrow_quarter_cycles_per_group: u32,
    wide_quarter_cycles_per_group: u32,
    wide_candidate_feasible: bool,
    known_trip_groups: Option<u64>,
    overhead: VersioningCostBreakdown,
) -> VersioningDispatchPlan {
    // 1. Honor build feature policy first (fail closed on Disabled or foreign architecture).
    let policy = match availability.policies().policy(required_feature) {
        Some(CpuFeaturePolicy::Disabled) => {
            return VersioningDispatchPlan::Refused(VersioningRefusalReason::FeatureDisabled);
        }
        None => {
            return VersioningDispatchPlan::Refused(VersioningRefusalReason::ForeignFeature);
        }
        Some(policy) => policy,
    };

    // 2. Reject infeasible wide candidates before considering dispatch.
    if !wide_candidate_feasible {
        return VersioningDispatchPlan::Refused(VersioningRefusalReason::WideCandidateInfeasible);
    }

    // 3. Require strictly positive per-group savings.
    let savings_per_group_quarter_cycles =
        narrow_quarter_cycles_per_group.saturating_sub(wide_quarter_cycles_per_group);
    if savings_per_group_quarter_cycles == 0 {
        return VersioningDispatchPlan::Refused(VersioningRefusalReason::NonPositiveSavings);
    }

    // 4. Static build guarantee -> zero dispatch overhead.
    if matches!(policy, CpuFeaturePolicy::Guaranteed) {
        return VersioningDispatchPlan::StaticGuaranteed;
    }

    // 5. Dominating runtime `cpu_supports` guard -> zero extra dispatch overhead.
    if availability.is_available_at_block(loop_header, required_feature) {
        return VersioningDispatchPlan::ReusedDominatingGuard;
    }

    // 6. Unguarded runtime loop -> break-even trip-count threshold.
    let overhead_quarter_cycles = overhead.total_overhead_quarter_cycles();
    let minimum_groups =
        u64::from(overhead_quarter_cycles.div_ceil(savings_per_group_quarter_cycles)).max(1);
    if let Some(known_groups) = known_trip_groups
        && known_groups < minimum_groups
    {
        return VersioningDispatchPlan::Refused(VersioningRefusalReason::TripCountBelowBreakEven {
            known_groups,
            minimum_groups,
        });
    }

    VersioningDispatchPlan::RuntimeVersioned {
        feature: required_feature,
        minimum_groups,
        overhead_quarter_cycles,
        savings_per_group_quarter_cycles,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::feature_availability::analyze_feature_availability;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        RegisterOperation, SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        SelectedOperand, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::{
        Aarch64TargetFeature, TargetProfile, X86FeatureSet, X86TargetFeature,
        target_cpu_feature_policies,
    };
    use target_vocabulary::TerminalPsiProvenance;

    fn guarded_and_unguarded_function() -> SelectedFunction {
        let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let empty_prov = || {
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: Vec::new(),
                edges: Vec::new(),
                work: Vec::new(),
                obligations: Vec::new(),
                values: Vec::new(),
            })
        };
        let inst = |id, kind, operands| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: empty_prov(),
        };
        let make_operand = |operand_index, register, access| SelectedOperand {
            operand: operand_index,
            virtual_register: VirtualRegisterId(register),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let succ = |target| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(u64::from(target) + 1).unwrap()),
            block: SelectedBlockId(target),
            source_target: BlockId::new(u64::from(target) + 1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let ret = |id| SelectedTerminator::Return {
            instruction: inst(id, SelectedInstructionKind::ReturnUnit, Default::default()),
            psi_return_edge: EdgeId::new(99).unwrap(),
        };

        // bb0: probe AVX2 -> bb1 (guarded loop header), bb2 (unguarded loop header)
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: std::sync::Arc::from([]),
                    edges: std::sync::Arc::from([]),
                },
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_ty,
                    class: RegisterClassId(0),
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                }],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![inst(
                        0,
                        SelectedInstructionKind::RegisterAccess {
                            operation: RegisterOperation::CpuFeatureProbe(avx2),
                        },
                        vec![make_operand(0, 0, RegisterOperandAccess::Def)].into(),
                    )],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: inst(
                            1,
                            SelectedInstructionKind::BranchIfNonZeroI64,
                            vec![make_operand(0, 0, RegisterOperandAccess::Use)].into(),
                        ),
                        when_nonzero: succ(1),
                        when_zero: succ(2),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: ret(2),
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: Vec::new(),
                    terminator: ret(3),
                },
            ]),
        }
    }

    #[test]
    fn dominating_guard_costs_zero_dispatch_and_unguarded_uses_exact_break_even_threshold() {
        let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);
        let function = guarded_and_unguarded_function();
        let baseline_policies =
            target_cpu_feature_policies(TargetProfile::LinuxX64, X86FeatureSet::EMPTY, &[])
                .unwrap()
                .unwrap();
        let availability = analyze_feature_availability(&function, baseline_policies);

        // Guarded bb1 reuses dominating cpu_supports(Avx2) guard -> 0 dispatch overhead!
        let guarded_plan = plan_loop_versioning(
            &availability,
            SelectedBlockId(1),
            avx2,
            40,
            24,
            true,
            Some(1),
            VersioningCostBreakdown::X86_AVX2_DEFAULT,
        );
        assert_eq!(guarded_plan, VersioningDispatchPlan::ReusedDominatingGuard);
        assert_eq!(guarded_plan.dispatch_overhead_quarter_cycles(), 0);
        assert!(guarded_plan.allows_widening());

        // Unguarded bb2: overhead = 32 q4, savings = 40 - 24 = 16 q4/group -> min_groups = ceil(32/16) = 2.
        let short_plan = plan_loop_versioning(
            &availability,
            SelectedBlockId(2),
            avx2,
            40,
            24,
            true,
            Some(1),
            VersioningCostBreakdown::X86_AVX2_DEFAULT,
        );
        assert_eq!(
            short_plan,
            VersioningDispatchPlan::Refused(VersioningRefusalReason::TripCountBelowBreakEven {
                known_groups: 1,
                minimum_groups: 2,
            })
        );
        assert!(!short_plan.allows_widening());

        let runtime_plan = plan_loop_versioning(
            &availability,
            SelectedBlockId(2),
            avx2,
            40,
            24,
            true,
            None,
            VersioningCostBreakdown::X86_AVX2_DEFAULT,
        );
        assert_eq!(
            runtime_plan,
            VersioningDispatchPlan::RuntimeVersioned {
                feature: avx2,
                minimum_groups: 2,
                overhead_quarter_cycles: 32,
                savings_per_group_quarter_cycles: 16,
            }
        );
        assert_eq!(runtime_plan.dispatch_overhead_quarter_cycles(), 32);
    }

    #[test]
    fn disabled_foreign_guaranteed_and_non_positive_savings_follow_strict_policy_order() {
        let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);
        let neon = CpuFeature::Aarch64(Aarch64TargetFeature::Neon);
        let function = guarded_and_unguarded_function();

        // Disabled AVX2 must refuse even inside the probed bb1 branch.
        let disabled_policies = target_cpu_feature_policies(
            TargetProfile::LinuxX64,
            X86FeatureSet::EMPTY,
            &[(avx2, CpuFeaturePolicy::Disabled)],
        )
        .unwrap()
        .unwrap();
        let disabled_avail = analyze_feature_availability(&function, disabled_policies);
        assert_eq!(
            plan_loop_versioning(
                &disabled_avail,
                SelectedBlockId(1),
                avx2,
                40,
                20,
                true,
                None,
                VersioningCostBreakdown::X86_AVX2_DEFAULT,
            ),
            VersioningDispatchPlan::Refused(VersioningRefusalReason::FeatureDisabled)
        );

        // Foreign feature refuses fail-closed.
        assert_eq!(
            plan_loop_versioning(
                &disabled_avail,
                SelectedBlockId(1),
                neon,
                40,
                20,
                true,
                None,
                VersioningCostBreakdown::X86_AVX2_DEFAULT,
            ),
            VersioningDispatchPlan::Refused(VersioningRefusalReason::ForeignFeature)
        );

        // Guaranteed AVX2 returns StaticGuaranteed with 0 dispatch overhead even on unguarded bb2.
        let guaranteed_policies = target_cpu_feature_policies(
            TargetProfile::LinuxX64,
            X86FeatureSet::EMPTY,
            &[(avx2, CpuFeaturePolicy::Guaranteed)],
        )
        .unwrap()
        .unwrap();
        let guaranteed_avail = analyze_feature_availability(&function, guaranteed_policies);
        assert_eq!(
            plan_loop_versioning(
                &guaranteed_avail,
                SelectedBlockId(2),
                avx2,
                40,
                20,
                true,
                Some(1),
                VersioningCostBreakdown::X86_AVX2_DEFAULT,
            ),
            VersioningDispatchPlan::StaticGuaranteed
        );

        // Non-positive savings refuses even when Guaranteed.
        assert_eq!(
            plan_loop_versioning(
                &guaranteed_avail,
                SelectedBlockId(2),
                avx2,
                20,
                24,
                true,
                None,
                VersioningCostBreakdown::X86_AVX2_DEFAULT,
            ),
            VersioningDispatchPlan::Refused(VersioningRefusalReason::NonPositiveSavings)
        );
    }
}
