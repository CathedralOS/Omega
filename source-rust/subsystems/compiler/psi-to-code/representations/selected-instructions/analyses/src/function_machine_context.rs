//! # Function machine context
//!
//! Selected optimization passes share one immutable snapshot per function and
//! CFG revision. Only the admitted function ABI determines the calling policy.
//! Deployment guarantees seed the forward analysis once. A runtime probe can
//! extend them only where every incoming path proves the feature.
//!
//! Register counts come from the same validated environment as allocation.
//! A tuning profile supplies spill costs only. Query the destination block
//! again after moving an operation and rebuild the context after CFG changes.

use crate::feature_availability::{
    FeatureAvailability, analyze_feature_availability_with_entry, compute_x86_entry_features,
    refresh_feature_availability_into,
};
use crate::loop_optimization::legality::LoopVectorBank;
use crate::simd_cost::{RegisterBudget, SimdProfile};
use calling_conventions::CallingPolicy;
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedBlockId, SelectedFunction, SelectedProgramContracts};
use target::{
    CpuFeatureSet, MicroarchProfile, NativeTarget, TargetCpuFeaturePolicies, TargetProfile,
    X86FeatureSet, X86TargetFeature, target_cpu_feature_policies,
};

#[derive(Debug)]
pub struct FunctionMachineContext {
    target: NativeTarget,
    microarch_profile: MicroarchProfile,
    pgo_profile: optimization_core::PgoProfile,
    calling_policy: CallingPolicy,
    deployment_x86_features: X86FeatureSet,
    feature_availability: FeatureAvailability,
    refresh_worklist: Vec<usize>,
    entry: X86FeatureSet,
    gpr_capacity: u16,
    baseline_vector_capacity: u16,
    evex_vector_capacity: u16,
    zmm_vector_capacity: u16,
}

impl FunctionMachineContext {
    /// Refuse missing ABI or profile evidence and mismatched register environments.
    pub fn new(
        function: &SelectedFunction,
        contracts: &SelectedProgramContracts,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<Self> {
        Self::with_entry(function, contracts, environment, X86FeatureSet::EMPTY)
    }

    /// Compute caller proofs on the original program before rewriting any body.
    pub fn entry_features<F: std::borrow::Borrow<SelectedFunction> + Sync>(
        functions: &[F],
        contracts: Option<&SelectedProgramContracts>,
        requested: &[X86TargetFeature],
    ) -> Vec<X86FeatureSet> {
        let Some(contracts) = contracts else {
            return vec![X86FeatureSet::EMPTY; functions.len()];
        };
        compute_x86_entry_features(functions, contracts, requested)
    }

    pub fn with_entry(
        function: &SelectedFunction,
        contracts: &SelectedProgramContracts,
        environment: &ValidatedTargetRegisterEnvironment,
        entry: X86FeatureSet,
    ) -> Option<Self> {
        let mut context = Self::derive(
            function,
            contracts.function_abi(function.machine)?.call_plan.policy,
            contracts.profile()?,
            contracts.x86_deployment_features(),
            contracts.x86_disabled_features(),
            entry,
            environment,
        )?;
        context.microarch_profile = contracts.effective_microarch_profile(environment.target());
        context.pgo_profile = contracts.pgo_profile().clone();
        Some(context)
    }

    fn derive(
        function: &SelectedFunction,
        calling_policy: CallingPolicy,
        profile: TargetProfile,
        deployment: X86FeatureSet,
        disabled: X86FeatureSet,
        entry: X86FeatureSet,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<Self> {
        let target = environment.target();
        if profile.native_target() != target {
            return None;
        }
        let deployment_x86_features = deployment.with_implied();
        let disabled_overrides: Vec<_> = disabled
            .iter()
            .map(|feature| {
                (
                    target::CpuFeature::X86_64(feature),
                    target::CpuFeaturePolicy::Disabled,
                )
            })
            .collect();
        let policies =
            target_cpu_feature_policies(profile, deployment_x86_features, &disabled_overrides)
                .ok()??;
        Some(Self::from_policies(
            function,
            environment,
            calling_policy,
            policies,
            entry,
        ))
    }

    /// Contract-free normalization may use physical capacity and local proofs only.
    pub fn baseline(
        function: &SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Self {
        let policies = if environment.target().architecture == target::Architecture::X86_64 {
            TargetCpuFeaturePolicies::X86_64 {
                guaranteed: X86FeatureSet::BASELINE_X86_64,
                disabled: X86FeatureSet::EMPTY,
            }
        } else {
            TargetCpuFeaturePolicies::None
        };
        Self::from_policies(
            function,
            environment,
            CallingPolicy::native_for_target(environment.target()),
            policies,
            X86FeatureSet::EMPTY,
        )
    }

    pub fn from_policies(
        function: &SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
        calling_policy: CallingPolicy,
        policies: TargetCpuFeaturePolicies,
        entry: X86FeatureSet,
    ) -> Self {
        let target = environment.target();
        let deployment_x86_features = match policies {
            TargetCpuFeaturePolicies::X86_64 { guaranteed, .. } => guaranteed.with_implied(),
            TargetCpuFeaturePolicies::Aarch64 { .. } | TargetCpuFeaturePolicies::None => {
                X86FeatureSet::EMPTY
            }
        };
        let feature_availability = analyze_feature_availability_with_entry(
            function,
            policies,
            Some(CpuFeatureSet::X86_64(entry)),
        );
        let capacities = |bank: LoopVectorBank| {
            bank.capacities(environment.physical(), environment.reservations())
        };
        let (gpr_capacity, baseline_vector_capacity) = capacities(LoopVectorBank::Baseline);
        Self {
            target,
            microarch_profile: MicroarchProfile::default_for_target(target),
            pgo_profile: optimization_core::PgoProfile::empty(),
            calling_policy,
            deployment_x86_features,
            feature_availability,
            refresh_worklist: Vec::new(),
            entry,
            gpr_capacity,
            baseline_vector_capacity,
            evex_vector_capacity: capacities(LoopVectorBank::ShortEvex).1,
            zmm_vector_capacity: capacities(LoopVectorBank::Zmm).1,
        }
    }

    /// Move to another function in the same program and register environment.
    /// The ABI and caller evidence belong to the new function. Deployment and
    /// bank capacities remain valid across the whole worker queue.
    pub fn refresh_for_function(
        &mut self,
        function: &SelectedFunction,
        calling_policy: CallingPolicy,
        entry: X86FeatureSet,
    ) {
        self.calling_policy = calling_policy;
        self.entry = entry;
        self.refresh(function);
    }

    /// Refresh block proofs after a CFG rewrite without recounting physical units.
    pub fn refresh(&mut self, function: &SelectedFunction) {
        refresh_feature_availability_into(
            &mut self.feature_availability,
            &mut self.refresh_worklist,
            function,
            Some(CpuFeatureSet::X86_64(self.entry)),
            false,
        );
    }

    /// Refresh block proofs when the caller guarantees `function` contains no
    /// `RegisterOperation::CpuFeatureProbe` instructions, skipping the probe scan.
    pub fn refresh_without_probes(&mut self, function: &SelectedFunction) {
        refresh_feature_availability_into(
            &mut self.feature_availability,
            &mut self.refresh_worklist,
            function,
            Some(CpuFeatureSet::X86_64(self.entry)),
            true,
        );
    }

    pub fn availability(&self) -> &FeatureAvailability {
        &self.feature_availability
    }

    pub fn baseline_vector_capacity(&self) -> u16 {
        self.baseline_vector_capacity
    }

    pub fn gpr_capacity(&self) -> u16 {
        self.gpr_capacity
    }

    pub fn target(&self) -> NativeTarget {
        self.target
    }

    pub const fn microarch_profile(&self) -> MicroarchProfile {
        self.microarch_profile
    }

    pub const fn microarch_model(&self) -> &'static SimdProfile {
        SimdProfile::for_microarch(self.microarch_profile)
    }

    pub const fn pgo_profile(&self) -> &optimization_core::PgoProfile {
        &self.pgo_profile
    }

    pub fn with_pgo_profile(mut self, profile: optimization_core::PgoProfile) -> Self {
        self.pgo_profile = profile;
        self
    }

    /// Static + empirical basic-block hotness for `function` using the carried PGO profile.
    pub fn block_hotness(&self, function: &SelectedFunction) -> crate::BlockHotness {
        let profile = (!self.pgo_profile.is_empty()).then_some(&self.pgo_profile);
        crate::BlockHotness::analyze(function, profile)
    }

    pub const fn with_microarch_profile(mut self, profile: MicroarchProfile) -> Self {
        self.microarch_profile = profile;
        self
    }

    pub fn calling_policy(&self) -> CallingPolicy {
        self.calling_policy
    }

    pub fn is_external_win64(&self) -> bool {
        self.calling_policy == CallingPolicy::MicrosoftX64
    }

    pub fn deployment_x86_features(&self) -> X86FeatureSet {
        self.deployment_x86_features
    }

    /// Unreachable or unknown blocks have no proof, including deployment facts.
    pub fn x86_features_at_block(&self, block: SelectedBlockId) -> X86FeatureSet {
        self.feature_availability.x86_features_at_block(block)
    }

    /// Set `uses_zmm` for full-width operations. Short forms must also
    /// support EVEX encoding to address the upper register bank.
    pub fn vector_capacity_at_block(
        &self,
        block: SelectedBlockId,
        supports_evex_vl: bool,
        uses_zmm: bool,
    ) -> u16 {
        let features = self.x86_features_at_block(block);
        if !features.contains(X86TargetFeature::Avx512f) {
            return self.baseline_vector_capacity;
        }
        if uses_zmm {
            self.zmm_vector_capacity
        } else if supports_evex_vl && features.contains(X86TargetFeature::Avx512vl) {
            self.evex_vector_capacity
        } else {
            self.baseline_vector_capacity
        }
    }

    pub fn vector_bank_capacity(&self, block: SelectedBlockId, bank: LoopVectorBank) -> u16 {
        self.vector_capacity_at_block(
            block,
            bank == LoopVectorBank::ShortEvex,
            bank == LoopVectorBank::Zmm,
        )
    }

    pub fn register_budget_at_block(
        &self,
        block: SelectedBlockId,
        base_profile: &SimdProfile,
        supports_evex_vl: bool,
        uses_zmm: bool,
    ) -> RegisterBudget {
        RegisterBudget {
            gpr: self.gpr_capacity,
            vector: self.vector_capacity_at_block(block, supports_evex_vl, uses_zmm),
            ..base_profile.registers
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::feature_availability::tests::guarded_function;
    use register_environment::baseline_target_register_environment;

    fn context(
        profile: TargetProfile,
        policy: CallingPolicy,
        deployment: X86FeatureSet,
    ) -> FunctionMachineContext {
        let environment = baseline_target_register_environment(profile.native_target()).unwrap();
        FunctionMachineContext::derive(
            &guarded_function(X86TargetFeature::Avx512vl),
            policy,
            profile,
            deployment,
            X86FeatureSet::EMPTY,
            X86FeatureSet::EMPTY,
            &environment,
        )
        .unwrap()
    }

    #[test]
    fn windows_functions_keep_their_admitted_policy() {
        for (policy, external) in [
            (CallingPolicy::SystemVAMD64, false),
            (CallingPolicy::MicrosoftX64, true),
        ] {
            let machine = context(TargetProfile::WindowsX64, policy, X86FeatureSet::EMPTY);
            assert_eq!(machine.target(), NativeTarget::windows_x64());
            assert_eq!(machine.calling_policy(), policy);
            assert_eq!(machine.is_external_win64(), external);
        }
    }

    #[test]
    fn changing_callers_resets_the_abi_and_entry_proofs_but_keeps_the_bank() {
        let feature = X86TargetFeature::Avx512vl;
        let function = guarded_function(feature);
        let mut machine = context(
            TargetProfile::WindowsX64,
            CallingPolicy::SystemVAMD64,
            X86FeatureSet::EMPTY,
        );
        let capacity = machine.gpr_capacity();
        machine.refresh_for_function(
            &function,
            CallingPolicy::MicrosoftX64,
            X86FeatureSet::from_feature(feature),
        );
        assert!(machine.is_external_win64());
        assert!(
            machine
                .x86_features_at_block(function.entry_block)
                .contains(feature)
        );
        machine.refresh_for_function(&function, CallingPolicy::SystemVAMD64, X86FeatureSet::EMPTY);
        assert!(!machine.is_external_win64());
        assert!(
            !machine
                .x86_features_at_block(function.entry_block)
                .contains(feature)
        );
        assert_eq!(machine.gpr_capacity(), capacity);
    }

    #[test]
    fn deployment_distinguishes_zmm_from_short_evex_forms() {
        let entry = SelectedBlockId(0);
        for (feature, short_capacity) in [
            (X86TargetFeature::Avx512f, 16),
            (X86TargetFeature::Avx512vl, 32),
        ] {
            let machine = context(
                TargetProfile::LinuxX64,
                CallingPolicy::SystemVAMD64,
                X86FeatureSet::from_feature(feature),
            );
            assert!(
                machine
                    .deployment_x86_features()
                    .contains(X86TargetFeature::Avx512f)
            );
            assert!(machine.x86_features_at_block(entry).contains(feature));
            assert_eq!(machine.vector_capacity_at_block(entry, false, true), 32);
            assert_eq!(
                machine.vector_capacity_at_block(entry, true, false),
                short_capacity
            );
            assert_eq!(machine.vector_capacity_at_block(entry, false, false), 16);
            assert_eq!(
                machine.x86_features_at_block(SelectedBlockId(99)),
                X86FeatureSet::EMPTY
            );
        }
    }

    #[test]
    fn runtime_vl_proof_expands_only_the_guarded_block() {
        let machine = context(
            TargetProfile::LinuxX64,
            CallingPolicy::SystemVAMD64,
            X86FeatureSet::EMPTY,
        );
        for (index, expected) in [(0, 16), (1, 32), (2, 16), (3, 16)] {
            let block = SelectedBlockId(index);
            assert_eq!(
                machine.vector_capacity_at_block(block, true, false),
                expected
            );
            assert_eq!(
                machine.vector_capacity_at_block(block, false, true),
                expected
            );
            assert_eq!(machine.vector_capacity_at_block(block, false, false), 16);
        }
    }

    #[test]
    fn budgets_replace_profile_counts_and_preserve_spill_costs() {
        for (profile, policy, expected) in [
            (TargetProfile::LinuxArm64, CallingPolicy::Aapcs64, 32),
            (TargetProfile::LinuxX64, CallingPolicy::SystemVAMD64, 16),
        ] {
            let machine = context(profile, policy, X86FeatureSet::EMPTY);
            let environment = baseline_target_register_environment(machine.target()).unwrap();
            let (gpr, _) = LoopVectorBank::Baseline
                .capacities(environment.physical(), environment.reservations());
            let mut tuning = *SimdProfile::for_target(machine.target());
            tuning.registers.gpr = 0;
            tuning.registers.vector = 0;
            assert!(gpr > 0);
            assert_eq!(
                machine.register_budget_at_block(SelectedBlockId(0), &tuning, false, false),
                RegisterBudget {
                    gpr,
                    vector: expected,
                    ..tuning.registers
                }
            );
        }
    }
}
