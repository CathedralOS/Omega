/*
Recursive selected-provider closure expansion and leaf admission.

`Reviewer` expands each reachable boundary once, verifies private access
lifecycles and static-interrupt helpers against their expected compiler
intrinsics, re-classifies and permission-checks component callable authority
leaves, traverses installed `CheckedAdapter` provider instances, and records
each leaf in a review-local `TerminalIdentityTableBuilder` because provider-side
requirement text can be absent from the program plan's identity table.
*/

use build_providers::plans::{ProviderBinding, ProviderPlanDigest, ServiceSchemaDigest};
use semantic_vocabulary::BoundaryMachineId;
use terminal_authority_receipts::{
    TerminalAuthorityClosureLeaf, TerminalAuthorityClosureLeafOrigin, TerminalMechanismIdentity,
};

use super::context::ReviewContext;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum LeafKey {
    SelectedRequirement(
        ServiceSchemaDigest,
        String,
        ProviderPlanDigest,
        TerminalAuthorityClosureLeafOrigin,
    ),
    NativeBinding(
        ServiceSchemaDigest,
        String,
        [u8; 32],
        TerminalAuthorityClosureLeafOrigin,
    ),
    ProgramRoot(TerminalAuthorityClosureLeafOrigin),
}

pub(super) struct Reviewer<'a> {
    context: ReviewContext<'a>,
    expanded: Vec<BoundaryMachineId>,
    leaves: Vec<(LeafKey, TerminalAuthorityClosureLeaf)>,
    identities: terminal_psi::TerminalIdentityTableBuilder,
}

impl<'a> Reviewer<'a> {
    pub(super) fn new(context: ReviewContext<'a>) -> Self {
        Self {
            identities: context.input.plan().identities.clone().into_builder(),
            context,
            expanded: Vec::new(),
            leaves: Vec::new(),
        }
    }

    fn insert_leaf(&mut self, key: LeafKey, leaf: TerminalAuthorityClosureLeaf) -> bool {
        match self
            .leaves
            .binary_search_by(|(existing, _)| existing.cmp(&key))
        {
            Ok(index) => self.leaves[index].1 == leaf,
            Err(position) => {
                self.leaves.insert(position, (key, leaf));
                true
            }
        }
    }

    pub(super) fn into_leaves(
        self,
    ) -> (
        Vec<TerminalAuthorityClosureLeaf>,
        terminal_psi::TerminalIdentityTable,
        terminal_authority_receipts::TerminalAuthorityPolicyIdentity,
    ) {
        (
            self.leaves.into_iter().map(|(_, leaf)| leaf).collect(),
            self.identities.build(),
            self.context.physical_policy.identity(),
        )
    }

    pub(super) fn expand_boundary(&mut self, boundary: BoundaryMachineId) -> Result<(), String> {
        let Err(position) = self.expanded.binary_search(&boundary) else {
            return Ok(());
        };
        self.expanded.insert(position, boundary);
        let declaration = self
            .context
            .boundary(boundary)
            .ok_or_else(|| format!("reachable boundary {boundary:?} has no declaration"))?;
        let lifecycle = self
            .context
            .input
            .module()
            .access
            .access_lifecycle_plans
            .iter()
            .find(|plan| {
                plan.boundary == boundary
                    && matches!(
                        plan.execution,
                        terminal_psi::TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
                    )
            })
            .map(|plan| {
                native_intrinsics::CompilerIntrinsicExecutionIdentity::AccessLifecycle(
                    plan.operation,
                )
            });
        let generated_accessor = crate::access_lifecycles::is_generated_accessor_boundary(
            self.context.input.module(),
            boundary,
        )
        .then(|| {
            let module = self.context.input.module();
            let requirement = module.identities.text(declaration.identity);
            let explicitly_selected = requirement.is_some_and(|requirement| {
                self.context
                    .selected
                    .selected_requirement_row(requirement)
                    .is_some()
            });
            if explicitly_selected {
                return None;
            }
            let demand = terminal_semantics::accessor_scalar_boundary_demand(
                &module.types.structural_types,
                &module.identities,
                &module.access.access_view_plans,
                &module.interfaces.boundary_machines,
                boundary,
            )
            .ok()?;
            Some(
                crate::access_lifecycles::generated_accessor_intrinsic(module, boundary, &demand).1,
            )
        })
        .flatten();
        let intrinsic = match declaration.declaration.as_ref().map(|row| row.execution) {
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(operation)) => Some(
                native_intrinsics::CompilerIntrinsicExecutionIdentity::FixedActivation(operation),
            ),
            Some(terminal_psi::CheckedBoundaryExecution::EmptyRunRelease) => {
                Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::EmptyRunRelease)
            }
            Some(terminal_psi::CheckedBoundaryExecution::RunPartition(operation)) => {
                Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::RunPartition(operation))
            }
            Some(terminal_psi::CheckedBoundaryExecution::RunSlice(operation)) => {
                Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::RunSlice(operation))
            }
            Some(terminal_psi::CheckedBoundaryExecution::ByteRun(operation)) => {
                Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::ByteRun(operation))
            }
            Some(terminal_psi::CheckedBoundaryExecution::ZeroedRun { .. }) => {
                Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::ZeroedRun)
            }
            _ => lifecycle.or(generated_accessor),
        };
        if let Some(intrinsic) = intrinsic {
            let expected = TerminalMechanismIdentity::CompilerIntrinsic(intrinsic);
            if self.context.mechanism(boundary) != Some(&expected) {
                return Err(format!(
                    "private lifecycle {boundary:?} has no exact admitted execution"
                ));
            }
            let exercised = self
                .context
                .physical_policy
                .classify(expected)
                .map_err(|error| {
                    format!(
                        "private lifecycle {boundary:?} has no physical classification: {:?}",
                        error.mechanism()
                    )
                })?;
            if !exercised.classes().is_empty() {
                return Err(format!(
                    "private lifecycle {boundary:?} unexpectedly exercises host authority"
                ));
            }
            return Ok(());
        }
        if let Some(operation) = declaration
            .declaration
            .as_ref()
            .and_then(|row| row.execution.static_interrupt_operation())
        {
            let expected = TerminalMechanismIdentity::CompilerIntrinsic(
                native_intrinsics::CompilerIntrinsicExecutionIdentity::StaticInterrupt(operation),
            );
            if self.context.mechanism(boundary) != Some(&expected) {
                return Err(format!(
                    "static interrupt {boundary:?} has no exact admitted execution"
                ));
            }
            if operation == language_core::static_interrupts::StaticInterruptOperation::Install {
                if !self
                    .context
                    .installed_interrupts
                    .scopes()
                    .iter()
                    .any(|scope| scope.boundary() == boundary)
                {
                    return Err(format!(
                        "static interrupt {boundary:?} has no admitted Scope"
                    ));
                }
            } else {
                let exercised =
                    self.context
                        .physical_policy
                        .classify(expected)
                        .map_err(|error| {
                            format!(
                                "static interrupt helper has no physical classification: {:?}",
                                error.mechanism()
                            )
                        })?;
                if !exercised.classes().is_empty() {
                    return Err(format!(
                        "static interrupt helper {boundary:?} unexpectedly exercises host authority"
                    ));
                }
            }
            return Ok(());
        }
        if self.context.engine == crate::ExecutionEngine::Psi
            && self.context.permission_policy.is_none()
            && terminal_semantics::hosted_program_launcher(self.context.input.module(), declaration)
                .is_some()
        {
            return Ok(());
        }
        let requirement = self
            .context
            .input
            .plan()
            .identities
            .text(declaration.identity)
            .unwrap_or_default();
        if let Some((execution, schema)) = self.context.native_binding(boundary) {
            let declared = declaration
                .declaration
                .as_ref()
                .and_then(|row| {
                    self.context
                        .input
                        .module()
                        .identities
                        .text(row.source.callable)
                })
                .ok_or("native binding lost its exact declared requirement")?;
            let mechanism = self
                .context
                .mechanism(boundary)
                .ok_or("native binding has no admitted mechanism")?;
            self.admit_native_leaf(
                schema,
                requirement,
                declared,
                execution.receipt(),
                *mechanism,
                TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
            )?;
            return Ok(());
        }
        let (selected_plan, selected_row, _) = self.context.selected_requirement(requirement)?;
        if let Some(authority) = self.context.component_authority(boundary)? {
            for leaf in authority.review().leaves() {
                match leaf.custody() {
                    terminal_authority_receipts::TerminalAuthorityClosureCustody::SelectedRequirement {
                        service_schema,
                        requirement_identity,
                        declared_requirement_identity,
                        provider_plan,
                    } => {
                        let requirement = authority
                            .review()
                            .identities()
                            .text(requirement_identity)
                            .ok_or("component authority leaf lost its original identity table")?;
                        let declared = authority
                            .review()
                            .identities()
                            .text(declared_requirement_identity)
                            .ok_or("component authority leaf lost its declared method identity")?;
                        self.admit_leaf(
                            service_schema,
                            requirement,
                            declared,
                            provider_plan,
                            leaf.mechanism(),
                            leaf.origin(),
                        )?;
                    }
                    // A checked instruction the component executes directly
                    // lies in the closure of the requirement this consumer
                    // selected it for, exactly as a fused checked adapter's
                    // own instructions do. Its receiving subject is that
                    // selected requirement (permissions.md, "Two-axis
                    // containment"); it inherits no foreign or boundary
                    // permission and is classified and adjudicated afresh.
                    terminal_authority_receipts::TerminalAuthorityClosureCustody::NativeBinding {
                        service_schema,
                        requirement_identity,
                        declared_requirement_identity,
                        receipt,
                    } => {
                        let requirement = authority
                            .review()
                            .identities()
                            .text(requirement_identity)
                            .ok_or("component native binding lost its exact requirement")?;
                        let declared = authority
                            .review()
                            .identities()
                            .text(declared_requirement_identity)
                            .ok_or("component native binding lost its declared requirement")?;
                        self.admit_native_leaf(
                            service_schema,
                            requirement,
                            declared,
                            receipt,
                            leaf.mechanism(),
                            leaf.origin(),
                        )?;
                    }
                    terminal_authority_receipts::TerminalAuthorityClosureCustody::ProgramRoot { .. } => {
                        self.admit_leaf(
                            self.context.selected.schema_digest_for(selected_plan),
                            requirement,
                            selected_plan
                                .identities
                                .text(selected_row.declared_requirement_identity),
                            self.context.selected.plan_digest_for(selected_plan),
                            leaf.mechanism(),
                            leaf.origin(),
                        )?;
                    }
                }
            }
            return Ok(());
        }
        match &selected_row.binding {
            ProviderBinding::CheckedAdapter { .. } => {
                let candidate = self.context.checked_adapter(requirement)?.ok_or_else(|| {
                    format!("checked adapter for `{requirement}` lost its selected role")
                })?;
                let schema = self.context.selected.schema_digest_for(selected_plan);
                let provider_plan = self.context.selected.plan_digest_for(selected_plan);
                let nested = self
                    .context
                    .graph
                    .reachable_authority_edges(candidate.candidate)?;
                for mechanism in nested.checked_operations {
                    self.admit_leaf(
                        schema,
                        requirement,
                        selected_plan
                            .identities
                            .text(selected_row.declared_requirement_identity),
                        provider_plan,
                        mechanism.mechanism,
                        mechanism.origin,
                    )?;
                }
                for nested_boundary in nested.boundaries {
                    self.expand_boundary(nested_boundary)?;
                }
            }
            ProviderBinding::CompilerIntrinsic { .. }
            | ProviderBinding::Import { .. }
            | ProviderBinding::Syscall { .. } => {
                let mechanism = self
                    .context
                    .exact_mechanism(boundary, &selected_row.binding)?;
                let schema = self.context.selected.schema_digest_for(selected_plan);
                let requirement = selected_plan
                    .identities
                    .text(selected_row.requirement_identity);
                let provider_plan = self.context.selected.plan_digest_for(selected_plan);
                self.admit_leaf(
                    schema,
                    requirement,
                    selected_plan
                        .identities
                        .text(selected_row.declared_requirement_identity),
                    provider_plan,
                    mechanism,
                    TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
                )?;
            }
            ProviderBinding::FunctionField { .. } => {
                return Err(
                    "a Build-owned function table must retain its own binding receipt".into(),
                );
            }
            ProviderBinding::VtableField { .. }
            | ProviderBinding::TableFunction { .. }
            | ProviderBinding::VtableSlot { .. } => {
                return Err(format!(
                    "selected requirement `{requirement}` uses a retired legacy table terminal role; use Build-owned FunctionFieldBinding"
                ));
            }
        }
        Ok(())
    }

    pub(super) fn admit_program_root(
        &mut self,
        instruction: super::reachability::ReachableCheckedOperation,
    ) -> Result<(), String> {
        if self.context.permission_policy.is_some() {
            return Err("direct checked instruction has no exact receiving-permission subject in this policy".into());
        }
        let exercised = self
            .context
            .physical_policy
            .classify(instruction.mechanism)
            .ok();
        let declaration = self
            .context
            .input
            .module()
            .interfaces
            .services
            .iter()
            .find(|declaration| declaration.id == instruction.service)
            .ok_or_else(|| {
                format!(
                    "direct checked instruction references absent service {:?}",
                    instruction.service
                )
            })?;
        let identity = self
            .context
            .input
            .plan()
            .identities
            .text(declaration.identity)
            .ok_or_else(|| "direct checked instruction's service identity is absent".to_owned())?;
        if !instruction.origin.is_checked_root() {
            return Err("direct checked instruction has no exact source operation".to_owned());
        }
        let leaf = TerminalAuthorityClosureLeaf::program_root(
            self.identities.intern(identity),
            instruction.mechanism,
            instruction.origin,
            exercised,
        )
        .map_err(|error| {
            format!("direct checked instruction custody is inconsistent: {error:?}")
        })?;
        let key = LeafKey::ProgramRoot(instruction.origin);
        if !self.insert_leaf(key, leaf) {
            return Err(
                "direct checked instruction repeats with a distinct mechanism or service".into(),
            );
        }
        Ok(())
    }

    fn leaf_permission(
        &self,
        schema: ServiceSchemaDigest,
        requirement: &str,
        declared_requirement: &str,
        mechanism: TerminalMechanismIdentity,
    ) -> Result<
        (
            Option<semantic_vocabulary::TerminalAuthorityDisposition>,
            Option<semantic_vocabulary::TerminalAuthorityDisposition>,
        ),
        String,
    > {
        let exercised = match self.context.physical_policy.classify(mechanism) {
            Ok(exercised) => Some(exercised),
            Err(unclassified) if self.context.permission_policy.is_some() => {
                return Err(format!(
                    "receiving terminal-authority policy does not classify {:?} required by `{requirement}`",
                    unclassified.mechanism()
                ));
            }
            Err(_) => None,
        };
        ensure_target_admits_leaf(
            self.context.target_profile,
            requirement,
            mechanism,
            exercised.as_ref(),
        )?;
        let permitted = self
            .context
            .permission_policy
            .map(|policy| policy.permission_for(schema, declared_requirement))
            .transpose()
            .map_err(|_| {
                format!(
                    "receiving terminal-authority permission policy has no exact row for `{requirement}`"
                )
            })?;
        Ok((exercised, permitted))
    }

    fn admit_native_leaf(
        &mut self,
        schema: ServiceSchemaDigest,
        requirement: &str,
        declared_requirement: &str,
        receipt: [u8; 32],
        mechanism: TerminalMechanismIdentity,
        origin: TerminalAuthorityClosureLeafOrigin,
    ) -> Result<(), String> {
        let (exercised, permitted) =
            self.leaf_permission(schema, requirement, declared_requirement, mechanism)?;
        let leaf = TerminalAuthorityClosureLeaf::native_binding(
            schema,
            self.identities.intern(requirement),
            self.identities.intern(declared_requirement),
            receipt,
            mechanism,
            origin,
            exercised,
            permitted,
        )
        .map_err(|error| {
            format!("native binding exceeds its exact service permission: {error:?}")
        })?;
        let key = LeafKey::NativeBinding(schema, requirement.to_owned(), receipt, origin);
        if !self.insert_leaf(key, leaf) {
            return Err("native binding repeats with a different terminal mechanism".into());
        }
        Ok(())
    }

    fn admit_leaf(
        &mut self,
        schema: ServiceSchemaDigest,
        requirement: &str,
        declared_requirement: &str,
        provider_plan: ProviderPlanDigest,
        mechanism: TerminalMechanismIdentity,
        origin: TerminalAuthorityClosureLeafOrigin,
    ) -> Result<(), String> {
        let (exercised, permitted) =
            self.leaf_permission(schema, requirement, declared_requirement, mechanism)?;
        let leaf = TerminalAuthorityClosureLeaf::new(
            schema,
            self.identities.intern(requirement),
            self.identities.intern(declared_requirement),
            provider_plan,
            mechanism,
            origin,
            exercised,
            permitted,
        )
        .map_err(|error| {
            format!(
                "terminal mechanism for `{requirement}` exceeds its exact service permission: {error:?}"
            )
        })?;
        let key =
            LeafKey::SelectedRequirement(schema, requirement.to_owned(), provider_plan, origin);
        if !self.insert_leaf(key, leaf) {
            return Err(format!(
                "selected provider closure repeats `{requirement}` with a distinct terminal mechanism"
            ));
        }
        Ok(())
    }
}

fn ensure_target_admits_leaf(
    target_profile: target::TargetProfile,
    requirement: &str,
    mechanism: TerminalMechanismIdentity,
    exercised: Option<&semantic_vocabulary::TerminalAuthorityDisposition>,
) -> Result<(), String> {
    if !target_profile.is_wasm() {
        return Ok(());
    }
    if matches!(
        mechanism,
        TerminalMechanismIdentity::Syscall(_) | TerminalMechanismIdentity::CheckedPhysical(_)
    ) {
        return Err(format!(
            "WebAssembly target `{}` does not support native physical mechanism for `{requirement}`",
            target_profile.target_name(),
        ));
    }
    if let Some(exercised) = exercised {
        for &class in exercised.classes() {
            if matches!(
                class,
                semantic_vocabulary::TerminalAuthorityClass::MachineControl
                    | semantic_vocabulary::TerminalAuthorityClass::PortIo
                    | semantic_vocabulary::TerminalAuthorityClass::InterruptControl
                    | semantic_vocabulary::TerminalAuthorityClass::InterruptEntry
                    | semantic_vocabulary::TerminalAuthorityClass::RootMemoryAccess
            ) {
                return Err(format!(
                    "WebAssembly target `{}` does not support privileged authority `{class:?}` required by `{requirement}`",
                    target_profile.target_name(),
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod wasm_admission_tests {
    use super::ensure_target_admits_leaf;
    use crate::authority::terminal_authority_policy::current_terminal_authority_policy;
    use language_core::BuiltinFunction;
    use native_intrinsics::CompilerIntrinsicExecutionIdentity;
    use target::TargetProfile;
    use terminal_authority_receipts::{
        CheckedPhysicalTerminalMechanismIdentity, CheckedSyscallArgumentContractIdentity,
        NormalizedForeignTerminalMechanismIdentity, SyscallTerminalMechanismIdentity,
        TerminalMechanismIdentity,
    };

    #[test]
    fn wasm_target_rejects_syscall_checked_physical_and_hardware_authority_while_admitting_portable()
     {
        let policy = current_terminal_authority_policy();
        let wasm = TargetProfile::Wasm32Wasi;

        // Syscall and checked physical operations are rejected on Wasm.
        let syscall = TerminalMechanismIdentity::Syscall(SyscallTerminalMechanismIdentity::new(
            TargetProfile::LinuxX64,
            60,
            CheckedSyscallArgumentContractIdentity::from_digest([1; 32]),
        ));
        assert!(
            ensure_target_admits_leaf(wasm, "Exit::exit", syscall, None)
                .unwrap_err()
                .contains("WebAssembly")
        );

        let physical = TerminalMechanismIdentity::CheckedPhysical(
            CheckedPhysicalTerminalMechanismIdentity::port_write(TargetProfile::LinuxX64, 0x3f8),
        );
        assert!(
            ensure_target_admits_leaf(wasm, "Io::out", physical, None)
                .unwrap_err()
                .contains("WebAssembly")
        );

        // Hardware-privileged builtins (PortIo, MachineControl, InterruptControl) are rejected.
        for builtin in [
            BuiltinFunction::AsmPortIn,
            BuiltinFunction::AsmReadCr3,
            BuiltinFunction::AsmDisableInterrupts,
        ] {
            let mech = TerminalMechanismIdentity::CompilerIntrinsic(
                CompilerIntrinsicExecutionIdentity::BuiltinFunction(builtin),
            );
            let exercised = policy.classify(mech).unwrap();
            assert!(
                ensure_target_admits_leaf(wasm, "Hw::op", mech, Some(&exercised))
                    .unwrap_err()
                    .contains("privileged authority"),
                "{builtin:?}"
            );
        }

        // Portable fence intrinsic and Wasm import mechanism are admitted.
        let fence = TerminalMechanismIdentity::CompilerIntrinsic(
            CompilerIntrinsicExecutionIdentity::BuiltinFunction(BuiltinFunction::AsmFullFence),
        );
        let fence_exercised = policy.classify(fence).unwrap();
        ensure_target_admits_leaf(wasm, "Sync::fence", fence, Some(&fence_exercised)).unwrap();

        let locator = target::normalize_foreign_locator(
            semantic_vocabulary::ForeignLocatorCandidate::WasmImport {
                module: b"wasi_snapshot_preview1".to_vec(),
                name: b"proc_exit".to_vec(),
            },
            wasm,
        )
        .unwrap();
        let wasm_import = TerminalMechanismIdentity::NormalizedForeign(
            NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
                &locator,
                build_providers::plans::BoundaryCallingPlanCommitment::from_digest([0; 32]),
            ),
        );
        ensure_target_admits_leaf(wasm, "ProcessExit::exit", wasm_import, None).unwrap();
    }
}
