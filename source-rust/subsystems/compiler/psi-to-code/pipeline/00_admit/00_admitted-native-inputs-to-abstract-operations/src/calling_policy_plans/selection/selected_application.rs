//! Join selected physical ABI applications to canonical declarations and policy roots.

// Support module for `calling_policy_plans`: resolves custom or default calling applications for component callables, callback inbound entries, and normalized native supplies, caching per-binding plans in `NativeCallingResults`.

use diagnostics::Diagnostic;

fn default_abi_eligible(declaration: &terminal_psi::CallingAbiDeclaration) -> bool {
    let formals = declaration
        .formals
        .iter()
        .filter(|formal| formal.callback.is_none());
    declaration.default_eligible
        && formals.clone().count() == declaration.operands.len()
        && formals.zip(&declaration.operands).all(|(formal, operand)| {
            formal.ordinal == operand.ordinal && formal.kind == operand.kind
        })
}

/// Materialize the declaration's native default only if its author selected no custom policy.
pub(crate) fn component_calling_application(
    program: &super::CallingProgram,
    profile: target::TargetProfile,
    boundary: semantic_vocabulary::BoundaryMachineId,
    settled: &[calling_conventions::BoundaryCallingApplication],
) -> Result<calling_conventions::BoundaryCallingApplication, String> {
    let module = program.artifact.semantic_module();
    let declaration = module.boundary_calling_abi(boundary)?;
    let key = declaration.identity(&module.identities)?;
    let mut offered = settled
        .iter()
        .filter(|row| row.abi == key && row.target == profile.native_target());
    if let Some(row) = offered.next() {
        if offered.next().is_some() {
            return Err("component callable has competing physical calling applications".into());
        }
        return Ok(row.clone());
    }
    for request in &module.interfaces.calling_policy_requests {
        let instances = request
            .instances
            .as_ref()
            .map_err(|errors| errors.join("; "))?;
        if instances.iter().any(|row| {
            module.identities.text(row.declaring_application)
                == Some(key.declaring_application.as_ref())
        }) {
            return Err("component callable lost its selected custom calling application".into());
        }
    }
    if !default_abi_eligible(declaration) {
        return Err("component callable needs an explicitly selected calling policy".into());
    }
    let mut rows = super::plan_computation::evaluate_default_calling_applications(
        program,
        &[key],
        profile,
        calling_conventions::CallingPolicy::native_for_target(profile.native_target()),
        None,
    )?;
    rows.pop()
        .ok_or_else(|| "component callable lost its default calling application".into())
}

pub(crate) fn callback_inbound_calling_application(
    program: &super::CallingProgram,
    profile: target::TargetProfile,
    boundary: semantic_vocabulary::BoundaryMachineId,
    owner: &str,
    settled: &[calling_conventions::BoundaryCallingApplication],
) -> Result<calling_conventions::BoundaryCallingApplication, String> {
    let module = program.artifact.semantic_module();
    let declaration = module.boundary_calling_abi(boundary)?;
    let key = declaration.identity(&module.identities)?;
    let mut offered = settled.iter().filter(|row| {
        row.abi == key
            && row.target == profile.native_target()
            && row.calling_owner_application.as_deref() == Some(owner)
    });
    if let Some(row) = offered.next() {
        if offered.next().is_some() {
            return Err(
                "callback inbound entry has competing physical calling applications".into(),
            );
        }
        return Ok(row.clone());
    }
    if has_selected_calling_policy_for_owner(module, key.declaring_application.as_ref(), owner)? {
        let matching_owner = settled
            .iter()
            .filter(|row| {
                row.calling_owner_application.as_deref() == Some(owner)
                    && row.target == profile.native_target()
            })
            .count();
        return Err(format!(
            "callback inbound entry for {owner} lost its selected custom calling application for {} ({} candidates for this owner on {profile:?})",
            key.declaring_application, matching_owner
        ));
    }
    if !default_abi_eligible(declaration) {
        return Err("callback inbound entry needs an explicitly selected calling policy".into());
    }
    let mut rows = super::plan_computation::evaluate_default_calling_applications_with_owner(
        program,
        &[key],
        profile,
        calling_conventions::CallingPolicy::native_for_target(profile.native_target()),
        None,
        Some(owner),
    )?;
    rows.pop()
        .ok_or_else(|| "callback inbound entry lost its default calling application".into())
}

/// A row may be needed both for execution and for package review. Reuse only
/// the default ABI computed from this exact artifact, target and binding receipt.
pub(crate) struct NativeCallingResults {
    target: target::TargetProfile,
    artifact: [u8; 32],
    by_binding: Vec<((semantic_vocabulary::BoundaryMachineId, [u8; 32]), usize)>, // Sorted `(boundary, receipt_digest) -> applications index` after `finalize_bindings`.
    by_binding_ordered: bool, // Stays true while insertions are strictly ascending, letting `finalize_bindings` skip sorting.
    pub(crate) applications: Vec<calling_conventions::BoundaryCallingApplication>,
}

pub(crate) fn native_calling_results(
    profile: target::TargetProfile,
    program: &super::CallingProgram,
    bindings: &[crate::target_supply::NormalizedNativeSupply],
    selected: &[calling_conventions::BoundaryCallingApplication],
    retained: Option<&NativeCallingResults>,
) -> Result<NativeCallingResults, Vec<Diagnostic>> {
    let artifact = *program.artifact.manifest().identity().as_bytes();
    let failure = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::CallingPolicyInvalid),
        ]
    };
    if retained.is_some_and(|prior| prior.target != profile || prior.artifact != artifact) {
        return Err(failure(
            "retained default calling plans name another program or deployment".into(),
        ));
    }
    let module = program.artifact.semantic_module();
    let mut result = NativeCallingResults {
        target: profile,
        artifact,
        by_binding: Vec::with_capacity(bindings.len()),
        by_binding_ordered: true,
        applications: Vec::with_capacity(bindings.len()),
    };
    if bindings.is_empty() {
        return Ok(result);
    }
    let signatures_by_boundary =
        if bindings.len() > 1 && module.interfaces.calling_signatures.len() > 8 {
            let mut indexed: Vec<_> = module
                .interfaces
                .calling_signatures
                .iter()
                .enumerate()
                .map(|(index, signature)| (signature.boundary, index))
                .collect();
            if !indexed.is_sorted_by_key(|&(boundary, _)| boundary) {
                indexed.sort_unstable_by_key(|&(boundary, _)| boundary);
            }
            Some(indexed)
        } else {
            None
        };
    let selected_by_abi = if bindings.len() > 1 && selected.len() > 8 {
        let mut indexed: Vec<usize> = selected
            .iter()
            .enumerate()
            .filter(|(_, application)| application.target == profile.native_target())
            .map(|(index, _)| index)
            .collect();
        // Stable sort preserves first-match semantics when duplicate ABIs exist.
        if !indexed.is_sorted_by(|&left, &right| selected[left].abi <= selected[right].abi) {
            indexed.sort_by(|&left, &right| selected[left].abi.cmp(&selected[right].abi));
        }
        Some(indexed)
    } else {
        None
    };
    for supplied in bindings {
        let origin = (
            supplied.boundary,
            supplied.binding.receipt().identity_digest(),
        );
        if let Some(application) = retained.and_then(|prior| {
            prior
                .by_binding
                .binary_search_by_key(&origin, |&(key, _)| key)
                .ok()
                .map(|position| &prior.applications[prior.by_binding[position].1])
        }) {
            result.retain(origin, application.clone());
            continue;
        }
        if supplied.binding.target() != profile {
            return Err(failure(
                "native calling application has another target".into(),
            ));
        }
        let declaration = module
            .boundary_machine(supplied.boundary)
            .and_then(|boundary| boundary.declaration.as_ref())
            .ok_or_else(|| {
                failure("native calling application lost its boundary declaration".into())
            })?;
        let requirement = module
            .identities
            .text(declaration.source.callable)
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| {
                failure("native calling application lost its exact callable identity".into())
            })?;
        let display_name =
            || application_identity::type_identity::callable_display_path(requirement);
        let signature = match &signatures_by_boundary {
            Some(indexed) => {
                let first = indexed.partition_point(|&(boundary, _)| boundary < supplied.boundary);
                indexed
                    .get(first)
                    .filter(|&&(boundary, _)| boundary == supplied.boundary)
                    .map(|&(_, index)| &module.interfaces.calling_signatures[index])
            }
            None => module
                .interfaces
                .calling_signatures
                .iter()
                .find(|signature| signature.boundary == supplied.boundary),
        }
        .ok_or_else(|| {
            failure(format!(
                "native boundary `{}` has no calling declaration",
                display_name(),
            ))
        })?;
        let application = *signature
            .application
            .as_ref()
            .map_err(|reason| failure(reason.to_string()))?;
        let abi = module.calling_abi_signature(application).ok_or_else(|| {
            failure(format!(
                "native boundary `{}` lost its declaration ABI",
                display_name(),
            ))
        })?;
        abi.physical_owner
            .as_ref()
            .map_err(|reason| failure(reason.to_string()))?;
        let key = abi.identity(&module.identities).map_err(failure)?;
        if !declaration
            .matches_calling_abi(&module.identities, &key)
            .map_err(failure)?
        {
            return Err(failure(format!(
                "native boundary `{}` has another declaration's calling ABI",
                display_name(),
            )));
        }
        let matched_application = match &selected_by_abi {
            Some(indexed) => {
                let first = indexed.partition_point(|&index| selected[index].abi < key);
                indexed
                    .get(first)
                    .filter(|&&index| selected[index].abi == key)
                    .map(|&index| &selected[index])
            }
            None => selected.iter().find(|application| {
                application.abi == key && application.target == profile.native_target()
            }),
        };
        if let Some(application) = matched_application {
            check_binding_entry_control(&supplied.binding, profile, application, requirement)
                .map_err(|reason| {
                    let calling_declaration = module
                        .interfaces
                        .calling_policy_requests
                        .iter()
                        .find_map(|request| {
                            let declaration = request.declaration.as_ref().ok().copied()?;
                            let instances = request.instances.as_ref().ok()?;
                            instances
                                .iter()
                                .any(|instance| {
                                    module.identities.text(instance.declaring_application)
                                        == Some(key.declaring_application.as_ref())
                                })
                                .then_some(declaration)
                        });
                    match calling_declaration {
                        Some(declaration) => {
                            super::selected_policies::refuse_at_calling_declaration(
                                &program.artifact,
                                declaration,
                                reason,
                            )
                        }
                        None => failure(reason),
                    }
                })?;
            result.retain(origin, application.clone());
            continue;
        }
        if !default_abi_eligible(abi) {
            return Err(failure(format!(
                "native boundary `{}` needs its selected custom calling policy",
                display_name(),
            )));
        }
        let policy = calling_conventions::CallingPolicy::native_for_target(profile.native_target());
        for application in super::plan_computation::evaluate_default_calling_applications(
            program,
            std::slice::from_ref(&key),
            profile,
            policy,
            None,
        )
        .map_err(|reason| {
            failure(format!(
                "cannot prepare native calling plan for `{}`: {reason}",
                display_name(),
            ))
        })? {
            check_binding_entry_control(&supplied.binding, profile, &application, requirement)
                .map_err(failure)?;
            result.retain(origin, application);
        }
    }
    result.finalize_bindings();
    Ok(result)
}

fn check_binding_entry_control(
    binding: &build_providers::plans::EvaluatedNativeBinding,
    profile: target::TargetProfile,
    application: &calling_conventions::BoundaryCallingApplication,
    requirement: &str,
) -> Result<(), String> {
    let entry_control = application.plan.plan().call.entry_control;
    match binding {
        build_providers::plans::EvaluatedNativeBinding::Import(_)
        | build_providers::plans::EvaluatedNativeBinding::FunctionField(_) => {
            if entry_control != calling_conventions::EntryControl::CallReturn {
                let name = application_identity::type_identity::callable_display_path(requirement);
                return Err(format!(
                    "native import binding for `{name}` requires CallReturn entry control"
                ));
            }
            Ok(())
        }
        build_providers::plans::EvaluatedNativeBinding::Syscall(_) => {
            let expected_register = match profile.native_target().architecture {
                target::Architecture::X86_64 => calling_conventions::MachineRegister::X86Rax,
                target::Architecture::Aarch64 => calling_conventions::MachineRegister::Aarch64X(8),
                target::Architecture::Riscv64 => calling_conventions::MachineRegister::RiscvX(17),
                target::Architecture::Wasm32
                | target::Architecture::Wasm64
                | target::Architecture::Alpha => {
                    let name =
                        application_identity::type_identity::callable_display_path(requirement);
                    return Err(format!(
                        "native syscall binding for `{name}` is not supported on target `{}`",
                        profile.target_name()
                    ));
                }
            };
            if entry_control
                != (calling_conventions::EntryControl::SupervisorCall {
                    number_register: expected_register,
                    immediate: 0,
                })
            {
                let name = application_identity::type_identity::callable_display_path(requirement);
                return Err(format!(
                    "native syscall binding for `{name}` requires a calling policy with target SupervisorCall entry control"
                ));
            }
            Ok(())
        }
    }
}

impl NativeCallingResults {
    pub(crate) fn applications_for(
        &self,
        bindings: &[crate::target_supply::NormalizedNativeSupply],
    ) -> Result<Vec<calling_conventions::BoundaryCallingApplication>, Vec<Diagnostic>> {
        bindings
            .iter()
            .map(|supply| {
                let origin = (supply.boundary, supply.binding.receipt().identity_digest());
                self.by_binding
                    .binary_search_by_key(&origin, |&(key, _)| key)
                    .ok()
                    .and_then(|position| self.applications.get(self.by_binding[position].1))
                    .cloned()
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "native calling results lost a validated binding application",
                            )
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::CallingPolicyInvalid,
                            ),
                        ]
                    })
            })
            .collect()
    }

    fn retain(
        &mut self,
        origin: (semantic_vocabulary::BoundaryMachineId, [u8; 32]),
        application: calling_conventions::BoundaryCallingApplication,
    ) {
        let index = self
            .applications
            .iter()
            .position(|prior| prior == &application)
            .unwrap_or_else(|| {
                self.applications.push(application);
                self.applications.len() - 1
            });
        self.record_binding_slot(origin, index);
    }

    fn record_binding_slot(
        &mut self,
        origin: (semantic_vocabulary::BoundaryMachineId, [u8; 32]),
        application_index: usize,
    ) {
        if let Some(&(last_origin, _)) = self.by_binding.last()
            && last_origin >= origin
        {
            self.by_binding_ordered = false;
        }
        self.by_binding.push((origin, application_index));
    }

    // Stable sort + last-wins deduplication so a later retained entry for the same `(boundary, receipt_digest)` supersedes an earlier one.
    fn finalize_bindings(&mut self) {
        if self.by_binding_ordered {
            return;
        }
        self.by_binding.sort_by_key(|&(origin, _)| origin);
        let mut write_index = 0usize;
        for read_index in 0..self.by_binding.len() {
            if read_index + 1 < self.by_binding.len()
                && self.by_binding[read_index].0 == self.by_binding[read_index + 1].0
            {
                continue;
            }
            if write_index != read_index {
                self.by_binding[write_index] = self.by_binding[read_index];
            }
            write_index += 1;
        }
        self.by_binding.truncate(write_index);
        self.by_binding_ordered = true;
    }
}

fn has_selected_calling_policy_for_owner(
    module: &terminal_psi::TerminalModule,
    declaring_application: &str,
    owner: &str,
) -> Result<bool, String> {
    for request in &module.interfaces.calling_policy_requests {
        let instances = request
            .instances
            .as_ref()
            .map_err(|errors| errors.join("; "))?;
        if instances.iter().any(|row| {
            let declaring = module.identities.text(row.declaring_application);
            declaring == Some(declaring_application) || declaring == Some(owner)
        }) {
            return Ok(true);
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::has_selected_calling_policy_for_owner;

    #[test]
    fn custom_calling_policy_check_matches_receiving_owner_and_declaring_trait() {
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let declaration = identities.intern("CathedralTimerRoot");
        let owner = identities.intern("trait-application(CathedralTimerRoot)");
        let mut module = terminal_psi::TerminalModule::declarations();
        module.identities = identities.build();
        module
            .interfaces
            .calling_policy_requests
            .push(terminal_psi::CallingPolicyRequest {
                declaration: Ok(declaration),
                display_name: "CathedralTimerRoot".into(),
                instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                    declaring_application: owner,
                    policy_declaration: Err("unused".into()),
                    policy: Err("unused".into()),
                    signatures: Ok(Vec::new()),
                }]),
            });

        assert!(
            has_selected_calling_policy_for_owner(
                &module,
                "trait-application(InterruptEntry)",
                "trait-application(CathedralTimerRoot)",
            )
            .expect("receiving owner policy detected")
        );
        assert!(
            has_selected_calling_policy_for_owner(
                &module,
                "trait-application(CathedralTimerRoot)",
                "trait-application(Other)",
            )
            .expect("declaring trait policy detected")
        );
        assert!(
            !has_selected_calling_policy_for_owner(
                &module,
                "trait-application(InterruptEntry)",
                "trait-application(UnselectedBoundary)",
            )
            .expect("unrelated owner has no selected policy")
        );
    }

    #[test]
    fn finalize_bindings_sorts_out_of_order_entries_and_keeps_latest_duplicate() {
        use super::NativeCallingResults;
        use semantic_vocabulary::BoundaryMachineId;

        let boundary_one = BoundaryMachineId::new(1).expect("nonzero boundary");
        let boundary_two = BoundaryMachineId::new(2).expect("nonzero boundary");
        let digest_a = [1u8; 32];
        let digest_b = [2u8; 32];

        let mut results = NativeCallingResults {
            target: target::TargetProfile::host(),
            artifact: [0u8; 32],
            by_binding: Vec::new(),
            by_binding_ordered: true,
            applications: Vec::new(),
        };
        results.record_binding_slot((boundary_two, digest_b), 10);
        results.record_binding_slot((boundary_one, digest_a), 20);
        results.record_binding_slot((boundary_two, digest_a), 30);
        results.record_binding_slot((boundary_one, digest_a), 40);
        results.finalize_bindings();

        assert_eq!(
            results.by_binding,
            vec![
                ((boundary_one, digest_a), 40),
                ((boundary_two, digest_a), 30),
                ((boundary_two, digest_b), 10),
            ]
        );
    }
}
