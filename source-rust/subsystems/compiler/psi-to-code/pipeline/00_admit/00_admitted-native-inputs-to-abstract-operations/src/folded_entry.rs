// Support module that captures scalar-evaluation boundary reach and seals a
// target-specific canonical artifact with its folded-constant provider closure.
use std::sync::Arc;
use target_provider_admission::{SelectedCheckedInvocationRow, selected_checked_invocation_rows};
use terminal_codec::{CanonicalTerminalArtifact, EvidenceSeals};
use terminal_semantics::ModuleAnalyses;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FoldedTargetProgram {
    original: terminal_psi::TerminalPsiIdentity, // Identity of the unbound portable artifact before folding.
    artifact: Arc<CanonicalTerminalArtifact>, // Re-sealed artifact carrying the target's folded_constants closure.
}
impl FoldedTargetProgram {
    pub(crate) fn close(
        original: &CanonicalTerminalArtifact,
        accepted_evidence: Option<&EvidenceSeals>,
        folded: terminal_psi::FoldedConstantClosure,
    ) -> Result<Self, String> {
        if original
            .semantic_module()
            .scalars
            .folded_constants
            .target
            .is_some()
            || !original.optimization().selections().is_empty()
        {
            return Err("folded constant custody requires an unbound portable product".into());
        }
        let prior = original.view();
        folded.validate(prior.module()).map_err(str::to_owned)?;
        let mut module = prior.module().clone();
        module.scalars.folded_constants = folded;
        let debug = original
            .debug_bytes()
            .map(|bytes| terminal_codec::decode_debug_map(prior.module(), bytes))
            .transpose()
            .map_err(|error| error.to_string())?;
        let closed =
            terminal_codec::ClosedTerminalModule::new(module).map_err(|error| error.to_string())?;
        // Published artifacts already carry sealed evidence, so folding cannot
        // silently swap in a different evidence bundle.
        let accepted_evidence = if original.publication_metadata().is_some() {
            let published = original.published_evidence().map(Arc::as_ref);
            if accepted_evidence.is_some() && accepted_evidence != published {
                return Err(
                    "folding received different evidence from the published program".into(),
                );
            }
            published
        } else {
            accepted_evidence
        };
        let evidence = accepted_evidence
            .map(|evidence| {
                if evidence.module != prior.identity() {
                    return Err("accepted evidence belongs to another portable program".to_owned());
                }
                Ok(Arc::new(closed.evidence_seals(evidence.seals.clone())))
            })
            .transpose()?;
        let identity = closed.identity();
        let record = terminal_codec::PsiOptimizationExecutionRecord::new(
            optimization::PsiOptimizationSelections::default(),
            identity,
            identity,
        )
        .map_err(|error| format!("{error:?}"))?;
        let artifact = CanonicalTerminalArtifact::from_closed_parts(closed, record, debug.as_ref())
            .map_err(|error| error.to_string())?;
        let artifact = match original.publication_metadata() {
            Some(_) => artifact
                .with_publication_from_prior(original, evidence)
                .map_err(|error| error.to_string())?,
            None => artifact,
        };
        Ok(Self {
            original: prior.identity(),
            artifact: Arc::new(artifact),
        })
    }
    pub fn original(&self) -> terminal_psi::TerminalPsiIdentity {
        self.original
    }
    pub fn artifact(&self) -> &Arc<CanonicalTerminalArtifact> {
        &self.artifact
    }
}

/// Scalar invocation reach over the published logical bodies of the authorized program.
/// Binding joins these exact bodies to the selected target plans.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FoldedEntryReach {
    program: terminal_psi::TerminalPsiIdentity, // Portable artifact identity this reach was captured against.
    target: Arc<str>, // Canonical deployment target name; must match at bind time.
    has_applications: bool, // True when the caller already has bound scalar applications.
    selected: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )>, // Sorted, deduplicated (boundary, machine) pairs from published logical bindings.
    reached: Vec<semantic_vocabulary::BoundaryMachineId>, // Sorted boundary IDs reachable from scalar evaluation roots.
}

impl FoldedEntryReach {
    /// `analyses` are the call analyses of `artifact`'s module, or the
    /// refusal that building them produced.
    pub(crate) fn capture(
        artifact: terminal_codec::TerminalArtifactView<'_>,
        analyses: &crate::execution::CallAnalysesAccess<'_, '_>,
        target: &str,
        bindings: &[terminal_semantics::callable_values::CallableBoundaryImplementation],
        has_applications: bool,
    ) -> Result<Self, String> {
        let module = artifact.module();
        let has_scalar_applications = !module.scalars.scalar_applications.declarations().is_empty();
        let mut selected = Vec::new();
        let mut reached = Default::default();
        if !has_scalar_applications {
            match module.program_entry_contract(target) {
                Ok(_) => {}
                Err(_)
                    if module.interfaces.program_entry_contracts.is_empty()
                        && module
                            .machines
                            .iter()
                            .any(|machine| !machine.blocks.is_empty()) => {}
                Err(reason) => return Err(reason),
            }
        } else {
            let roots: Vec<semantic_vocabulary::MachineId> =
                match module.program_entry_contract(target) {
                    Ok(contract) => vec![contract.entry],
                    Err(reason) if module.interfaces.program_entry_contracts.is_empty() => {
                        let executable: Vec<_> = module
                            .machines
                            .iter()
                            .filter(|machine| !machine.blocks.is_empty())
                            .map(|machine| machine.id)
                            .collect();
                        if executable.is_empty() {
                            return Err(reason);
                        }
                        executable
                    }
                    Err(reason) => return Err(reason),
                };
            selected = bindings
                .iter()
                .map(|binding| (binding.boundary, binding.machine))
                .collect();
            if selected.len() > 1 {
                if !selected.is_sorted() {
                    selected.sort_unstable();
                }
                selected.dedup();
            }
            reached = scalar_boundaries(
                analyses.get().map_err(str::to_owned)?,
                target,
                &roots,
                &selected,
            )?;
        }
        Ok(Self {
            program: artifact.identity(),
            target: Arc::from(target),
            selected,
            reached,
            has_applications,
        })
    }

    pub(crate) fn bind(
        &self,
        artifact: terminal_codec::TerminalArtifactView<'_>,
        target: &str,
        realization: &crate::SelectedProviderRealization,
    ) -> Result<terminal_psi::FoldedConstantClosure, String> {
        if self.program != artifact.identity() || self.target.as_ref() != target {
            return Err("folded scalar entry belongs to another program or deployment".into());
        }
        let module = artifact.module();
        if module.scalars.scalar_applications.declarations().is_empty() {
            return Ok(Default::default());
        }
        // An independent implementation belongs to the separately verified
        // supplier. Layout observations do not evaluate machine bodies. Layout
        // extents using evaluation carry an Evaluate declaration of their own.
        let layout_only = self.reached.is_empty()
            && module
                .scalars
                .scalar_applications
                .declarations()
                .iter()
                .all(|application| {
                    matches!(
                        application,
                        terminal_psi::ScalarApplication::LayoutObservation { .. }
                    )
                });
        let mut local = Vec::new();
        let mut independent = Vec::new();
        for (plan, mode) in realization
            .provider_declarations()
            .iter()
            .zip(realization.composition_modes())
        {
            let rows = selected_checked_invocation_rows(std::slice::from_ref(plan), module)?;
            if layout_only
                && mode == semantic_vocabulary::source_selections::CompositionMode::Independent
            {
                independent.extend(rows);
            } else {
                local.extend(rows);
            }
        }
        if selected_bodies(&local) != self.selected {
            return Err(
                "folded scalar entry differs from the published logical provider bodies".into(),
            );
        }
        local.extend(independent);
        let closure = folded_dependencies_for_rows(module, target, local, &self.reached)?;
        // An artifact that already carries bound scalar applications cannot layer
        // new target-specific provider dependencies on top of them.
        if self.has_applications && !closure.dependencies.is_empty() {
            return Err("folded constant custody requires an unbound portable product".into());
        }
        Ok(closure)
    }
}

fn scalar_boundaries(
    analyses: &ModuleAnalyses<'_>,
    target: &str,
    roots: &[semantic_vocabulary::MachineId],
    selected: &[(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )],
) -> Result<Vec<semantic_vocabulary::BoundaryMachineId>, String> {
    let graph = analyses.calls().with_boundary_calls(selected.to_vec())?;
    Ok(graph
        .from_callables(graph.scalar_evaluation_roots(roots, Some(target))?)?
        .boundaries
        .into_iter()
        .collect())
}

fn selected_bodies(
    rows: &[SelectedCheckedInvocationRow<'_, '_>],
) -> Vec<(
    semantic_vocabulary::BoundaryMachineId,
    semantic_vocabulary::MachineId,
)> {
    let capacity: usize = rows.iter().map(|row| row.candidates.len()).sum();
    let mut selected = Vec::with_capacity(capacity);
    for row in rows {
        for candidate in &row.candidates {
            selected.push((
                candidate.conformance.boundary,
                candidate.conformance.candidate,
            ));
        }
    }
    if selected.len() > 1 {
        if !selected.is_sorted() {
            selected.sort_unstable();
        }
        selected.dedup();
    }
    selected
}

fn folded_dependencies_for_rows(
    module: &terminal_psi::TerminalModule,
    target: &str,
    rows: Vec<SelectedCheckedInvocationRow<'_, '_>>,
    reached: &[semantic_vocabulary::BoundaryMachineId],
) -> Result<terminal_psi::FoldedConstantClosure, String> {
    let target_arc: std::sync::Arc<str> = std::sync::Arc::from(target);
    let mut dependencies = Vec::new();
    for row in rows {
        if row.plan.target.is_empty() {
            return Err("selected provider plan has no deployment target".into());
        }
        if row.plan.target.as_ref() != target {
            return Err("folded scalar evaluation received a plan for another target".into());
        }
        if reached.is_empty() {
            continue;
        }
        let mut plan_digest = None;
        for candidate in row.candidates {
            let candidate = candidate.conformance;
            if reached.binary_search(&candidate.boundary).is_ok() {
                let plan =
                    *plan_digest.get_or_insert_with(|| *row.plan.identity_digest().as_bytes());
                dependencies.push(terminal_psi::FoldedConstantDependency {
                    target: std::sync::Arc::clone(&target_arc),
                    requirement: candidate.source_requirement_identity,
                    plan,
                    candidate: Some(terminal_psi::FoldedConstantCandidate {
                        boundary: candidate.boundary,
                        machine: candidate.candidate,
                        declaration: candidate.provider_declaration.clone(),
                    }),
                });
            }
        }
    }
    if dependencies.len() > 1 {
        if !dependencies.is_sorted() {
            dependencies.sort_unstable();
        }
        dependencies.dedup();
    }
    let target = (!dependencies.is_empty()).then_some(target_arc);
    let closure = terminal_psi::FoldedConstantClosure {
        target,
        dependencies,
    };
    closure.validate(module).map_err(str::to_owned)?;
    Ok(closure)
}

#[cfg(test)]
mod tests {
    use super::FoldedEntryReach;
    use terminal_codec::{CanonicalTerminalArtifact, build_identity_optimization_execution_record};

    #[test]
    fn a_declaration_only_program_has_no_executable_entry_to_fold() {
        let module = terminal_psi::TerminalModule::declarations();
        let record = build_identity_optimization_execution_record(&module).unwrap();
        let program = CanonicalTerminalArtifact::from_parts(module, record, None).unwrap();
        let target = "linux_x86_64";
        let analyses =
            terminal_semantics::synchronous_calls::call_analyses(program.view().module());
        let access =
            crate::execution::CallAnalysesAccess::from(analyses.as_ref().map_err(String::as_str));
        assert!(FoldedEntryReach::capture(program.view(), &access, target, &[], false).is_err());
    }

    #[test]
    fn shared_library_without_entry_contract_requires_executable_body() {
        use semantic_vocabulary::{
            BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId,
            OperationId, ScalarType, ValueId,
        };
        use terminal_psi::{
            Block, MachineContract, Operation, OperationKind, OperationResult, TerminalMachine,
            TerminalMachineResult, Terminator, ValueDeclaration,
        };

        let target = "linux_x86_64";
        let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let result = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type,
            qualifications: Default::default(),
        };
        let make_machine = |blocks: Vec<_>| TerminalMachine {
            id: MachineId::new(1).unwrap(),
            attachment: None,
            structural_places: Default::default(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: blocks.into(),
            ranked_scc: None,
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            contract: MachineContract {
                result: TerminalMachineResult::Scalar(result),
                ..MachineContract::empty(ContractId::new(1).unwrap())
            },
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
        };

        // Positive: a module without ProgramEntry contracts (such as a shared
        // library) succeeds when it carries at least one executable machine body.
        let mut executable = terminal_psi::TerminalModule::declarations();
        executable.machines.push(make_machine(vec![Block {
            assembly_exit: None,
            id: BlockId::new(1).unwrap(),
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(result),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(7),
                },
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: result.id,
                cleanup_actions: Vec::new().into(),
            },
        }]));
        let record = build_identity_optimization_execution_record(&executable).unwrap();
        let program = CanonicalTerminalArtifact::from_parts(executable, record, None).unwrap();
        let analyses =
            terminal_semantics::synchronous_calls::call_analyses(program.view().module());
        let access =
            crate::execution::CallAnalysesAccess::from(analyses.as_ref().map_err(String::as_str));
        assert!(FoldedEntryReach::capture(program.view(), &access, target, &[], false).is_ok());

        // Negative twin: a module with only a bodyless declaration machine and
        // no ProgramEntry contracts still has no executable entry to fold.
        let mut bodyless = terminal_psi::TerminalModule::declarations();
        bodyless.machines.push(make_machine(Vec::new()));
        let record = build_identity_optimization_execution_record(&bodyless).unwrap();
        let program = CanonicalTerminalArtifact::from_parts(bodyless, record, None).unwrap();
        let analyses =
            terminal_semantics::synchronous_calls::call_analyses(program.view().module());
        let access =
            crate::execution::CallAnalysesAccess::from(analyses.as_ref().map_err(String::as_str));
        assert!(FoldedEntryReach::capture(program.view(), &access, target, &[], false).is_err());
    }
}
