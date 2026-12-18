// Freeze the exact target-lowering inputs, `TargetOperationPlan`, and sealed `PreparedExecutionPlan` under a fresh audit token for explicitly requested correspondence replay.

use legalized_operations::PreparedExecutionPlan;
use optimization_unit::OptimizedAbstractProgram;
use provider_admission::AdmittedProviderInstallation;
use std::sync::Arc;
use target_operations::TargetOperationPlan;
use target_vocabulary::publication::SemanticEmissionFacts;
use verified_optimization_input::AdmittedLoweringFacts;

#[derive(Debug, Clone)]
pub struct RetainedTargetOperations(Arc<TargetOperationsForReplay>);

#[derive(Debug)]
pub struct TargetOperationsForReplay {
    publication: SemanticEmissionFacts, // Carries the fresh audit token paired with this archive.
    optimized: OptimizedAbstractProgram,
    lowering: AdmittedLoweringFacts,
    installation: Option<AdmittedProviderInstallation>,
    working: Arc<TargetOperationPlan>,
    prepared: Arc<PreparedExecutionPlan>,
}

pub(crate) fn retain_target_operations(
    facts: &mut SemanticEmissionFacts,
    optimized: OptimizedAbstractProgram,
    lowering: AdmittedLoweringFacts,
    installation: Option<AdmittedProviderInstallation>,
    working: Arc<TargetOperationPlan>,
    prepared: Arc<PreparedExecutionPlan>,
) -> Result<RetainedTargetOperations, &'static str> {
    let plan = prepared.plan();
    if facts.retains_stage_inputs()
        || !lowering.owns_emission_admission(&facts.admission)
        || installation
            .as_ref()
            .is_some_and(|installation| installation.psi() != working.psi)
        || facts.program.psi != working.psi
        || facts.program.entry != working.entry
        || facts.projection.selection != optimized.selections().identity()
        || facts.projection.terminal != optimized.unit().psi
        || facts.projection.final_unit != optimized.unit().identity
        || optimized.plan().psi != working.psi
        || lowering.closed_module().identity() != working.psi
        || plan.psi != working.psi
        || plan.target != working.target
        || plan.entry != working.entry
        || plan.profile != working.profile
        || prepared.receipt().optimization_unit() != optimized.unit().identity
        || prepared.receipt().work_schedule() != optimized.unit().work_schedule
    {
        return Err(
            "retained target operations differ from the emitted program or its sealed execution plan",
        );
    }
    facts.issue_target_audit()?;
    Ok(RetainedTargetOperations(Arc::new(
        TargetOperationsForReplay {
            publication: facts.clone(),
            optimized,
            lowering,
            installation,
            working,
            prepared,
        },
    )))
}

impl RetainedTargetOperations {
    pub fn target_for_correspondence(&self) -> &TargetOperationsForReplay {
        &self.0
    }

    pub fn belongs_to(&self, publication: &SemanticEmissionFacts) -> bool {
        let original = &self.0.publication;
        original.same_target_audit(publication) && original == publication
    }

    /// A direct executable has no object header to join to the retained target.
    /// Check its architecture here without exposing the working program.
    pub fn belongs_to_target(
        &self,
        publication: &SemanticEmissionFacts,
        target: target::NativeTarget,
    ) -> bool {
        self.0.working.target == target && self.belongs_to(publication)
    }
}

impl TargetOperationsForReplay {
    pub fn optimized(&self) -> &OptimizedAbstractProgram {
        &self.optimized
    }
    pub fn lowering_facts(&self) -> &AdmittedLoweringFacts {
        &self.lowering
    }
    pub fn installation(&self) -> Option<&AdmittedProviderInstallation> {
        self.installation.as_ref()
    }
    pub fn target(&self) -> target::NativeTarget {
        self.working.target
    }
    pub fn execution_plan(&self) -> &PreparedExecutionPlan {
        &self.prepared
    }
    pub fn working_program_for_validation(&self) -> &TargetOperationPlan {
        &self.working
    }
    #[cfg(any(test, feature = "test-support"))]
    pub fn boundary_origins(&self) -> BoundaryOriginFacts<'_> {
        BoundaryOriginFacts::from_lowering(&self.lowering, self.installation.as_ref())
    }
}

/// Exact boundary sources used to verify one target execution plan.
#[derive(Debug, Clone, Copy)]
pub struct BoundaryOriginFacts<'a> {
    pub program_entry: Option<target_operations::ProgramEntryOrigin>,
    pub installation: Option<&'a AdmittedProviderInstallation>,
    pub target_context: Option<&'a psi_target_layouts::TerminalTargetContext>,
    pub module: &'a terminal_psi::TerminalModule,
}

impl<'a> BoundaryOriginFacts<'a> {
    pub fn from_lowering(
        input: &'a AdmittedLoweringFacts,
        installation: Option<&'a AdmittedProviderInstallation>,
    ) -> Self {
        Self {
            program_entry: input.program_entry().map(|call| {
                target_operations::ProgramEntryOrigin {
                    boundary: call.boundary(),
                    entry: call.entry(),
                    source_signature: call.source_signature(),
                }
            }),
            installation,
            target_context: input.target_context(),
            module: input.module(),
        }
    }
}

impl PartialEq for RetainedTargetOperations {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for RetainedTargetOperations {}
