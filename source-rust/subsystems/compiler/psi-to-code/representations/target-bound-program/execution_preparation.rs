//! Keep the selected worker and result fields together for native lowering.
// Role: pairs prepared owned-activation workers with their step/open-lease owner homes for native target layout admission.
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::BoundaryMachineId;
use terminal_semantics::calls::owned_activation::{
    PreparationShape, StepShape, open_lease_shape, prepare_shape, step_shape,
};

pub(super) type StepEntries = Vec<(BoundaryMachineId, StepShape)>;

/// Ordinary opaque declarations supply no layout. A core preparation vouches
/// for its ready owner, a matching step vouches for its parked owner, and an
/// open-lease boundary vouches for its suspension lease owner.
pub(super) fn owner_homes(
    module: &terminal_psi::TerminalModule,
    reach: &native_execution_reach::ExecutionReach,
    target: target::NativeTarget,
    prepared: &[PreparedWorker],
    parent: Option<&crate::TargetBoundReach>,
) -> Result<(Vec<runtime_abi::ExecutionOwnerHome>, StepEntries), &'static str> {
    let mut homes = parent.map_or_else(Vec::new, |parent_reach| {
        parent_reach.execution_owners().to_vec()
    });
    let home = |ty| {
        runtime_abi::ExecutionOwnerHome::for_target(ty, target)
            .ok_or("the activation owner has no native address geometry")
    };
    for worker in prepared {
        homes.push(home(worker.shape().owner_type)?);
    }
    let mut steps = Vec::new();
    for id in reach.boundaries() {
        let boundary = module
            .boundary_machine(*id)
            .ok_or("reached activation boundary is absent")?;
        let Some(execution) = boundary
            .declaration
            .as_ref()
            .map(|declaration| declaration.execution)
        else {
            continue;
        };
        if execution
            == terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                ActivationOperation::OpenLease,
            )
        {
            let matched = prepared.iter().find_map(|worker| {
                open_lease_shape(module, boundary, worker.shape().selected.preparation).ok()
            });
            if let Some(shape) = matched {
                homes.push(home(shape.lease_owner)?);
            } else if parent.is_none() {
                return Err("native open_lease needs the preparation of its owner");
            }
            continue;
        }
        if !matches!(
            execution,
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                ActivationOperation::StepFixed
                    | ActivationOperation::StepFixedProgress
                    | ActivationOperation::StepSplit
                    | ActivationOperation::StepSplitProgress
            )
        ) {
            continue;
        }
        let shape = match parent.and_then(|parent_reach| parent_reach.step(*id)) {
            Some(inherited) => *inherited,
            None => {
                let owner = boundary
                    .structural_parameters
                    .first()
                    .ok_or("native step does not consume one prepared owner")?;
                let mut matched = prepared
                    .iter()
                    .map(PreparedWorker::shape)
                    .filter(|worker| worker.owner_type == owner.structural_type);
                let (Some(worker), None) = (matched.next(), matched.next()) else {
                    return Err("native step needs the unique preparation of its owner");
                };
                step_shape(module, boundary, worker.selected.preparation)?
            }
        };
        homes.push(home(shape.suspended_owner)?);
        steps.push((*id, shape));
    }
    if homes.len() > 1 {
        homes.sort_unstable_by_key(|home| home.ty());
        homes.dedup();
    }
    Ok((homes, steps))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreparedWorker {
    artifact: terminal_psi::TerminalPsiIdentity, // Canonical artifact that owns this preparation boundary.
    shape: PreparationShape, // Validated ready-owner and entry-machine shape for the preparation.
}

impl PreparedWorker {
    pub fn is_preparation(boundary: &terminal_psi::BoundaryMachineDeclaration) -> bool {
        boundary.declaration.as_ref().is_some_and(|declaration| {
            matches!(
                declaration.execution,
                terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                    ActivationOperation::Prepare
                )
            )
        })
    }

    pub fn for_boundary(
        artifact: terminal_codec::TerminalArtifactView<'_>,
        id: BoundaryMachineId,
    ) -> Result<Self, &'static str> {
        let module = artifact.module();
        let boundary = module
            .boundary_machine(id)
            .ok_or("native call names an absent boundary")?;
        Ok(Self {
            artifact: artifact.identity(),
            shape: prepare_shape(module, boundary)?,
        })
    }

    pub const fn shape(&self) -> PreparationShape {
        self.shape
    }

    pub(crate) fn matches(&self, artifact: terminal_psi::TerminalPsiIdentity) -> bool {
        self.artifact == artifact
    }
}
