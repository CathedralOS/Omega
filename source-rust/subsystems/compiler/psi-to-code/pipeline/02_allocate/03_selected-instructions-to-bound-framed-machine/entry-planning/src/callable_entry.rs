// Support module for `entry-planning` that combines a framed body's physical
// ABI and measured CPU footprint to select identity transport or a planned entry bridge.
use std::sync::Arc;

use calling_conventions::BoundaryEntryPlan;
use function_identity::MachineFunctionIdentity;
use physical_recipes::callable_entry::{
    CallableContext, CallableEntry, CallableEntryPlan, CallableInstructions, EntryRequestError,
    PrivateEntry, PrivateEntryParts, plan_callable_entry,
};
use physical_recipes::native_entry_bridge::{InstalledInterruptEntryPlan, NativeEntryBridgeError};

pub type PlannedCallableEntryTransport =
    CallableEntry<crate::PhysicalRecipeOrigin, crate::body_cpu::PlannedBodyCpuState>;
pub type PlannedPrivateEntry =
    PrivateEntry<crate::PhysicalRecipeOrigin, crate::body_cpu::PlannedBodyCpuState>;

#[derive(Debug)]
pub enum CallableEntryError {
    Mismatch(&'static str),
    NativeEntryBridge(NativeEntryBridgeError),
    Cpu(Arc<str>),
    Request(EntryRequestError),
}
use CallableEntryError as Error;
impl std::fmt::Display for Error {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Mismatch(reason) => formatter.write_str(reason),
            Self::Cpu(reason) => formatter.write_str(reason),
            Self::NativeEntryBridge(error) => write!(formatter, "native entry transport: {error}"),
            Self::Request(error) => error.fmt(formatter),
        }
    }
}
impl std::error::Error for Error {}

pub fn plan_private_function_entry(
    identity: MachineFunctionIdentity,
    body: &frame_planning::PhysicalFrameProgram,
    installations: installation_admission::EntryInstallationResources<'_>,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: &[u32],
    installed_plan: Option<InstalledInterruptEntryPlan>,
) -> Result<PlannedPrivateEntry, Error> {
    let transport = plan_entry_transport(
        body,
        body.instructions.entry,
        installations,
        inbound,
        inbound_ordinals,
        installed_plan.map(|plan| (identity, plan)),
        false,
    )?;
    Ok(PrivateEntry::from_planner(
        crate::PhysicalRecipeOrigin(()),
        PrivateEntryParts {
            identity,
            transport,
        },
    ))
}

pub fn plan_callable_entry_transport(
    body: &frame_planning::PhysicalFrameProgram,
    installations: installation_admission::EntryInstallationResources<'_>,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: &[u32],
) -> Result<PlannedCallableEntryTransport, Error> {
    plan_entry_transport(
        body,
        body.instructions.entry,
        installations,
        inbound,
        inbound_ordinals,
        None,
        false,
    )
}

/// Plan inbound ABI transport for one foreign shared-library export (function
/// or `PrivateCallbackSlot` target) inside a streamed body. Emits a native
/// entry bridge whenever parameter/result placement differs from the internal
/// ABI or when the body touches floating-point/vector control state so foreign
/// callers always observe canonical MXCSR/FPCR handling.
pub fn plan_streamed_foreign_export_entry(
    body: &crate::streaming::StreamedPreparedBody,
    machine: semantic_vocabulary::MachineId,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: &[u32],
) -> Result<PlannedCallableEntryTransport, Error> {
    let frame = &body.program().frame;
    let measurement = if machine == frame.instructions.entry {
        None
    } else {
        Some(frame_planning::body_cpu::merge_streamed_entry_cpu(
            body.cpu_summaries(),
            &frame.instructions.contracts,
            frame.instructions.physical().model(),
            machine,
        ))
    };
    let cpu = crate::body_cpu::plan_from_measurement(
        frame,
        measurement
            .as_ref()
            .unwrap_or_else(|| frame.entry_cpu.as_ref()),
        machine,
        inbound.state.preemption,
    )
    .map_err(|reason| Error::Cpu(Arc::from(reason)))?;
    let touches_floating_state =
        cpu.effects()
            .machine_state()
            .intersection(calling_conventions::MachineStateSet::new([
                calling_conventions::MachineState::VectorRegisters,
                calling_conventions::MachineState::ControlState,
            ]))
            != calling_conventions::MachineStateSet::default();
    plan_entry_transport_with_cpu(
        frame,
        machine,
        cpu,
        body.installations().for_entry_planning(),
        inbound,
        inbound_ordinals,
        None,
        touches_floating_state,
    )
}

/// A prepared worker is an ordinary reached machine in the physical unit.
/// Its own ABI and CPU footprint govern its entry even when it is not the root.
pub(crate) fn plan_streamed_fixed_worker_entry(
    body: &frame_planning::PhysicalFrameProgram,
    cpu_summaries: &[frame_planning::body_cpu::StreamedFunctionCpuSummary],
    worker: semantic_vocabulary::MachineId,
    installations: installation_admission::EntryInstallationResources<'_>,
) -> Result<PlannedCallableEntryTransport, Error> {
    let abi = body
        .instructions
        .contracts
        .function_abi(worker)
        .ok_or(Error::Mismatch("fixed worker has no physical ABI"))?;
    let inbound = abi
        .ordinary_entry
        .as_deref()
        .ok_or(Error::Mismatch("fixed worker has no ordinary entry ABI"))?;
    let ordinals = (0..inbound.plan().call.parameters.len())
        .map(|index| {
            u32::try_from(index)
                .map_err(|_| Error::Mismatch("fixed worker parameter ordinal overflows"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let measurement = if worker == body.instructions.entry {
        None
    } else {
        Some(frame_planning::body_cpu::merge_streamed_entry_cpu(
            cpu_summaries,
            &body.instructions.contracts,
            body.instructions.physical().model(),
            worker,
        ))
    };
    let cpu = crate::body_cpu::plan_from_measurement(
        body,
        measurement
            .as_ref()
            .unwrap_or_else(|| body.entry_cpu.as_ref()),
        worker,
        inbound.plan().state.preemption,
    )
    .map_err(|reason| Error::Cpu(Arc::from(reason)))?;
    plan_entry_transport_with_cpu(
        body,
        worker,
        cpu,
        installations,
        inbound.plan(),
        &ordinals,
        None,
        false,
    )
}

fn plan_entry_transport(
    body: &frame_planning::PhysicalFrameProgram,
    machine: semantic_vocabulary::MachineId,
    installations: installation_admission::EntryInstallationResources<'_>,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: &[u32],
    installed_plan: Option<(MachineFunctionIdentity, InstalledInterruptEntryPlan)>,
    force_bridge: bool,
) -> Result<PlannedCallableEntryTransport, Error> {
    let cpu = crate::body_cpu::plan(body, machine, inbound.state.preemption)
        .map_err(|reason| Error::Cpu(Arc::from(reason)))?;
    plan_entry_transport_with_cpu(
        body,
        machine,
        cpu,
        installations,
        inbound,
        inbound_ordinals,
        installed_plan,
        force_bridge,
    )
}

fn plan_entry_transport_with_cpu(
    body: &frame_planning::PhysicalFrameProgram,
    machine: semantic_vocabulary::MachineId,
    cpu: crate::body_cpu::PlannedBodyCpuState,
    installations: installation_admission::EntryInstallationResources<'_>,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: &[u32],
    installed_plan: Option<(MachineFunctionIdentity, InstalledInterruptEntryPlan)>,
    force_bridge: bool,
) -> Result<PlannedCallableEntryTransport, Error> {
    let source = &body.instructions;
    let abi = source
        .contracts
        .function_abi(machine)
        .ok_or(Error::Mismatch("callable body entry plan missing"))?;
    let CallableEntryPlan {
        request,
        is_identity_transport,
    } = plan_callable_entry(
        source.machine.target,
        abi,
        cpu.effects().clone(),
        inbound,
        inbound_ordinals.iter().copied(),
    )
    .map_err(Error::Request)?;
    let (bridge, effects) = match installed_plan {
        Some((identity, plan)) => {
            let handler = installations.handler().ok_or(Error::Mismatch(
                "installed private entry has no retained execution domain",
            ))?;
            if handler.function != identity
                || handler.contract.inbound() != inbound
                || handler.contract.inbound_ordinals() != inbound_ordinals
            {
                return Err(Error::Mismatch(
                    "installed private entry changed its execution domain",
                ));
            }
            let bridge =
                crate::native_entry_bridge::plan_installed_interrupt_entry_bridge(request, plan)
                    .map_err(Error::NativeEntryBridge)?;
            let effects = bridge.complete_effects().clone();
            (Some(bridge), effects)
        }
        None => {
            if installations.handler().is_some() {
                return Err(Error::Mismatch(
                    "a privileged installed body cannot become an ordinary callable entry",
                ));
            }
            // Skip emitting a bridge stub when inbound and internal ABIs already
            // match and no foreign floating-control envelope is required, while
            // still checking the body's complete effects against an empty bridge.
            if is_identity_transport && !force_bridge {
                let effects = request
                    .checked_complete_effects(&calling_conventions::StateEffectsEvidence::empty())
                    .map_err(Error::NativeEntryBridge)?;
                (None, effects)
            } else {
                let bridge = crate::native_entry_bridge::plan_native_entry_bridge(request)
                    .map_err(Error::NativeEntryBridge)?;
                let effects = bridge.complete_effects().clone();
                (Some(bridge), effects)
            }
        }
    };
    Ok(CallableEntry::from_planner(
        crate::PhysicalRecipeOrigin(()),
        CallableInstructions {
            context: CallableContext {
                psi: source.psi,
                entry: machine,
                inbound: inbound.clone(),
                ordinals: inbound_ordinals.to_vec(),
                effects,
            },
            cpu,
            bridge,
        },
    ))
}
