/*
Physical authority observations over the shared canonical synchronous closure.

`AuthorityGraph` pairs `terminal_semantics::synchronous_calls::SynchronousCallGraph` with
native-owned physical mechanism observations (`PortWrite`, register/descriptor
operations, and admitted static-interrupt `Scope` installations).
*/

use abstract_operations::{AbstractFunction, AbstractOperation};
use arena::IdSet;
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
use terminal_authority_receipts::{
    CheckedPhysicalTerminalMechanismIdentity, TerminalAuthorityClosureLeafOrigin,
    TerminalMechanismIdentity,
};
use terminal_psi::RegisterTargetApplicability;

use super::{PhysicalAuthorityUse, physical_authority_use};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ReachableCheckedOperation {
    pub(crate) origin: TerminalAuthorityClosureLeafOrigin,
    pub(crate) service: semantic_vocabulary::ServiceId,
    pub(crate) mechanism: TerminalMechanismIdentity,
}

pub(crate) struct ReachableAuthorityEdges {
    pub(crate) boundaries: Vec<BoundaryMachineId>,
    pub(crate) checked_operations: Vec<ReachableCheckedOperation>,
}

pub(crate) struct AuthorityGraph<'a> {
    input: &'a crate::AdmissionSource<'a>,
    functions: Vec<(MachineId, &'a AbstractFunction)>,
    calls: terminal_semantics::synchronous_calls::SynchronousCallGraph<'a>,
    target_profile: target::TargetProfile,
    installed_scopes: Vec<&'a crate::AdmittedInstalledInterruptScope>,
    has_install_boundary: bool,
    callback_targets: Vec<((MachineId, OperationId), MachineId)>,
}

impl<'a> AuthorityGraph<'a> {
    /// `analyses` are the admitted program's shared analyses, or `None` when
    /// they could not be built.
    pub(crate) fn new(
        input: &'a crate::AdmissionSource<'a>,
        analyses: Option<&'a terminal_semantics::ModuleAnalyses<'_>>,
        target_profile: target::TargetProfile,
        installed: &'a crate::AdmittedInstalledInterruptCohort,
    ) -> Result<Self, String> {
        let plan = input.plan();
        let mut functions: Vec<_> = plan
            .functions
            .iter()
            .map(|function| (function.machine, function))
            .collect();
        if functions.len() > 1 {
            if !functions.is_sorted_by_key(|(machine, _)| *machine) {
                functions.sort_unstable_by_key(|(machine, _)| *machine);
            }
            if let Some(pair) = functions.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(format!(
                    "abstract operation plan repeats machine {:?}",
                    pair[0].0
                ));
            }
        }
        if functions
            .binary_search_by_key(&plan.entry, |(machine, _)| *machine)
            .is_err()
        {
            return Err(format!(
                "abstract operation plan entry {:?} has no function",
                plan.entry
            ));
        }
        let bridge = input
            .selected_program_entry_call()
            .map(|entry| (entry.boundary(), entry.entry()));
        let calls =
            crate::adapters::admission_call_graph(input.module(), analyses, bridge, Vec::new())?;
        if installed.psi() != plan.psi {
            return Err("authority review installation belongs to another Terminal program".into());
        }
        let mut scopes: Vec<_> = installed.scopes().iter().collect();
        if scopes.len() > 1 {
            if !scopes.is_sorted_by_key(|scope| (scope.machine(), scope.operation())) {
                scopes.sort_unstable_by_key(|scope| (scope.machine(), scope.operation()));
            }
            if scopes.windows(2).any(|pair| {
                (pair[0].machine(), pair[0].operation()) == (pair[1].machine(), pair[1].operation())
            }) {
                return Err("authority review repeats an installed Scope operation".into());
            }
        }
        let module = input.module();
        let has_install_boundary = module.interfaces.boundary_machines.iter().any(|row| {
            row.declaration
                .as_ref()
                .and_then(|row| row.execution.static_interrupt_operation())
                == Some(language_core::static_interrupts::StaticInterruptOperation::Install)
        });
        let mut callback_targets = Vec::new();
        if !module.interfaces.callback_applications.is_empty() {
            let mut machines_by_callable: Vec<(terminal_psi::TerminalIdentityIndex, usize)> =
                module
                    .machines
                    .iter()
                    .enumerate()
                    .filter_map(|(index, machine)| {
                        let decl = machine.declaration.as_ref()?;
                        functions
                            .binary_search_by_key(&machine.id, |(id, _)| *id)
                            .is_ok()
                            .then_some((decl.callable, index))
                    })
                    .collect();
            if machines_by_callable.len() > 1
                && !machines_by_callable.is_sorted_by_key(|(callable, _)| *callable)
            {
                machines_by_callable.sort_unstable_by_key(|(callable, _)| *callable);
            }
            for callback in &module.interfaces.callback_applications {
                let start = machines_by_callable
                    .partition_point(|(callable, _)| *callable < callback.body.callable);
                for &(callable, index) in &machines_by_callable[start..] {
                    if callable != callback.body.callable {
                        break;
                    }
                    let candidate = &module.machines[index];
                    if candidate.declaration.as_ref() == Some(&callback.body) {
                        callback_targets.push((
                            (callback.registrar_machine, callback.registrar),
                            candidate.id,
                        ));
                    }
                }
            }
            if callback_targets.len() > 1 {
                if !callback_targets.is_sorted() {
                    callback_targets.sort_unstable();
                }
                callback_targets.dedup();
            }
        }
        Ok(Self {
            input,
            functions,
            calls,
            target_profile,
            installed_scopes: scopes,
            has_install_boundary,
            callback_targets,
        })
    }

    fn function(&self, machine: MachineId) -> Option<&'a AbstractFunction> {
        self.functions
            .binary_search_by_key(&machine, |(id, _)| *id)
            .ok()
            .map(|index| self.functions[index].1)
    }

    fn installed_scope(
        &self,
        operation: (MachineId, OperationId),
    ) -> Option<&crate::AdmittedInstalledInterruptScope> {
        let scopes = &self.installed_scopes;
        let index = scopes
            .binary_search_by_key(&operation, |scope| (scope.machine(), scope.operation()))
            .ok()?;
        Some(scopes[index])
    }

    pub(crate) fn reachable_authority_edges(
        &self,
        entry: MachineId,
    ) -> Result<ReachableAuthorityEdges, String> {
        let mut pending = vec![entry];
        let mut visited = IdSet::default();
        let mut seen_boundaries = IdSet::default();
        let mut boundaries = Vec::new();
        let mut checked_operations = Vec::new();
        while let Some(root) = pending.pop() {
            // Any concrete callback passed to an unresolved callable formal is
            // already pushed to `pending` when its caller's `SelectMachine` or
            // registrar site is visited below.
            let (reached, _) = self.calls.from_root_with_callback_invocations(root)?;
            for boundary in reached.boundaries {
                if !seen_boundaries.insert(boundary) {
                    continue;
                }
                boundaries.push(boundary);
                let module = self.input.module();
                let declaration = module
                    .boundary_machine(boundary)
                    .ok_or("authority graph has no reached boundary")?;
                if declaration.declaration.as_ref().is_some_and(|d| {
                    matches!(
                        d.execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                            language_core::sealed_intrinsics::ActivationOperation::StepFixed
                                | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                                | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                                | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress,
                        )
                    )
                }) {
                    // Preparation takes custody without running the body. Each
                    // reached step must admit the exact worker it can start or resume.
                    let preparation = terminal_semantics::calls::owned_activation::preparation_for(
                        module,
                        declaration,
                    )?;
                    let step = terminal_semantics::calls::owned_activation::step_shape(
                        module,
                        declaration,
                        preparation,
                    )?;
                    pending.push(step.selected.entry_machine);
                }
            }
            for terminal_machine in reached.machines {
                let machine = terminal_machine.id;
                if !visited.insert(machine) {
                    continue;
                }
                let function = self.function(machine).ok_or_else(|| {
                    format!("reachable internal call names absent machine {machine:?}")
                })?;
                let mut scalars = None;
                for operation in function.operations() {
                    if self.has_install_boundary
                        && let AbstractOperation::BoundaryCall {
                            boundary,
                            psi_operation,
                            ..
                        } = operation
                        && self
                            .input
                            .module()
                            .boundary_machine(*boundary)
                            .and_then(|row| row.declaration.as_ref())
                            .and_then(|row| row.execution.static_interrupt_operation())
                            == Some(
                                language_core::static_interrupts::StaticInterruptOperation::Install,
                            )
                    {
                        let scope = self
                            .installed_scope((machine, *psi_operation))
                            .filter(|scope| scope.boundary() == *boundary)
                            .ok_or_else(|| {
                                format!(
                                    "installation {psi_operation:?} has no exact admitted authority inputs"
                                )
                            })?;
                        let origin = TerminalAuthorityClosureLeafOrigin::CheckedIntrinsic {
                            machine,
                            operation: *psi_operation,
                        };
                        let mechanism =
                            native_intrinsics::CompilerIntrinsicExecutionIdentity::StaticInterrupt(
                                language_core::static_interrupts::StaticInterruptOperation::Install,
                            )
                            .into();
                        record_checked_operation(
                            &mut checked_operations,
                            ReachableCheckedOperation {
                                origin,
                                service: scope.service(),
                                mechanism,
                            },
                        )?;
                        pending.extend([scope.validator(), scope.work()]);
                    }
                    // Selected runtime callbacks and registered callback applications
                    // reachable from the entry bring their physical authorities into
                    // the reviewed closure while dormant bodies stay excluded.
                    match operation {
                        AbstractOperation::SelectMachine { descriptor, .. } => {
                            let selected = self
                                .input
                                .module()
                                .execution
                                .callables
                                .descriptor(*descriptor)
                                .ok_or_else(|| {
                                    format!(
                                        "reachable machine {machine:?} selects absent machine descriptor {descriptor:?}"
                                    )
                                })?;
                            pending.push(selected.machine);
                        }
                        AbstractOperation::BoundaryCall { psi_operation, .. }
                            if !self.callback_targets.is_empty() =>
                        {
                            let key = (machine, *psi_operation);
                            let start = self
                                .callback_targets
                                .partition_point(|(site, _)| *site < key);
                            for &(site, target) in &self.callback_targets[start..] {
                                if site != key {
                                    break;
                                }
                                pending.push(target);
                            }
                        }
                        _ => {}
                    }
                    match physical_authority_use(operation) {
                        PhysicalAuthorityUse::None => {}
                        PhysicalAuthorityUse::CheckedPortWrite {
                            service,
                            port,
                            operation,
                        } => {
                            if self.target_profile.native_target().architecture
                                != target::Architecture::X86_64
                            {
                                return Err(format!(
                                    "reachable machine {machine:?} uses x86 PortWrite on non-x86 target profile `{}`",
                                    self.target_profile.target_name(),
                                ));
                            }
                            let mechanism: TerminalMechanismIdentity =
                                CheckedPhysicalTerminalMechanismIdentity::port_write(
                                    self.target_profile,
                                    port,
                                )
                                .into();
                            let origin = TerminalAuthorityClosureLeafOrigin::CheckedPhysical {
                                machine,
                                operation,
                            };
                            record_checked_operation(
                                &mut checked_operations,
                                ReachableCheckedOperation {
                                    origin,
                                    service,
                                    mechanism,
                                },
                            )?;
                        }
                        PhysicalAuthorityUse::CheckedRegister {
                            service,
                            register_operation,
                            port_value,
                            operation,
                        } => {
                            let target_architecture =
                                self.target_profile.native_target().architecture;
                            let portable_cpu_hint = matches!(
                                register_operation,
                                terminal_psi::RegisterOperation::CpuPause
                                    | terminal_psi::RegisterOperation::PrefetchRead { .. }
                            ) && matches!(
                                target_architecture,
                                target::Architecture::X86_64 | target::Architecture::Aarch64
                            );
                            if !portable_cpu_hint
                                && !matches!(
                                    (
                                        register_operation.target_applicability(),
                                        target_architecture,
                                    ),
                                    (
                                        RegisterTargetApplicability::Aarch64,
                                        target::Architecture::Aarch64
                                    ) | (
                                        RegisterTargetApplicability::X86_64,
                                        target::Architecture::X86_64
                                    )
                                )
                            {
                                let architecture = register_operation
                                    .target_applicability()
                                    .architecture_name();
                                return Err(format!(
                                    "reachable machine {machine:?} uses {architecture} register access outside its target profile `{}`",
                                    self.target_profile.target_name(),
                                ));
                            }
                            if matches!(
                                register_operation,
                                terminal_psi::RegisterOperation::InterruptControl(_)
                                    | terminal_psi::RegisterOperation::SystemRead(
                                        terminal_psi::SystemRegister::Control(
                                            language_core::inline_assembly::AsmControlRegister::Cr3
                                        )
                                    )
                                    | terminal_psi::RegisterOperation::SystemWrite(
                                        terminal_psi::SystemRegister::Control(
                                            language_core::inline_assembly::AsmControlRegister::Cr3
                                        )
                                    )
                            ) && self.target_profile != target::TargetProfile::UefiX64
                            {
                                return Err(format!(
                                    "reachable machine {machine:?} uses privileged machine/interrupt control outside a privileged firmware target (`{}`)",
                                    self.target_profile.target_name(),
                                ));
                            }
                            if service.is_some() != register_operation.requires_service_authority()
                            {
                                return Err(format!(
                                    "register access {operation:?} disagrees with catalog service authority"
                                ));
                            }
                            let Some(service) = service else {
                                continue;
                            };
                            if let Some(port_value) = port_value
                                && matches!(
                                    register_operation,
                                    terminal_psi::RegisterOperation::PortWrite
                                        | terminal_psi::RegisterOperation::PortWrite16
                                        | terminal_psi::RegisterOperation::PortWrite32
                                )
                                && let Some((_, semantic_vocabulary::IntegerValue::Unsigned(raw))) =
                                    scalars
                                        .get_or_insert_with(|| {
                                            terminal_semantics::MachineScalarIndex::new(
                                                terminal_machine,
                                            )
                                        })
                                        .constant_value(port_value)
                                && let Ok(fixed_port) = u16::try_from(raw)
                            {
                                let mechanism: TerminalMechanismIdentity =
                                    CheckedPhysicalTerminalMechanismIdentity::port_write(
                                        self.target_profile,
                                        fixed_port,
                                    )
                                    .into();
                                let origin = TerminalAuthorityClosureLeafOrigin::CheckedPhysical {
                                    machine,
                                    operation,
                                };
                                record_checked_operation(
                                    &mut checked_operations,
                                    ReachableCheckedOperation {
                                        origin,
                                        service,
                                        mechanism,
                                    },
                                )?;
                                continue;
                            }
                            let intrinsic = native_intrinsics::CompilerIntrinsicExecutionIdentity::checked_register(register_operation)
                                .ok_or_else(|| format!("register access {operation:?} has no admitted compiler catalog identity"))?;
                            let origin = TerminalAuthorityClosureLeafOrigin::CheckedIntrinsic {
                                machine,
                                operation,
                            };
                            let mechanism = intrinsic.into();
                            record_checked_operation(
                                &mut checked_operations,
                                ReachableCheckedOperation {
                                    origin,
                                    service,
                                    mechanism,
                                },
                            )?;
                        }
                        PhysicalAuthorityUse::CheckedPrivilegeExit {
                            machine_control,
                            interrupt_control,
                            kind,
                            edge,
                        } => {
                            let register_operation =
                                terminal_psi::RegisterOperation::PrivilegeExit(kind);
                            if self.target_profile.native_target().architecture
                                != target::Architecture::X86_64
                            {
                                return Err(format!(
                                    "reachable machine {machine:?} uses x86_64 privilege exit outside its target profile `{}`",
                                    self.target_profile.target_name(),
                                ));
                            }
                            if self.target_profile != target::TargetProfile::UefiX64 {
                                return Err(format!(
                                    "reachable machine {machine:?} uses privilege exit outside a privileged firmware target (`{}`)",
                                    self.target_profile.target_name(),
                                ));
                            }
                            let _ = interrupt_control;
                            let intrinsic = native_intrinsics::CompilerIntrinsicExecutionIdentity::checked_register(register_operation)
                                .ok_or_else(|| format!("privilege exit {edge:?} has no admitted compiler catalog identity"))?;
                            let origin = TerminalAuthorityClosureLeafOrigin::CheckedTerminator {
                                machine,
                                edge,
                            };
                            let mechanism = intrinsic.into();
                            record_checked_operation(
                                &mut checked_operations,
                                ReachableCheckedOperation {
                                    origin,
                                    service: machine_control,
                                    mechanism,
                                },
                            )?;
                        }
                    }
                }
            }
        }
        if boundaries.len() > 1 && !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        if checked_operations.is_empty() {
            return Ok(ReachableAuthorityEdges {
                boundaries,
                checked_operations: Vec::new(),
            });
        }
        if checked_operations.len() > 1 && !checked_operations.is_sorted_by_key(|(site, _)| *site) {
            checked_operations.sort_unstable_by_key(|(site, _)| *site);
        }
        let mut deduped = Vec::with_capacity(checked_operations.len());
        let mut previous_site: Option<terminal_authority_receipts::CheckedRootSite> = None;
        for (site, instruction) in checked_operations {
            if previous_site == Some(site) {
                if deduped.last() != Some(&instruction) {
                    return Err(format!(
                        "checked operation {site:?} claims distinct mechanisms or services"
                    ));
                }
                continue;
            }
            previous_site = Some(site);
            deduped.push(instruction);
        }
        Ok(ReachableAuthorityEdges {
            boundaries,
            checked_operations: deduped,
        })
    }
}

fn record_checked_operation(
    operations: &mut Vec<(
        terminal_authority_receipts::CheckedRootSite,
        ReachableCheckedOperation,
    )>,
    instruction: ReachableCheckedOperation,
) -> Result<(), String> {
    let site = instruction
        .origin
        .checked_root_site()
        .ok_or_else(|| "checked operation has no machine/operation custody".to_owned())?;
    operations.push((site, instruction));
    Ok(())
}
