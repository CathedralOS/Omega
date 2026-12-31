//! Build one closed token graph for the selected entry and installed handlers.
//! Summary roots below the input count denote structural arguments. Other
//! roots are module-local storage and must not cross an artifact boundary.
mod flow;

use super::sync_model::token_wait_dag::{
    self as dag, Effect, Failure, Handler, Kind, PlacePath, ResourceRole, Site, Token, Wait,
};
use super::{PrivateWaitFailure, ProgressFailure, ProgressScope, ProgressStart};
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
use std::sync::Arc;
use terminal_psi::{OverlappingFields, TerminalModule};

pub enum TokenCall {
    Local(MachineId),
    PendingProvider,
    Imported(Arc<TokenSummary>),
    UnresolvedImport,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Held {
    kind: Kind,
    resource: PlacePath,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct WaitTarget {
    role: ResourceRole,
    target: PlacePath,
    paired: Vec<usize>,
}

impl WaitTarget {
    fn new(role: ResourceRole, target: PlacePath) -> Self {
        Self {
            role,
            target,
            paired: Vec::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Action {
    Local,
    Crash,
    Abort,
    BackEdge,
    Ranked,
    Store,
    Foreign,
    Block,
    InternalWaitWake,
    Suspend,
    InternalPark,
    Wait(WaitTarget),
    Callback(WaitTarget),
    Unknown,
    MissingImport,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Snapshot {
    machine: MachineId,
    operation: OperationId,
    live: Vec<Held>,
    action: Action,
    /// True for sites instantiated from an asynchronously spawned `TaskWorker`.
    /// Spawner stack tokens never propagate onto already-spawned concurrent tasks.
    spawned: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TokenSummary {
    sites: Vec<Snapshot>,
    handlers: Vec<PlacePath>,
    inputs: usize,
    returned_origin: Option<PlacePath>,
    returned_task_pool: Option<PlacePath>,
}

fn unknown() -> PlacePath {
    PlacePath {
        root: None,
        path: Vec::new(),
    }
}

impl TokenSummary {
    pub fn invocation_scope(&self) -> ProgressScope {
        if self
            .sites
            .iter()
            .any(|site| matches!(site.action, Action::Wait(_) | Action::Callback(_)))
        {
            ProgressScope::OpenInterface
        } else {
            ProgressScope::Executable
        }
    }

    fn verify(&self, module: &TerminalModule) -> Option<PrivateWaitFailure> {
        let first = self.sites.first()?;
        let Ok(fields) =
            OverlappingFields::from_applications(&module.layouts.target_layout_applications)
        else {
            return Some(first.failure(ProgressFailure::TokenAlias));
        };
        let handlers: Vec<_> = self
            .handlers
            .iter()
            .map(|lock| Handler {
                lock,
                covered_by_mask: false,
            })
            .collect();
        let live: Vec<Vec<_>> = self
            .sites
            .iter()
            .map(|site| {
                site.live
                    .iter()
                    .map(|held| Token {
                        kind: held.kind,
                        resource: &held.resource,
                    })
                    .collect()
            })
            .collect();
        let callbacks: Vec<_> = self
            .sites
            .iter()
            .map(|site| {
                if let Action::Callback(wait) = &site.action {
                    Some(Wait {
                        role: wait.role,
                        target: &wait.target,
                        smaller_slots: &[],
                        paired_slots: &wait.paired,
                    })
                } else {
                    None
                }
            })
            .collect();
        let sites: Vec<_> = self
            .sites
            .iter()
            .zip(&live)
            .zip(&callbacks)
            .map(|((site, live), callback)| Site {
                live,
                handlers: &handlers,
                effect: match &site.action {
                    Action::Local => Effect::Local,
                    Action::Crash => Effect::RecoverableCrash,
                    Action::Abort => Effect::DomainAbort,
                    Action::BackEdge => Effect::UnrankedBackEdge,
                    Action::Ranked => Effect::RankedRecursion,
                    Action::Store => Effect::StoreTokenInShared,
                    Action::Foreign => Effect::PassTokenToForeign,
                    Action::Block => Effect::ExternalBlock,
                    Action::InternalWaitWake => Effect::InternalWaitWake,
                    Action::Suspend => Effect::ExternalSuspend,
                    Action::InternalPark => Effect::InternalSuspend,
                    Action::Callback(_) => Effect::Callback(callback.as_slice()),
                    Action::Wait(wait) => Effect::Wait(Wait {
                        role: wait.role,
                        target: &wait.target,
                        smaller_slots: &[],
                        paired_slots: &wait.paired,
                    }),
                    Action::Unknown | Action::MissingImport => Effect::UnknownCallback,
                },
            })
            .collect();
        let (index, failure) = dag::verify(&fields, &sites).err()?;
        let site = &self.sites[index];
        Some(site.failure(match failure {
            Failure::Crash => ProgressFailure::TokenCrash,
            Failure::BackEdge => ProgressFailure::TokenBackEdge,
            Failure::Escape => ProgressFailure::TokenEscape,
            Failure::TokenSuspend => ProgressFailure::TokenSuspend,
            Failure::UncheckedWaitWake => ProgressFailure::UnprovedExternal,
            Failure::MaskedWait => ProgressFailure::MaskedWait,
            Failure::UnknownCallback if site.action == Action::MissingImport => {
                ProgressFailure::UnprovedImport
            }
            Failure::UnknownCallback => ProgressFailure::UnknownCallback,
            Failure::Cycle => ProgressFailure::LockOrderCycle,
            Failure::CircularCompletion => ProgressFailure::CircularCompletion,
            Failure::CapacityExhausted => ProgressFailure::CapacityExhausted,
            Failure::UnprovedAlias => ProgressFailure::TokenAlias,
        }))
    }
}

impl Snapshot {
    fn failure(&self, cause: ProgressFailure) -> PrivateWaitFailure {
        PrivateWaitFailure {
            machine: self.machine,
            operation: self.operation,
            cause,
        }
    }

    fn record_paired_channel_slots(&mut self) {
        let (Action::Wait(wait) | Action::Callback(wait)) = &mut self.action else {
            return;
        };
        for (slot, held) in self.live.iter().enumerate() {
            let opposite = matches!(
                (held.kind, wait.role),
                (Kind::ChannelSender, ResourceRole::ChannelReceiver)
                    | (Kind::ChannelReceiver, ResourceRole::ChannelSender)
            );
            if opposite
                && dag::must_equal(&held.resource, &wait.target)
                && !wait.paired.contains(&slot)
            {
                wait.paired.push(slot);
            }
        }
    }
}

pub fn component_tokens(module: &TerminalModule, entry: MachineId) -> TokenSummary {
    flow::collect(module, Some(entry), |_| None, true)
}

pub fn token_wait_failure(
    module: &TerminalModule,
    start: Option<ProgressStart<'_>>,
    scope: ProgressScope,
    resolve: impl Fn(BoundaryMachineId) -> Option<TokenCall>,
) -> Option<PrivateWaitFailure> {
    let entry = match start {
        Some(ProgressStart::Entry(entry)) => Some(entry),
        Some(ProgressStart::Readiness {
            entry,
            callers,
            parked,
            boundary,
        }) => {
            // The graph is a static property of the whole activation. Validate
            // the continuation before reusing the entry's token lifetimes.
            let mut expected = entry;
            for (index, call) in callers.iter().chain(std::iter::once(&parked)).enumerate() {
                let invocation = (expected == call.machine)
                    .then(|| module.machine_position(expected))
                    .flatten()
                    .and_then(|slot| {
                        let body = crate::module_analyses::body_cursor::MachineBodyRef::from_module(
                            module, slot,
                        );
                        let block_slot = body.block_slot(call.block)?;
                        (0..body.block_op_count(block_slot))
                            .find(|&op_index| body.op_id_at(block_slot, op_index) == call.operation)
                            .and_then(|op_index| {
                                body.op_at(block_slot, op_index)
                                    .declared_invocation()
                                    .map(|inv| inv.callee)
                            })
                    });
                match invocation {
                    Some(terminal_psi::TargetMachineCallable::Machine(next))
                        if index < callers.len() =>
                    {
                        expected = next
                    }
                    Some(terminal_psi::TargetMachineCallable::Boundary(slot))
                        if index == callers.len() && slot == boundary =>
                    {
                        break;
                    }
                    None
                    | Some(
                        terminal_psi::TargetMachineCallable::Machine(_)
                        | terminal_psi::TargetMachineCallable::Boundary(_),
                    ) => {
                        return Some(PrivateWaitFailure {
                            machine: call.machine,
                            operation: call.operation,
                            cause: ProgressFailure::UnprovedContinuation,
                        });
                    }
                }
            }
            Some(entry)
        }
        None => None,
    };
    let mut summary = flow::collect(module, entry, &resolve, false);
    if scope == ProgressScope::Executable {
        // Entry references have no proved distinctness. Record paired same-slot
        // channel endpoints before widening entry inputs to unknown so a single
        // endpoint parameter does not alias itself with its own opposite side.
        for site in &mut summary.sites {
            site.record_paired_channel_slots();
            site.map_paths(|path| {
                if path.root.is_some_and(|root| root < summary.inputs) {
                    unknown()
                } else {
                    path.clone()
                }
            });
        }
    }
    summary.verify(module)
}

impl Snapshot {
    fn map_paths(&mut self, mut map: impl FnMut(&PlacePath) -> PlacePath) {
        for held in &mut self.live {
            held.resource = map(&held.resource);
        }
        if let Action::Wait(wait) | Action::Callback(wait) = &mut self.action {
            wait.target = map(&wait.target);
        }
    }
}

pub(crate) fn purge_thread_local_scratch() {
    flow::purge_thread_local_scratch();
}

#[cfg(test)]
mod tests;
