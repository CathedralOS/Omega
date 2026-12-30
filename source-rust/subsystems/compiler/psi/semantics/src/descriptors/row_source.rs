// Lazily supplies descriptor graph closures and structural-type indexes from
// either a caller-provided `ModuleAnalyses` bundle or an owned module bundle,
// plus a unified 256-machine wave cursor for borrowed-storage passes.

//! Where a semantic builder reads its descriptor rows.
//!
//! A builder that several checks of one module run used to rebuild every
//! descriptor closure it needed from the bare module, adapting each reached
//! body again. A builder given a caller's `ModuleAnalyses` now reads each
//! closure from that bundle, so it shares the rows the bundle has already
//! adapted for other checks. A builder given only the module builds one
//! bundle on its first query and shares it among its own queries.
//!
//! Either way each closure answers exactly as the free graph functions
//! answer (`terminal_graph_closure`, `terminal_graph_rows` and
//! `terminal_graph_for`): the same rows, the same failure, and the same
//! refusal of a module that declares one machine identity twice.

use std::sync::OnceLock;

use semantic_vocabulary::MachineId;
use terminal_psi::TerminalModule;

use crate::descriptors::descriptor_results::{
    DescriptorGraphError, DescriptorMachine, DescriptorSlotKind, GenericCallInputs,
    terminal_graph_for,
};
use crate::module_analyses::{DescriptorRows, ModuleAnalyses};

#[cfg(test)]
mod tests;

enum OwnedBundle<'m> {
    Ready(ModuleAnalyses<'m>),
    Malformed {
        error: DescriptorGraphError,
        types: crate::descriptor_lifetimes::StructuralTypeIndex<'m>,
    },
}

impl<'m> OwnedBundle<'m> {
    fn new(module: &'m TerminalModule) -> Self {
        match ModuleAnalyses::new(module) {
            Ok(analyses) => Self::Ready(analyses),
            Err(error) => Self::Malformed {
                error,
                types: crate::descriptor_lifetimes::StructuralTypeIndex::new(
                    &module.types.structural_types,
                ),
            },
        }
    }
}

enum RowBundle<'a, 'm> {
    Shared(&'a ModuleAnalyses<'m>),
    Owned(OnceLock<OwnedBundle<'m>>),
}

pub(crate) struct DescriptorRowSource<'a, 'm> {
    module: &'m TerminalModule,
    bundle: RowBundle<'a, 'm>,
}

impl<'a, 'm> DescriptorRowSource<'a, 'm> {
    /// Reads rows from the caller's shared bundle.
    pub(crate) fn of(analyses: &'a ModuleAnalyses<'m>) -> Self {
        Self {
            module: analyses.module(),
            bundle: RowBundle::Shared(analyses),
        }
    }

    /// Builds a bundle for this module on first query.
    pub(crate) fn new(module: &'m TerminalModule) -> Self {
        Self {
            module,
            bundle: RowBundle::Owned(OnceLock::new()),
        }
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    pub(crate) fn type_index(&self) -> &crate::descriptor_lifetimes::StructuralTypeIndex<'m> {
        match &self.bundle {
            RowBundle::Shared(analyses) => analyses.types(),
            RowBundle::Owned(built) => match built.get_or_init(|| OwnedBundle::new(self.module)) {
                OwnedBundle::Ready(analyses) => analyses.types(),
                OwnedBundle::Malformed { types, .. } => types,
            },
        }
    }

    pub(crate) fn analyses(&self) -> Result<&ModuleAnalyses<'m>, DescriptorGraphError> {
        match &self.bundle {
            RowBundle::Shared(analyses) => Ok(analyses),
            RowBundle::Owned(built) => match built.get_or_init(|| OwnedBundle::new(self.module)) {
                OwnedBundle::Ready(analyses) => Ok(analyses),
                OwnedBundle::Malformed { error, .. } => Err(*error),
            },
        }
    }

    /// The rows of every machine the roots reach, or the closure's first
    /// failure, as `terminal_graph_closure` gives them with default inputs.
    pub(crate) fn closure(
        &self,
        kind: DescriptorSlotKind,
        roots: impl IntoIterator<Item = MachineId>,
    ) -> Result<DescriptorRows<'_>, DescriptorGraphError> {
        self.analyses()?.descriptor_closure(kind, roots)
    }

    /// The successful rows of the closure of `roots`, as
    /// `terminal_graph_rows` gives them with default inputs after dropping
    /// each failed row. A consumer that tolerates an unsupported body reads
    /// only these.
    pub(crate) fn successful_rows(
        &self,
        kind: DescriptorSlotKind,
        roots: impl IntoIterator<Item = MachineId>,
    ) -> DescriptorRows<'_> {
        let Ok(analyses) = self.analyses() else {
            return DescriptorRows::Owned(Vec::new());
        };
        let roots = roots.into_iter().collect::<Vec<_>>();
        // A closure without a failure is the same list with nothing dropped.
        analyses
            .descriptor_closure(kind, roots.iter().copied())
            .unwrap_or_else(|_| {
                DescriptorRows::Owned(
                    analyses
                        .closure_rows(kind, roots, &[], GenericCallInputs::default())
                        .into_iter()
                        .filter_map(Result::ok)
                        .collect(),
                )
            })
    }

    /// Every machine's row, or `None` when any row fails, as
    /// `terminal_graph_for` gives them with default inputs.
    ///
    /// Its consumers read an owned slice and rows cannot be copied, so the
    /// rows are adapted for this list alone. A caller's bundle still lends
    /// its machine lookup and type index; without one the list is built as
    /// `terminal_graph_for` builds it.
    pub(crate) fn module_graph(&self, kind: DescriptorSlotKind) -> Option<Vec<DescriptorMachine>> {
        match &self.bundle {
            RowBundle::Shared(analyses) => analyses.module_rows(kind, &[]),
            RowBundle::Owned(_) => terminal_graph_for(self.module, kind, &[]),
        }
    }
}

/// Validated `BorrowedStorage` closure produced by [`BorrowedStorageWaveCursor`].
///
/// Static closures retain only validated member slots so each 256-machine check
/// wave materializes rows lazily and evicts them when the cursor owns exclusive
/// access to `ModuleAnalyses`. Dynamic-call closures carry adapted owned rows
/// through the exact same wave checking loop.
pub(crate) enum BorrowedStorageClosure {
    Members(Box<[usize]>),
    Owned(Box<[DescriptorMachine]>),
}

enum WaveAccess<'a, 'm> {
    Shared(&'a ModuleAnalyses<'m>),
    Evicting(&'a mut ModuleAnalyses<'m>),
    Malformed {
        error: DescriptorGraphError,
        types: crate::descriptor_lifetimes::StructuralTypeIndex<'m>,
    },
}

/// Unified wave cursor for structural-qualification and operation-permission
/// passes over `BorrowedStorage` closures.
pub(crate) struct BorrowedStorageWaveCursor<'a, 'm> {
    module: &'m TerminalModule,
    access: WaveAccess<'a, 'm>,
}

impl<'a, 'm> BorrowedStorageWaveCursor<'a, 'm> {
    pub(crate) fn shared(analyses: &'a ModuleAnalyses<'m>) -> Self {
        Self {
            module: analyses.module(),
            access: WaveAccess::Shared(analyses),
        }
    }

    pub(crate) fn evicting(analyses: &'a mut ModuleAnalyses<'m>) -> Self {
        Self {
            module: analyses.module(),
            access: WaveAccess::Evicting(analyses),
        }
    }

    pub(crate) fn malformed(module: &'m TerminalModule, error: DescriptorGraphError) -> Self {
        Self {
            module,
            access: WaveAccess::Malformed {
                error,
                types: crate::descriptor_lifetimes::StructuralTypeIndex::new(
                    &module.types.structural_types,
                ),
            },
        }
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    pub(crate) fn type_index(&self) -> &crate::descriptor_lifetimes::StructuralTypeIndex<'m> {
        match &self.access {
            WaveAccess::Shared(analyses) => analyses.types(),
            WaveAccess::Evicting(analyses) => analyses.types(),
            WaveAccess::Malformed { types, .. } => types,
        }
    }

    pub(crate) fn analyses(&self) -> Result<&ModuleAnalyses<'m>, DescriptorGraphError> {
        match &self.access {
            WaveAccess::Shared(analyses) => Ok(analyses),
            WaveAccess::Evicting(analyses) => Ok(analyses),
            WaveAccess::Malformed { error, .. } => Err(*error),
        }
    }

    pub(crate) fn as_row_source(&self) -> DescriptorRowSource<'_, 'm> {
        match &self.access {
            WaveAccess::Shared(analyses) => DescriptorRowSource::of(analyses),
            WaveAccess::Evicting(analyses) => DescriptorRowSource::of(analyses),
            WaveAccess::Malformed { .. } => DescriptorRowSource::new(self.module),
        }
    }

    pub(crate) fn evict_descriptor_rows(&mut self) {
        if let WaveAccess::Evicting(analyses) = &mut self.access {
            analyses.evict_descriptor_rows();
        }
    }

    /// Validates the `BorrowedStorage` closure of `roots` and invokes `on_row`
    /// once per reached machine. Exclusive cursors stream in `wave_size` waves
    /// and evict adapted rows between waves; dynamic-call or shared closures
    /// feed the exact same `on_row` callback in canonical `MachineId` order.
    pub(crate) fn extract_borrowed_storage_closure<S, E>(
        &mut self,
        roots: &[MachineId],
        wave_size: usize,
        state: &mut S,
        mut reset: impl FnMut(&mut S),
        mut on_row: impl FnMut(&mut S, &DescriptorMachine) -> Result<(), E>,
    ) -> Result<Result<BorrowedStorageClosure, DescriptorGraphError>, E> {
        match &mut self.access {
            WaveAccess::Evicting(analyses) => {
                match analyses.stream_borrowed_storage_closure(
                    roots.iter().copied(),
                    wave_size,
                    |caller| on_row(state, caller),
                )? {
                    Ok(Some(members)) => Ok(Ok(BorrowedStorageClosure::Members(
                        members.into_boxed_slice(),
                    ))),
                    Err(error) => Ok(Err(error)),
                    Ok(None) => {
                        // A reached machine calls dynamically and requires owned adapted rows.
                        reset(state);
                        extract_from_descriptor_closure(analyses, roots, |caller| {
                            on_row(state, caller)
                        })
                    }
                }
            }
            WaveAccess::Shared(analyses) => {
                extract_from_descriptor_closure(analyses, roots, |caller| on_row(state, caller))
            }
            WaveAccess::Malformed { error, .. } => Ok(Err(*error)),
        }
    }
}

fn extract_from_descriptor_closure<E>(
    analyses: &ModuleAnalyses<'_>,
    roots: &[MachineId],
    mut on_row: impl FnMut(&DescriptorMachine) -> Result<(), E>,
) -> Result<Result<BorrowedStorageClosure, DescriptorGraphError>, E> {
    let graph = match analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, roots.iter().copied())
    {
        Ok(graph) => graph,
        Err(error) => return Ok(Err(error)),
    };
    let mut by_id = graph.iter().collect::<Vec<_>>();
    if !by_id.is_sorted_by_key(|row| row.id) {
        by_id.sort_unstable_by_key(|row| row.id);
    }
    for caller in by_id {
        on_row(caller)?;
    }
    let closure = match graph {
        DescriptorRows::Shared { members, .. } => {
            BorrowedStorageClosure::Members(members.into_boxed_slice())
        }
        DescriptorRows::Owned(owned) => BorrowedStorageClosure::Owned(owned.into_boxed_slice()),
    };
    Ok(Ok(closure))
}
