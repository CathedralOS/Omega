// Whole-program callable value provenance and reachable-invocation analysis.
//
// We follow each evaluated callable value back to the constructed
// `MachineDescriptorId`s, formal inputs, or unresolved contract ceilings that
// can reach it, preserving the exact storage cut where it was read.
// Construction (`SelectMachine`) retains code without creating a call edge;
// only an invocation (`CallMachine`, direct call, cleanup, or bound boundary
// call) creates a call edge.
//
// `terminal/terminal.rs` projects a `TerminalModule` into a `CallableValueProgram`
// (or reusable `CallableValueRows`). Callers that query the same module under
// multiple boundary-provider bindings wrap a `CallableValueView` in
// `BoundCallableValues` so the underlying program stays shared while bound
// opaque boundary calls redirect on read. `sources.rs` extracts one-step
// scalar/storage origins, `solver.rs` runs the demand-driven fixed point for a
// single query, and `reachable.rs` closes call reachability and formal-input
// bindings from authoritative entry roots. Package-opened callable sites,
// local borrowed-call write frames, and unexposed exclusive inputs live in
// `packages.rs`, `borrowed_call_frame.rs`, and `private_inputs.rs`.

// This module never guesses targets by signature compatibility or calling
// convention: if a value's provenance cannot be closed from constructed
// descriptors and reached call sites, we report an explicit formal input or
// unresolved contract ceiling instead.

// End-to-end projection, boundary-binding, and package-site tests live in
// `callable_values/tests.rs` and `callable_values/tests/package_sites.rs`.

use semantic_vocabulary::{
    BlockId, BoundaryMachineId, CallableContractId, EdgeId, InvocationSite, MachineDescriptorId,
    MachineId, OperationId, PlaceId, ScalarTerm, ScalarType, StructuralTypeId, ValueId,
};
use terminal_psi::{StructuralAccess, StructuralTypeDeclaration, TerminalCallableCatalog};

use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPathSegment, DescriptorPosition};
use crate::descriptor_results::{DescriptorAnalysis, DescriptorDefinition, DescriptorMachine};

mod borrowed_call_frame;
pub use borrowed_call_frame::PackageReferenceInitializer;
mod private_inputs;
pub use private_inputs::UnexposedCallInputs;
mod packages;
pub use packages::{PackageCallableSites, opened_stored_callable_definition};
mod reachable;
#[path = "terminal/terminal.rs"]
mod terminal;
use reachable::FormalInputTable;
pub use reachable::{
    CallableInvocationRoot, CallableInvocationRoots, reachable_callable_invocations,
    reachable_callable_invocations_with_roots,
};
pub(crate) use terminal::terminal_callable_values_with_boundary_implementations;
pub use terminal::{
    CallableValuePreparationError, ReachedBoundaryCalls, boundary_call_reach,
    boundary_call_reach_in, boundary_call_reach_in_with_callbacks, callback_roots,
    prepare_callable_value_rows, project_callable_invocation, project_callable_invocation_indexed,
    project_owned_cleanup_invocation, project_owned_cleanup_invocation_indexed,
    reached_boundary_calls, stored_callable_definition, terminal_callable_values,
};
pub(crate) use terminal::{bind_declared_implementations, terminal_callable_values_in};
pub use terminal_psi::execution::callable_reach::{
    CallableFormalInput, CallableInvocation, CallableInvocationSite, CallableInvocationTarget,
    CallableParameter, CallableValuePossibilities, ReachableCallableInvocation,
    ReachableCallableInvocations, ReachedCallableTarget,
};

fn insert_ordered<T: Ord>(values: &mut Vec<T>, value: T) -> bool {
    if values.last().is_none_or(|last| *last < value) {
        values.push(value);
        return true;
    }
    match values.binary_search(&value) {
        Ok(_) => false,
        Err(position) => {
            values.insert(position, value);
            true
        }
    }
}

pub type CallableValueResult<T> = Result<T, &'static str>;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallableValueQuery {
    Scalar {
        machine: MachineId,
        value: ValueId,
        contract: CallableContractId,
    },
    Storage {
        machine: MachineId,
        position: DescriptorPosition,
        location: DescriptorLocation,
        contract: CallableContractId,
    },
}

impl CallableValueQuery {
    pub fn contract(&self) -> CallableContractId {
        match self {
            Self::Scalar { contract, .. } | Self::Storage { contract, .. } => *contract,
        }
    }

    pub fn machine(&self) -> MachineId {
        match self {
            Self::Scalar { machine, .. } | Self::Storage { machine, .. } => *machine,
        }
    }
}

#[derive(Clone, Debug)]
pub enum CallableDefinition {
    Constructed(MachineDescriptorId),
    Formal(usize),
    Incoming(BlockId),
    Stored {
        position: DescriptorPosition,
        location: DescriptorLocation,
        storage_contract: Option<CallableContractId>,
    },
    Invocation(DescriptorPosition),
    Opaque,
    Unsupported,
}

pub struct CallableValueDefinition {
    value: ValueId,
    scalar_type: ScalarType,
    definition: CallableDefinition,
}

pub struct CallableInvocationRecord {
    pub site: CallableInvocationSite,
    pub position: DescriptorPosition,
    pub value: CallableValueResult<CallableInvocation>,
}

#[derive(Default)]
pub struct CallableValueBody {
    pub package_sites: PackageCallableSites,
    pub unexposed_inputs: UnexposedCallInputs,
    pub scalar_parameters: Vec<(ValueId, ScalarType)>,
    pub structural_parameters: Vec<(StructuralTypeId, terminal_psi::StructuralAccess)>,
    pub scalar_result: Option<ScalarType>,
    pub structural_result: Option<StructuralTypeId>,
    pub values: Vec<CallableValueDefinition>, // Sorted strictly ascending by `value`.
    pub invocations: Vec<CallableInvocationRecord>, // Sorted strictly ascending by `site`.
    pub cleanup_actions: Vec<(EdgeId, Vec<terminal_psi::TerminalAffineCleanupAction>)>, // Sorted by `EdgeId`.
    pub structural_results: Vec<(DescriptorPosition, PlaceId)>, // Sorted by `DescriptorPosition`.
    pub scalar_returns: Vec<ValueId>,
    pub structural_returns: Vec<(DescriptorPosition, PlaceId)>,
}

impl CallableValueBody {
    pub(crate) fn scalar_type(&self, value: ValueId) -> Option<ScalarType> {
        self.values
            .binary_search_by_key(&value, |row| row.value)
            .ok()
            .map(|position| self.values[position].scalar_type)
    }

    fn definition(&self, value: ValueId) -> Option<&CallableDefinition> {
        self.values
            .binary_search_by_key(&value, |row| row.value)
            .ok()
            .map(|position| &self.values[position].definition)
    }

    pub fn retain_cleanup_actions(
        &mut self,
        edge: EdgeId,
        actions: Vec<terminal_psi::TerminalAffineCleanupAction>,
    ) -> Option<Vec<terminal_psi::TerminalAffineCleanupAction>> {
        if self
            .cleanup_actions
            .last()
            .is_none_or(|(last_edge, _)| *last_edge < edge)
        {
            self.cleanup_actions.push((edge, actions));
            return None;
        }
        match self
            .cleanup_actions
            .binary_search_by_key(&edge, |(edge, _)| *edge)
        {
            Ok(position) => Some(std::mem::replace(
                &mut self.cleanup_actions[position].1,
                actions,
            )),
            Err(position) => {
                self.cleanup_actions.insert(position, (edge, actions));
                None
            }
        }
    }

    pub fn retain_structural_result(&mut self, position: DescriptorPosition, place: PlaceId) {
        if self
            .structural_results
            .last()
            .is_none_or(|(last_position, _)| *last_position < position)
        {
            self.structural_results.push((position, place));
            return;
        }
        match self
            .structural_results
            .binary_search_by_key(&position, |(position, _)| *position)
        {
            Ok(index) => self.structural_results[index].1 = place,
            Err(index) => self.structural_results.insert(index, (position, place)),
        }
    }

    fn structural_result(&self, position: DescriptorPosition) -> Option<PlaceId> {
        self.structural_results
            .binary_search_by_key(&position, |(position, _)| *position)
            .ok()
            .map(|index| self.structural_results[index].1)
    }

    pub fn retain_invocation(
        &mut self,
        site: CallableInvocationSite,
        position: DescriptorPosition,
        invocation: CallableValueResult<CallableInvocation>,
    ) -> CallableValueResult<()> {
        if invocation
            .as_ref()
            .is_ok_and(|invocation| invocation.site != site || invocation.position != position)
        {
            return Err("callable invocation changed its source occurrence identity");
        }
        if self
            .invocations
            .last()
            .is_none_or(|last_row| last_row.site < site)
        {
            self.invocations.push(CallableInvocationRecord {
                site,
                position,
                value: invocation,
            });
            return Ok(());
        }
        let Err(index) = self.invocations.binary_search_by_key(&site, |row| row.site) else {
            return Err("callable invocation has an ambiguous source occurrence identity");
        };
        self.invocations.insert(
            index,
            CallableInvocationRecord {
                site,
                position,
                value: invocation,
            },
        );
        Ok(())
    }

    pub fn invocation(
        &self,
        site: CallableInvocationSite,
    ) -> CallableValueResult<&CallableInvocation> {
        let position = self
            .invocations
            .binary_search_by_key(&site, |row| row.site)
            .map_err(|_| "callable result lost its exact invocation")?;
        self.invocations[position]
            .value
            .as_ref()
            .map_err(|reason| *reason)
    }

    pub fn has_primary_invocation(&self, position: DescriptorPosition) -> bool {
        self.invocations.iter().any(|row| {
            row.position == position && matches!(row.site, CallableInvocationSite::Invocation(_))
        })
    }

    fn primary_invocation(
        &self,
        position: DescriptorPosition,
    ) -> CallableValueResult<&CallableInvocation> {
        let mut found: Option<&CallableInvocation> = None;
        let mut ambiguous = false;
        for row in &self.invocations {
            if row.position == position && matches!(row.site, CallableInvocationSite::Invocation(_))
            {
                match &row.value {
                    Err(reason) => return Err(*reason),
                    Ok(invocation) => {
                        if found.is_some() {
                            ambiguous = true;
                        } else {
                            found = Some(invocation);
                        }
                    }
                }
            }
        }
        if ambiguous {
            return Err("callable result has ambiguous invocation occurrences");
        }
        found.ok_or("callable result lost its exact invocation")
    }

    /// Entry block parameters may name the same formal as the machine entry.
    pub fn insert_value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
        definition: CallableDefinition,
        entry_parameter: bool,
    ) -> CallableValueResult<()> {
        if self
            .values
            .last()
            .is_none_or(|last_row| last_row.value < value)
        {
            self.values.push(CallableValueDefinition {
                value,
                scalar_type,
                definition,
            });
            return Ok(());
        }
        let position = match self.values.binary_search_by_key(&value, |row| row.value) {
            Ok(position) => {
                let previous = &self.values[position];
                if entry_parameter
                    && previous.scalar_type == scalar_type
                    && matches!(previous.definition, CallableDefinition::Formal(_))
                {
                    return Ok(());
                }
                return Err("callable provenance has a missing or ambiguous SSA definition");
            }
            Err(position) => position,
        };
        self.values.insert(
            position,
            CallableValueDefinition {
                value,
                scalar_type,
                definition,
            },
        );
        Ok(())
    }
}

/// Immutable source projections; every resolution has its own temporary solver.
pub struct CallableValueProgram<'a> {
    pub catalog: &'a TerminalCallableCatalog,
    pub structural_types: &'a [StructuralTypeDeclaration],
    pub graph: Vec<DescriptorMachine>,
    pub bodies: Vec<(MachineId, CallableValueBody)>, // Sorted strictly ascending by `MachineId`.
}

#[derive(Clone)]
enum Source {
    Value(CallableValueQuery),
    Constructed(MachineDescriptorId),
    Input(CallableFormalInput),
    Invocation(CallableInvocation, CallOutput),
    Ceiling,
}

#[derive(Clone)]
enum CallOutput {
    Result(Option<DescriptorLocation>),
    WrittenArgument(DescriptorLocation),
}

enum CallableActualValue {
    Value(CallableValueQuery),
    Ceiling(CallableContractId),
}

/// Call analysis uses the checked machine that Build selected for this boundary.
/// Provider admission owns that selection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CallableBoundaryImplementation {
    pub boundary: BoundaryMachineId,
    pub machine: MachineId,
}

impl<'a> CallableValueProgram<'a> {
    /// Return exact targets only when every origin is a constructed descriptor.
    /// A formal input or an unresolved ceiling is not a closed local call.
    pub fn closed_descriptors(
        &self,
        machine: MachineId,
        value: ValueId,
        contract: CallableContractId,
    ) -> Option<Vec<MachineDescriptorId>> {
        let selected = resolve_callable_value(
            self,
            CallableValueQuery::Scalar {
                machine,
                value,
                contract,
            },
        )
        .ok()?;
        (!selected.descriptors.is_empty()
            && selected.inputs.is_empty()
            && selected.unresolved_ceilings.is_empty())
        .then_some(selected.descriptors)
    }
    /// Pass each boundary call's arguments to its selected machine.
    pub fn with_boundary_implementations(
        mut self,
        implementations: &[CallableBoundaryImplementation],
    ) -> CallableValueResult<Self> {
        if implementations.is_empty() {
            return Ok(self);
        }
        let bindings = self.view().checked_bindings(implementations)?;
        let Some((first_binding, last_binding)) = bindings.first().zip(bindings.last()) else {
            return Ok(self);
        };
        let (min_boundary, max_boundary) = (first_binding.boundary, last_binding.boundary);
        for (_, body) in &mut self.bodies {
            for invocation in body
                .invocations
                .iter_mut()
                .filter_map(|row| row.value.as_mut().ok())
            {
                if invocation
                    .boundary
                    .is_some_and(|boundary| boundary >= min_boundary && boundary <= max_boundary)
                    && let Some(machine) = bound_machine(&bindings, invocation)?
                {
                    invocation.target = CallableInvocationTarget::Machine(machine);
                }
            }
        }
        Ok(self)
    }

    /// Read this program with no boundary implementation applied.
    pub fn view(&self) -> CallableValueView<'_> {
        self.into()
    }

    pub fn body(&self, machine: MachineId) -> CallableValueResult<&CallableValueBody> {
        self.view().body(machine)
    }

    /// Keep the projected rows and bodies without the module references, so
    /// a holder that outlives one module borrow can store them.
    pub fn into_rows(self) -> CallableValueRows {
        let graph_order = classify_graph_order(&self.graph);
        let dense_bodies = bodies_are_dense(&self.bodies);
        let reachable_sites = (0..self.bodies.len())
            .map(|_| std::sync::OnceLock::new())
            .collect();
        CallableValueRows {
            graph: self.graph,
            bodies: self.bodies,
            reachable_sites,
            graph_order,
            dense_bodies,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum GraphOrder {
    #[default]
    Unchecked,
    Dense,
    Sorted,
}

pub(crate) fn classify_graph_order(graph: &[DescriptorMachine]) -> GraphOrder {
    let mut dense = true;
    let mut previous_id: Option<MachineId> = None;
    for (index, row) in graph.iter().enumerate() {
        if row.id.get() != (index as u64) + 1 {
            dense = false;
        }
        if let Some(previous) = previous_id
            && row.id <= previous
        {
            return GraphOrder::Unchecked;
        }
        previous_id = Some(row.id);
    }
    if dense {
        GraphOrder::Dense
    } else {
        GraphOrder::Sorted
    }
}

pub(crate) fn bodies_are_dense(bodies: &[(MachineId, CallableValueBody)]) -> bool {
    bodies
        .iter()
        .enumerate()
        .all(|(index, (id, _))| id.get() == (index as u64) + 1)
}

/// The rows and bodies of a program projected from a module. The catalog and
/// structural types come from that module when a view is taken.
pub struct CallableValueRows {
    graph: Vec<DescriptorMachine>,
    bodies: Vec<(MachineId, CallableValueBody)>, // Sorted strictly ascending by `MachineId`.
    reachable_sites: Vec<std::sync::OnceLock<CallableValueResult<Vec<usize>>>>, // Parallel to `bodies`; keeps entry-reachable invocation indices per machine.
    graph_order: GraphOrder,
    dense_bodies: bool,
}

impl Drop for CallableValueRows {
    fn drop(&mut self) {
        if self.graph.len() >= 256 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            let graph = std::mem::take(&mut self.graph);
            let bodies = std::mem::take(&mut self.bodies);
            let reachable_sites = std::mem::take(&mut self.reachable_sites);
            worker_budget::join(
                || graph.into_par_iter().for_each(drop),
                || {
                    worker_budget::join(
                        || bodies.into_par_iter().for_each(drop),
                        || reachable_sites.into_par_iter().for_each(drop),
                    );
                },
            );
        }
    }
}

impl CallableValueRows {
    /// Read the rows of a program projected from `module`.
    pub fn view<'p>(
        &'p self,
        module: &'p terminal_psi::TerminalModule,
        type_index: Option<&'p crate::descriptor_lifetimes::StructuralTypeIndex<'p>>,
    ) -> CallableValueView<'p> {
        self.view_with_catalog(
            &module.execution.callables,
            &module.types.structural_types,
            type_index,
        )
    }

    /// Read the rows against an explicit callable catalog and structural type
    /// table (used by optimized-unit lowering without a `TerminalModule`).
    pub fn view_with_catalog<'p>(
        &'p self,
        catalog: &'p TerminalCallableCatalog,
        structural_types: &'p [StructuralTypeDeclaration],
        type_index: Option<&'p crate::descriptor_lifetimes::StructuralTypeIndex<'p>>,
    ) -> CallableValueView<'p> {
        CallableValueView {
            catalog,
            structural_types,
            type_index,
            graph: &self.graph,
            bodies: &self.bodies,
            bindings: &[],
            reachable_sites: Some(&self.reachable_sites),
            graph_order: self.graph_order,
            dense_bodies: self.dense_bodies,
        }
    }
}

/// The selected body of a boundary invocation, if its boundary is bound.
/// Only an opaque boundary target can take a selected body.
fn bound_machine(
    bindings: &[CallableBoundaryImplementation],
    invocation: &CallableInvocation,
) -> CallableValueResult<Option<MachineId>> {
    let Some(boundary) = invocation.boundary else {
        return Ok(None);
    };
    let Ok(index) = bindings.binary_search_by_key(&boundary, |binding| binding.boundary) else {
        return Ok(None);
    };
    if invocation.target != CallableInvocationTarget::Opaque {
        return Err("callable boundary implementation replaces a non-boundary target");
    }
    Ok(Some(bindings[index].machine))
}

/// A shared program read with selected boundary implementations.
///
/// `with_boundary_implementations` rewrites a program that the caller owns.
/// Provider closure asks about the same module under several binding sets, so
/// this overlay keeps the program shared and redirects each bound boundary
/// call when a query reads it. Reads through `view()` give the same answers as
/// the rewritten program.
pub struct BoundCallableValues<'p> {
    values: CallableValueView<'p>,
    /// Sorted by boundary, one body per boundary.
    bindings: Vec<CallableBoundaryImplementation>,
}

impl<'p> BoundCallableValues<'p> {
    /// Refuses the bindings `with_boundary_implementations` refuses, with the
    /// same reason.
    pub fn new(
        values: impl Into<CallableValueView<'p>>,
        implementations: &[CallableBoundaryImplementation],
    ) -> CallableValueResult<Self> {
        let values = values.into();
        let bindings = values.checked_overlay(implementations)?;
        Ok(Self { values, bindings })
    }

    pub fn bindings(&self) -> &[CallableBoundaryImplementation] {
        &self.bindings
    }

    pub fn view(&self) -> CallableValueView<'_> {
        self.into()
    }

    pub(crate) fn into_bindings(self) -> Vec<CallableBoundaryImplementation> {
        self.bindings
    }
}

/// How every query reads a program: its rows and bodies, with each bound
/// boundary call redirected to the selected machine. It only borrows, so copy
/// it freely.
#[derive(Clone, Copy)]
pub struct CallableValueView<'p> {
    pub catalog: &'p TerminalCallableCatalog,
    pub structural_types: &'p [StructuralTypeDeclaration],
    type_index: Option<&'p crate::descriptor_lifetimes::StructuralTypeIndex<'p>>,
    graph: &'p [DescriptorMachine],
    bodies: &'p [(MachineId, CallableValueBody)],
    /// Sorted by boundary, one body per boundary.
    bindings: &'p [CallableBoundaryImplementation],
    reachable_sites: Option<&'p [std::sync::OnceLock<CallableValueResult<Vec<usize>>>]>,
    graph_order: GraphOrder,
    dense_bodies: bool,
}

impl<'p, 'a: 'p> From<&'p CallableValueProgram<'a>> for CallableValueView<'p> {
    fn from(program: &'p CallableValueProgram<'a>) -> Self {
        Self {
            catalog: program.catalog,
            structural_types: program.structural_types,
            type_index: None,
            graph: &program.graph,
            bodies: &program.bodies,
            bindings: &[],
            reachable_sites: None,
            graph_order: GraphOrder::Unchecked,
            dense_bodies: false,
        }
    }
}

impl<'p, 'q: 'p> From<&'p BoundCallableValues<'q>> for CallableValueView<'p> {
    fn from(values: &'p BoundCallableValues<'q>) -> Self {
        values.values.with_bindings(&values.bindings)
    }
}

mod solver;
mod sources;
mod validation;

pub use solver::resolve_callable_value;
use solver::resolve_reached_value;

#[cfg(test)]
mod tests;
