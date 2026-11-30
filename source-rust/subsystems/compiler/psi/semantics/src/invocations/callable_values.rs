//! Follow the code value that was evaluated, keeping its original storage cut.
//!
//! Construction retains code. Only invocation creates a call edge. This query
//! describes possible constructed values and formal inputs; it never searches
//! for functions with an eligible signature or calling plan.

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
mod terminal;
pub use reachable::{
    CallableInvocationRoot, CallableInvocationRoots, reachable_callable_invocations,
    reachable_callable_invocations_with_roots,
};
pub(crate) use terminal::terminal_callable_values_with_boundary_implementations;
pub use terminal::{
    CallableValuePreparationError, ReachedBoundaryCalls, boundary_call_reach,
    boundary_call_reach_in, project_callable_invocation, project_owned_cleanup_invocation,
    reached_boundary_calls, stored_callable_definition, terminal_callable_values,
};
pub(crate) use terminal::{bind_declared_implementations, terminal_callable_values_in};
pub use terminal_psi::execution::callable_reach::{
    CallableFormalInput, CallableInvocation, CallableInvocationSite, CallableInvocationTarget,
    CallableParameter, CallableValuePossibilities, ReachableCallableInvocation,
    ReachableCallableInvocations, ReachedCallableTarget,
};

fn insert_ordered<T: Ord>(values: &mut Vec<T>, value: T) -> bool {
    match values.binary_search(&value) {
        Ok(_) => false,
        Err(position) => {
            values.insert(position, value);
            true
        }
    }
}

pub type CallableValueResult<T> = Result<T, &'static str>;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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
    pub values: Vec<CallableValueDefinition>,
    pub invocations: Vec<CallableInvocationRecord>,
    pub cleanup_actions: Vec<(EdgeId, Vec<terminal_psi::TerminalAffineCleanupAction>)>,
    pub structural_results: Vec<(DescriptorPosition, PlaceId)>,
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
        let Err(index) = self.invocations.binary_search_by_key(&site, |row| row.site) else {
            return Err("callable invocation has an ambiguous source occurrence identity");
        };
        if invocation
            .as_ref()
            .is_ok_and(|invocation| invocation.site != site || invocation.position != position)
        {
            return Err("callable invocation changed its source occurrence identity");
        }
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
        if let Some(reason) = self
            .invocations
            .iter()
            .filter(|row| {
                row.position == position
                    && matches!(row.site, CallableInvocationSite::Invocation(_))
            })
            .find_map(|row| row.value.as_ref().err())
        {
            return Err(*reason);
        }
        let mut rows = self.invocations.iter().filter(|row| {
            row.position == position && matches!(row.site, CallableInvocationSite::Invocation(_))
        });
        let row = rows
            .next()
            .ok_or("callable result lost its exact invocation")?;
        if rows.next().is_some() {
            return Err("callable result has ambiguous invocation occurrences");
        }
        row.value.as_ref().map_err(|reason| *reason)
    }

    /// Entry block parameters may name the same formal as the machine entry.
    pub fn insert_value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
        definition: CallableDefinition,
        entry_parameter: bool,
    ) -> CallableValueResult<()> {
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
    pub bodies: Vec<(MachineId, CallableValueBody)>,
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
    /// Pass each boundary call's arguments to its selected machine.
    pub fn with_boundary_implementations(
        mut self,
        implementations: &[CallableBoundaryImplementation],
    ) -> CallableValueResult<Self> {
        if implementations.is_empty() {
            return Ok(self);
        }
        let bindings = self.view().checked_bindings(implementations)?;
        for (_, body) in &mut self.bodies {
            for invocation in body
                .invocations
                .iter_mut()
                .filter_map(|row| row.value.as_mut().ok())
            {
                if let Some(machine) = bound_machine(&bindings, invocation)? {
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
    pub(crate) fn into_rows(self) -> CallableValueRows {
        CallableValueRows {
            graph: self.graph,
            bodies: self.bodies,
        }
    }
}

/// The rows and bodies of a program projected from a module. The catalog and
/// structural types come from that module when a view is taken.
pub(crate) struct CallableValueRows {
    graph: Vec<DescriptorMachine>,
    bodies: Vec<(MachineId, CallableValueBody)>,
}

impl CallableValueRows {
    /// Read the rows of a program projected from `module`.
    pub(crate) fn view<'p>(
        &'p self,
        module: &'p terminal_psi::TerminalModule,
    ) -> CallableValueView<'p> {
        CallableValueView {
            catalog: &module.execution.callables,
            structural_types: &module.types.structural_types,
            graph: &self.graph,
            bodies: &self.bodies,
            bindings: &[],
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
    graph: &'p [DescriptorMachine],
    bodies: &'p [(MachineId, CallableValueBody)],
    /// Sorted by boundary, one body per boundary.
    bindings: &'p [CallableBoundaryImplementation],
}

impl<'p, 'a: 'p> From<&'p CallableValueProgram<'a>> for CallableValueView<'p> {
    fn from(program: &'p CallableValueProgram<'a>) -> Self {
        Self {
            catalog: program.catalog,
            structural_types: program.structural_types,
            graph: &program.graph,
            bodies: &program.bodies,
            bindings: &[],
        }
    }
}

impl<'p, 'q: 'p> From<&'p BoundCallableValues<'q>> for CallableValueView<'p> {
    fn from(values: &'p BoundCallableValues<'q>) -> Self {
        values.values.with_bindings(&values.bindings)
    }
}

impl<'p> CallableValueView<'p> {
    /// Read the same program through bindings that `checked_overlay` already
    /// accepted.
    pub(crate) fn with_bindings(self, bindings: &'p [CallableBoundaryImplementation]) -> Self {
        Self { bindings, ..self }
    }

    pub fn body(&self, machine: MachineId) -> CallableValueResult<&'p CallableValueBody> {
        self.bodies
            .binary_search_by_key(&machine, |(id, _)| *id)
            .ok()
            .map(|position| &self.bodies[position].1)
            .ok_or("callable provenance has no exact machine body")
    }

    /// Sort the bindings and refuse a boundary bound twice or a body the
    /// program does not have.
    fn checked_bindings(
        &self,
        implementations: &[CallableBoundaryImplementation],
    ) -> CallableValueResult<Vec<CallableBoundaryImplementation>> {
        let mut bindings = implementations.to_vec();
        bindings.sort_unstable_by_key(|binding| binding.boundary);
        if bindings
            .windows(2)
            .any(|pair| pair[0].boundary == pair[1].boundary)
        {
            return Err("callable boundary application has competing selected bodies");
        }
        for binding in &bindings {
            self.body(binding.machine)?;
        }
        Ok(bindings)
    }

    /// The bindings `with_boundary_implementations` would apply, checked the
    /// same way but without rewriting any body.
    fn checked_overlay(
        &self,
        implementations: &[CallableBoundaryImplementation],
    ) -> CallableValueResult<Vec<CallableBoundaryImplementation>> {
        if implementations.is_empty() {
            return Ok(Vec::new());
        }
        let bindings = self.checked_bindings(implementations)?;
        for (_, body) in self.bodies {
            for invocation in body
                .invocations
                .iter()
                .filter_map(|row| row.value.as_ref().ok())
            {
                bound_machine(&bindings, invocation)?;
            }
        }
        Ok(bindings)
    }

    /// The invocation as this view reads it: a bound boundary call targets its
    /// selected machine.
    pub fn bound<'i>(
        &self,
        invocation: &'i CallableInvocation,
    ) -> CallableValueResult<std::borrow::Cow<'i, CallableInvocation>> {
        Ok(match bound_machine(self.bindings, invocation)? {
            Some(machine) => {
                let mut bound = invocation.clone();
                bound.target = CallableInvocationTarget::Machine(machine);
                std::borrow::Cow::Owned(bound)
            }
            None => std::borrow::Cow::Borrowed(invocation),
        })
    }

    pub(crate) fn structural_actual_matches(
        &self,
        actual: (StructuralTypeId, StructuralAccess),
        formal: (StructuralTypeId, StructuralAccess),
    ) -> bool {
        crate::references::reference_views::structural_actual_matches(
            self.structural_types,
            actual,
            formal,
        )
    }

    pub(crate) fn validate_occurrence(
        &self,
        caller: MachineId,
        invocation: &CallableInvocation,
    ) -> CallableValueResult<()> {
        let body = self.body(caller)?;
        if *self.bound(body.invocation(invocation.site)?)? != *invocation
            || invocation.operation != invocation.site.operation()
            || invocation.structural_actual_types.len() != invocation.structural_arguments.len()
            || invocation
                .scalar_arguments
                .iter()
                .any(|actual| body.scalar_type(*actual).is_none())
        {
            return Err("callable invocation no longer matches its exact source occurrence");
        }
        if let CallableInvocationTarget::Value(value, contract) = invocation.target {
            self.scalar_query(caller, value, contract)?;
            let signature = self
                .catalog
                .contract(contract)
                .ok_or("callable invocation has no exact authored contract")?;
            if signature.scalar_parameters.len() != invocation.scalar_arguments.len()
                || signature.structural_parameters.len() != invocation.structural_arguments.len()
                || !signature
                    .scalar_parameters
                    .iter()
                    .zip(&invocation.scalar_arguments)
                    .all(|(formal, actual)| body.scalar_type(*actual) == Some(formal.scalar_type))
                || !signature
                    .structural_parameters
                    .iter()
                    .zip(&invocation.structural_actual_types)
                    .enumerate()
                    .all(|(index, (formal, actual))| {
                        (body.package_sites.stored_argument(invocation, index) == Some(actual.0)
                            && actual.1 == formal.access)
                            || self.structural_actual_matches(
                                *actual,
                                (formal.structural_type, formal.access),
                            )
                    })
            {
                return Err("callable invocation actuals disagree with its authored contract");
            }
        }
        Ok(())
    }

    fn input_actual(
        &self,
        input: &CallableFormalInput,
        caller: MachineId,
        invocation: &CallableInvocation,
    ) -> CallableValueResult<CallableActualValue> {
        let query = match &input.parameter {
            CallableParameter::Scalar(position) => self.scalar_query(
                caller,
                *invocation
                    .scalar_arguments
                    .get(*position)
                    .ok_or("callable substitution lost its scalar actual")?,
                input.contract,
            )?,
            CallableParameter::Structural { position, path } => {
                let mut location = invocation
                    .structural_arguments
                    .get(*position)
                    .ok_or("callable substitution lost its structural actual")?
                    .clone();
                location.path.extend_from_slice(path);
                CallableValueQuery::Storage {
                    machine: caller,
                    position: invocation.position,
                    location,
                    contract: input.contract,
                }
            }
        };
        self.validate_query(&query)?;
        if let (
            CallableInvocationSite::CleanupAction {
                edge,
                action_ordinal,
            },
            CallableValueQuery::Storage { location, .. },
        ) = (invocation.site, &query)
        {
            let caller_body = self.body(caller)?;
            let actions = caller_body
                .cleanup_actions
                .binary_search_by_key(&edge, |(edge, _)| *edge)
                .ok()
                .map(|position| &caller_body.cleanup_actions[position].1)
                .ok_or("callable cleanup input lost its exact action roster")?;
            let ordinal = usize::try_from(action_ordinal)
                .map_err(|_| "callable cleanup action ordinal cannot be indexed")?;
            if ordinal >= actions.len() {
                return Err("callable cleanup action ordinal is stale");
            }
            let flow = self.flow(caller)?;
            for action in &actions[..ordinal] {
                let prior = crate::descriptor_lifetimes::descriptor_location(
                    self.structural_types,
                    action.place(),
                    *flow
                        .place_types
                        .get(&action.place())
                        .ok_or("earlier cleanup has no exact storage declaration")?,
                    action.path(),
                    None,
                )
                .ok_or("earlier cleanup has no exact storage projection")?;
                let direct = |location: &DescriptorLocation| {
                    !location.path.contains(&DescriptorPathSegment::Referent)
                        && flow.places.iter().any(|place| {
                            place.place == location.root
                                && matches!(
                                    place.definition,
                                    DescriptorDefinition::Local
                                        | DescriptorDefinition::Literal
                                        | DescriptorDefinition::Parameter {
                                            access: terminal_psi::StructuralAccess::Owned,
                                            ..
                                        }
                                )
                        })
                };
                let mut analysis =
                    DescriptorAnalysis::with_reference_slots(self.structural_types, self.graph);
                let left = analysis
                    .location(caller, invocation.position, location)
                    .or_else(|| direct(location).then(|| location.clone()));
                let right = analysis
                    .location(caller, invocation.position, &prior)
                    .or_else(|| direct(&prior).then(|| prior.clone()));
                if match (left, right) {
                    (Some(left), Some(right)) => left.overlaps(&right),
                    _ => true,
                } {
                    if matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    ) {
                        return Ok(CallableActualValue::Ceiling(input.contract));
                    }
                    return Err("callable cleanup input was retired by an earlier action");
                }
            }
        }
        Ok(CallableActualValue::Value(query))
    }

    pub(crate) fn validate_actuals(
        &self,
        caller: MachineId,
        callee: MachineId,
        invocation: &CallableInvocation,
    ) -> CallableValueResult<()> {
        let body = self.body(callee)?;
        let package = &self.body(caller)?.package_sites;
        if invocation.scalar_arguments.len() != body.scalar_parameters.len()
            || invocation.structural_arguments.len() != body.structural_parameters.len()
            || invocation.structural_actual_types.len() != body.structural_parameters.len()
            || !invocation
                .structural_actual_types
                .iter()
                .zip(&body.structural_parameters)
                .enumerate()
                .all(|(index, (actual, formal))| {
                    self.structural_actual_matches(*actual, *formal)
                        || (package.stored_argument(invocation, index) == Some(actual.0)
                            && actual.1 == formal.1)
                })
        {
            return Err("callable invocation actuals do not match the selected formal telescope");
        }
        for ((_, expected), actual) in body
            .scalar_parameters
            .iter()
            .zip(&invocation.scalar_arguments)
        {
            if self.body(caller)?.scalar_type(*actual) != Some(*expected) {
                return Err("callable invocation scalar actual has the wrong selected formal type");
            }
        }
        Ok(())
    }

    fn callable_storage_contract(
        types: &[StructuralTypeDeclaration],
        root: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<CallableContractId> {
        let mut current = Some(root);
        let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
        let mut leaf_scalar: Option<ScalarType> = None;
        for segment in path {
            if leaf_scalar.is_some() {
                return None;
            }
            if let DescriptorPathSegment::RepresentationView {
                structural_type,
                stored_scalar,
            } = segment
            {
                if case_fields.is_some() {
                    return None;
                }
                let view = terminal_psi::types::representation_views::declaration(
                    types.iter(),
                    *structural_type,
                    *stored_scalar,
                )?;
                current = Some(view.id);
                continue;
            }
            let owner =
                crate::exactly_one::exactly_one(types.iter(), |decl| Some(decl.id) == current)?;
            match segment {
                DescriptorPathSegment::Field(id) => {
                    let fields = match case_fields.take() {
                        Some(fields) => fields,
                        None => owner.shape.direct_fields()?,
                    };
                    let field = crate::exactly_one::exactly_one(fields.iter(), |field| {
                        field.id == *id && !field.relevance.is_erased()
                    })?;
                    match field.field_type {
                        terminal_psi::StructuralFieldType::Structural(id) => current = Some(id),
                        terminal_psi::StructuralFieldType::Scalar(scalar) => {
                            current = None;
                            leaf_scalar = Some(scalar);
                        }
                        _ => return None,
                    }
                }
                DescriptorPathSegment::Case(id) if case_fields.is_none() => {
                    let case =
                        crate::exactly_one::exactly_one(owner.shape.sum_cases()?.iter(), |case| {
                            case.id == *id
                        })?;
                    case_fields = Some(case.fields.as_slice());
                }
                DescriptorPathSegment::FixedIndex(index) if case_fields.is_none() => {
                    let terminal_psi::StructuralTypeShape::FixedArray { element, length } =
                        owner.shape
                    else {
                        return None;
                    };
                    if *index >= length.literal()? {
                        return None;
                    }
                    current = Some(element);
                }
                DescriptorPathSegment::RuntimeIndex { .. } | DescriptorPathSegment::AnyElement
                    if case_fields.is_none() =>
                {
                    let element = match owner.shape {
                        terminal_psi::StructuralTypeShape::FixedArray { element, .. }
                        | terminal_psi::StructuralTypeShape::ElementView { element, .. } => element,
                        _ => return None,
                    };
                    current = Some(element);
                }
                DescriptorPathSegment::Referent if case_fields.is_none() => {
                    let terminal_psi::StructuralTypeShape::Reference { referent, .. } = owner.shape
                    else {
                        return None;
                    };
                    current = Some(referent);
                }
                _ => return None,
            }
        }
        if case_fields.is_some() {
            return None;
        }
        let scalar = leaf_scalar.or_else(|| {
            let owner =
                crate::exactly_one::exactly_one(types.iter(), |decl| Some(decl.id) == current)?;
            match owner.shape {
                terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
                _ => None,
            }
        })?;
        match scalar {
            ScalarType::Callable(contract) => Some(contract),
            _ => None,
        }
    }

    fn validate_query(&self, query: &CallableValueQuery) -> CallableValueResult<()> {
        self.catalog
            .contract(query.contract())
            .ok_or("callable provenance contract is absent or stale")?;
        match query {
            CallableValueQuery::Scalar {
                machine,
                value,
                contract,
            } => {
                self.scalar_query(*machine, *value, *contract)?;
            }
            CallableValueQuery::Storage {
                machine,
                position,
                location,
                contract,
            } => {
                let flow = self.flow(*machine)?;
                if !flow.flow.contains_key(position) {
                    return Err("callable storage query has a stale observation cut");
                }
                let root = *flow
                    .place_types
                    .get(&location.root)
                    .ok_or("callable storage query has no exact declared root type")?;
                let has_element_wildcard = location.path.iter().any(|segment| {
                    matches!(
                        segment,
                        DescriptorPathSegment::AnyElement
                            | DescriptorPathSegment::RuntimeIndex { .. }
                    )
                });
                let scalar = if has_element_wildcard {
                    Self::callable_storage_contract(self.structural_types, root, &location.path)
                        .map(ScalarType::Callable)
                } else {
                    let path = crate::descriptor_lifetimes::descriptor_path(
                        self.structural_types,
                        root,
                        &location.path,
                    )
                    .ok_or("callable storage query has an invalid projection")?;
                    crate::runtime_structural_field(self.structural_types.iter(), root, &path)
                        .and_then(|field| match field.field_type {
                            terminal_psi::StructuralFieldType::Scalar(scalar) => Some(scalar),
                            _ => None,
                        })
                        .or_else(|| {
                            let declaration = crate::runtime_structural_path_tip(
                                self.structural_types.iter(),
                                root,
                                &path,
                            )?;
                            match declaration.shape {
                                terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar) => {
                                    Some(scalar)
                                }
                                _ => None,
                            }
                        })
                };
                if scalar != Some(ScalarType::Callable(*contract)) {
                    return Err("callable storage projection disagrees with its exact contract");
                }
            }
        }
        Ok(())
    }

    fn flow(&self, machine: MachineId) -> CallableValueResult<&'p DescriptorMachine> {
        let mut rows = self.graph.iter().filter(|row| row.id == machine);
        let row = rows.next().ok_or("callable provenance flow is absent")?;
        if rows.next().is_some() {
            return Err("callable provenance flow is ambiguous");
        }
        Ok(row)
    }

    fn scalar_query(
        &self,
        machine: MachineId,
        value: ValueId,
        contract: CallableContractId,
    ) -> CallableValueResult<CallableValueQuery> {
        if self.body(machine)?.scalar_type(value) != Some(ScalarType::Callable(contract)) {
            return Err("callable provenance SSA type disagrees with its exact contract");
        }
        Ok(CallableValueQuery::Scalar {
            machine,
            value,
            contract,
        })
    }

    fn sources(&self, query: &CallableValueQuery) -> CallableValueResult<Vec<Source>> {
        self.catalog
            .contract(query.contract())
            .ok_or("callable provenance contract is absent or stale")?;
        match query {
            CallableValueQuery::Scalar {
                machine,
                value,
                contract,
            } => {
                self.scalar_query(*machine, *value, *contract)?;
                let body = self.body(*machine)?;
                let source = match body
                    .definition(*value)
                    .ok_or("callable provenance SSA definition is absent")?
                {
                    CallableDefinition::Constructed(descriptor) => Source::Constructed(*descriptor),
                    CallableDefinition::Formal(position) => Source::Input(CallableFormalInput {
                        machine: *machine,
                        parameter: CallableParameter::Scalar(*position),
                        contract: *contract,
                    }),
                    CallableDefinition::Incoming(block) => {
                        return self.incoming(*machine, *block, *value, *contract);
                    }
                    CallableDefinition::Stored {
                        position,
                        location,
                        storage_contract,
                    } => Source::Value(CallableValueQuery::Storage {
                        machine: *machine,
                        position: *position,
                        location: location.clone(),
                        contract: storage_contract.unwrap_or(*contract),
                    }),
                    CallableDefinition::Invocation(position) => Source::Invocation(
                        self.bound(body.primary_invocation(*position)?)?
                            .into_owned(),
                        CallOutput::Result(None),
                    ),
                    CallableDefinition::Opaque => Source::Ceiling,
                    CallableDefinition::Unsupported => {
                        return Err("callable provenance uses an unsupported scalar definition");
                    }
                };
                Ok(vec![source])
            }
            CallableValueQuery::Storage {
                machine,
                position,
                location,
                contract,
            } => self.stored_sources(*machine, *position, location, *contract),
        }
    }

    fn incoming(
        &self,
        machine: MachineId,
        block: BlockId,
        value: ValueId,
        contract: CallableContractId,
    ) -> CallableValueResult<Vec<Source>> {
        let flow = self.flow(machine)?;
        let reach = crate::descriptors::descriptor_results::payload_reachability::predecessors(
            flow,
            (block, 0),
        )
        .ok_or("callable SSA join has unresolved incoming flow")?;
        let mut result = Vec::new();
        for (position, step) in &flow.flow {
            for (ordinal, edge) in step.successors.iter().enumerate() {
                if edge.target != (block, 0) || !reach.includes_edge(*position, ordinal) {
                    continue;
                }
                let bindings = flow
                    .payload_scalar_bindings
                    .get(position)
                    .and_then(|rows| rows.get(ordinal))
                    .ok_or("callable SSA join lost an incoming actual binding")?;
                let mut bindings = bindings.iter().filter(|(formal, _)| *formal == value);
                let (_, actual) = bindings
                    .next()
                    .ok_or("callable SSA join has no actual for its formal")?;
                if bindings.next().is_some() {
                    return Err("callable SSA join has ambiguous actual bindings");
                }
                let ScalarTerm::Value { id, scalar_type } = actual else {
                    return Err("callable SSA join has a non-value actual");
                };
                if *scalar_type != ScalarType::Callable(contract) {
                    return Err("callable SSA join changes its contract");
                }
                result.push(Source::Value(self.scalar_query(machine, *id, contract)?));
            }
        }
        if result.is_empty() {
            return Err("callable SSA join has no feasible incoming value");
        }
        Ok(result)
    }

    /// When a direct callee writes a callable field in its sole mutable
    /// argument, read that record's selected field at each normal exit.
    /// Formal inputs that reach those exits are read at the call's entry.
    fn written_argument(
        &self,
        analysis: &mut DescriptorAnalysis<'_>,
        caller: MachineId,
        at: DescriptorPosition,
        stored: &DescriptorLocation,
    ) -> Option<Source> {
        let invocation = self.body(caller).ok()?.primary_invocation(at).ok()?;
        let CallableInvocationTarget::Machine(callee) = invocation.target else {
            return None;
        };
        let [actual] = invocation.structural_arguments.as_slice() else {
            return None;
        };
        let [(_, StructuralAccess::MutableBorrow)] = invocation.structural_actual_types.as_slice()
        else {
            return None;
        };
        let base = analysis.location(caller, at, actual)?;
        DescriptorLocation::captured(base.root, &base.path)?;
        let flow = self.flow(callee).ok()?;
        let formal = flow.places.iter().find(|p| {
            matches!(
                p.definition,
                DescriptorDefinition::Parameter {
                    position: 0,
                    access: StructuralAccess::MutableBorrow,
                    ..
                }
            )
        })?;
        let output = stored.transported(&base, &DescriptorLocation::whole(formal.place))?;
        DescriptorLocation::captured(output.root, &output.path)?;
        let (DescriptorPathSegment::Field(_), owner) = output.path.split_last()? else {
            return None;
        };
        let body = self.body(callee).ok()?;
        let writes_callable = flow.flow.values().any(|step| {
            step.scalar_value_stores.iter().any(|(target, value)| {
                let Some((DescriptorPathSegment::Field(_), parent)) = target.path.split_last()
                else {
                    return false;
                };
                target.root == formal.place
                    && parent == owner
                    && matches!(body.scalar_type(*value), Some(ScalarType::Callable(_)))
            })
        });
        if !writes_callable || flow.normal_exits.is_empty() {
            return None;
        }
        Some(Source::Invocation(
            invocation.clone(),
            CallOutput::WrittenArgument(output),
        ))
    }

    fn stored_sources(
        &self,
        machine: MachineId,
        position: DescriptorPosition,
        observed: &DescriptorLocation,
        contract: CallableContractId,
    ) -> CallableValueResult<Vec<Source>> {
        let flow = self.flow(machine)?;
        if !flow.flow.contains_key(&position) {
            return Err("callable storage query has a stale observation cut");
        }
        let mut analysis =
            DescriptorAnalysis::with_reference_slots(self.structural_types, self.graph);
        let incoming_borrow = flow.places.iter().any(|place| {
            place.place == observed.root
                && matches!(place.definition,
                    DescriptorDefinition::Parameter { access, .. }
                        | DescriptorDefinition::Arrival { access }
                    if access != terminal_psi::StructuralAccess::Owned)
        });
        let (location, unresolved_address) = match analysis
            .location(machine, position, observed)
            .or_else(|| analysis.projected_storage_location(machine, position, observed))
        {
            Some(location) => (location, false),
            None => (
                observed.clone(),
                incoming_borrow || observed.path.contains(&DescriptorPathSegment::Referent),
            ),
        };
        let has_element_wildcard = location.path.iter().any(|segment| {
            matches!(
                segment,
                DescriptorPathSegment::AnyElement | DescriptorPathSegment::RuntimeIndex { .. }
            )
        });
        if let Some(element_index) = location.path.iter().position(|segment| {
            matches!(
                segment,
                DescriptorPathSegment::AnyElement | DescriptorPathSegment::RuntimeIndex { .. }
            )
        }) {
            let prefix = &location.path[..element_index];
            let suffix = &location.path[element_index + 1..];
            let container = DescriptorLocation {
                root: location.root,
                path: prefix.to_vec(),
            };
            if let Some(&root_type) = flow.place_types.get(&container.root)
                && let Some(container_type) = crate::descriptor_lifetimes::descriptor_location_type(
                    self.structural_types,
                    root_type,
                    &container.path,
                )
                && let Some(declaration) =
                    crate::exactly_one::exactly_one(self.structural_types.iter(), |decl| {
                        decl.id == container_type
                    })
            {
                match declaration.shape {
                    terminal_psi::StructuralTypeShape::FixedArray { length, .. } => {
                        if let Some(count) = length.literal().filter(|count| *count <= 4096) {
                            let mut expanded = Vec::with_capacity(count as usize);
                            for index in 0..count {
                                let mut path = prefix.to_vec();
                                path.push(DescriptorPathSegment::FixedIndex(index));
                                path.extend_from_slice(suffix);
                                expanded.push(Source::Value(CallableValueQuery::Storage {
                                    machine,
                                    position,
                                    location: DescriptorLocation {
                                        root: container.root,
                                        path,
                                    },
                                    contract,
                                }));
                            }
                            return Ok(expanded);
                        }
                    }
                    terminal_psi::StructuralTypeShape::ElementView { .. }
                        if position != flow.entry =>
                    {
                        if let Some(origins) =
                            analysis.symbolic_source_origins(machine, position, &container)
                            && !origins.is_empty()
                        {
                            let mut redirected = Vec::new();
                            let mut stays_on_container = false;
                            for origin in origins {
                                match origin {
                                    crate::descriptor_results::DescriptorSourceOrigin::Backing(
                                        crate::descriptor_results::DescriptorCallOrigin::Argument {
                                            source,
                                            projection,
                                        },
                                    ) => {
                                        if let Some(enclosing) = projection.enclosing_storage()
                                            && let Some(&source_type) =
                                                flow.place_types.get(&source)
                                            && let Ok(backing_path) =
                                                crate::resolved_structural_path(
                                                    self.structural_types.iter(),
                                                    source_type,
                                                    &enclosing.path,
                                                )
                                        {
                                            let backing = DescriptorLocation {
                                                root: source,
                                                path: backing_path,
                                            };
                                            if backing == container {
                                                stays_on_container = true;
                                            } else {
                                                let mut path = backing.path;
                                                path.push(DescriptorPathSegment::AnyElement);
                                                path.extend_from_slice(suffix);
                                                redirected.push(Source::Value(
                                                    CallableValueQuery::Storage {
                                                        machine,
                                                        position,
                                                        location: DescriptorLocation {
                                                            root: backing.root,
                                                            path,
                                                        },
                                                        contract,
                                                    },
                                                ));
                                            }
                                        } else {
                                            redirected.push(Source::Ceiling);
                                        }
                                    }
                                    crate::descriptor_results::DescriptorSourceOrigin::IncomingSlot(
                                        backing,
                                    ) => {
                                        if backing == container {
                                            stays_on_container = true;
                                        } else {
                                            let mut path = backing.path;
                                            path.push(DescriptorPathSegment::AnyElement);
                                            path.extend_from_slice(suffix);
                                            redirected.push(Source::Value(
                                                CallableValueQuery::Storage {
                                                    machine,
                                                    position,
                                                    location: DescriptorLocation {
                                                        root: backing.root,
                                                        path,
                                                    },
                                                    contract,
                                                },
                                            ));
                                        }
                                    }
                                    _ => {
                                        redirected.push(Source::Ceiling);
                                    }
                                }
                            }
                            if !stays_on_container && !redirected.is_empty() {
                                return Ok(redirected);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if position == flow.entry {
            let mut places = flow
                .places
                .iter()
                .filter(|place| place.place == location.root);
            let place = places.next().ok_or("callable storage root is absent")?;
            if places.next().is_some() {
                return Err("callable storage root is ambiguous");
            }
            let DescriptorDefinition::Parameter { position, .. } = place.definition else {
                return Err("callable storage has no initialized incoming value");
            };
            let path = location
                .path
                .into_iter()
                .map(|segment| match segment {
                    DescriptorPathSegment::RuntimeIndex { .. } => DescriptorPathSegment::AnyElement,
                    other => other,
                })
                .collect();
            return Ok(vec![Source::Input(CallableFormalInput {
                machine,
                parameter: CallableParameter::Structural { position, path },
                contract,
            })]);
        }
        // The existing version proof is a fast path for a single definition
        // that reaches every incoming path. Branch-dependent definitions fall
        // through to the general reaching-definition equations below.
        let package = &self.body(machine)?.package_sites;
        if !unresolved_address
            && !has_element_wildcard
            && let Some(sources) = crate::descriptor_results::unchanged_stored_projection_sources_in(
                self.structural_types,
                self.graph,
                &mut analysis,
                machine,
                position,
                &location,
                |producer| {
                    flow.scalar_payload_writes
                        .get(&producer)
                        .into_iter()
                        .flatten()
                        .filter_map(|(written, term)| match term {
                            ScalarTerm::Value {
                                id,
                                scalar_type: ScalarType::Callable(actual),
                            } if *actual == contract
                                || package.admits_write(producer, written, contract, *actual) =>
                            {
                                Some((written.clone(), (*id, *actual)))
                            }
                            _ => None,
                        })
                        .collect()
                },
            )
            && let [(value, actual)] = sources.as_slice()
        {
            return Ok(vec![Source::Value(
                self.scalar_query(machine, *value, *actual)?,
            )]);
        }
        let reach = crate::descriptors::descriptor_results::payload_reachability::predecessors(
            flow, position,
        )
        .ok_or("callable storage query has unresolved incoming flow")?;
        let mut result = Vec::new();
        for (producer, step) in &flow.flow {
            for (ordinal, edge) in step.successors.iter().enumerate() {
                if edge.target != position || !reach.includes_edge(*producer, ordinal) {
                    continue;
                }
                let mut arrival = location.clone();
                let mut replaced = false;
                for binding in &edge.bindings {
                    if binding.parameter.contains(&arrival) {
                        let Some((actual, formal)) = binding.locations() else {
                            result.push(Source::Ceiling);
                            replaced = true;
                            break;
                        };
                        arrival = arrival
                            .transported(formal, actual)
                            .ok_or("callable storage arrival lost its exact projection")?;
                        break;
                    }
                }
                if replaced {
                    continue;
                }
                if edge
                    .parameters
                    .iter()
                    .any(|formal| formal.contains(&location))
                    && arrival == location
                    && !edge
                        .bindings
                        .iter()
                        .any(|binding| binding.parameter.contains(&location))
                {
                    return Err("callable storage arrival has no exact actual binding");
                }
                let overlaps = |other: &DescriptorLocation| other.overlaps(&arrival);
                let writes = flow
                    .scalar_payload_writes
                    .get(producer)
                    .into_iter()
                    .flatten()
                    .filter(|(written, _)| overlaps(written))
                    .collect::<Vec<_>>();
                if !writes.is_empty() {
                    if writes.len() != 1 || writes[0].0 != arrival {
                        result.push(Source::Ceiling);
                        continue;
                    }
                    let ScalarTerm::Value { id, scalar_type } = &writes[0].1 else {
                        return Err("callable storage write is not a code value");
                    };
                    let ScalarType::Callable(actual) = *scalar_type else {
                        return Err("callable storage write changes its exact contract");
                    };
                    if actual != contract
                        && !package.admits_write(*producer, &arrival, contract, actual)
                    {
                        return Err("callable storage write changes its exact contract");
                    }
                    result.push(Source::Value(self.scalar_query(machine, *id, actual)?));
                    continue;
                }
                if unresolved_address
                    && flow
                        .scalar_payload_writes
                        .get(producer)
                        .is_some_and(|writes| !writes.is_empty())
                {
                    result.push(Source::Ceiling);
                    continue;
                }
                let body = self.body(machine)?;
                if body.structural_result(*producer) == Some(arrival.root)
                    && body.has_primary_invocation(*producer)
                {
                    result.push(Source::Invocation(
                        self.bound(body.primary_invocation(*producer)?)?
                            .into_owned(),
                        CallOutput::Result(Some(arrival.clone())),
                    ));
                    continue;
                }
                let copies = step
                    .derivations
                    .iter()
                    .filter_map(|(source, destination)| {
                        if !destination.contains(&arrival) {
                            return None;
                        }
                        let transported = arrival.transported(destination, source)?;
                        let root = *flow.place_types.get(&transported.root)?;
                        Self::callable_storage_contract(
                            self.structural_types,
                            root,
                            &transported.path,
                        )?;
                        Some(transported)
                    })
                    .collect::<Vec<_>>();
                if !copies.is_empty() {
                    for location in copies {
                        result.push(Source::Value(CallableValueQuery::Storage {
                            machine,
                            position: *producer,
                            location,
                            contract,
                        }));
                    }
                    continue;
                }
                let invalidated = flow.unresolved_contents_writes.contains(producer)
                    || step.definitions.iter().any(overlaps)
                    || !body.unexposed_inputs.preserves(*producer, &arrival)
                        && flow.payload_invalidations.get(producer).into_iter().flatten().any(|query| {
                        query.as_ref().and_then(|query| analysis.payload_targets(machine, *producer, query))
                            .is_none_or(|targets| targets.iter().any(|target| match target {
                                crate::descriptor_results::DescriptorPayloadTarget::Storage {
                                    location,
                                    completed: None,
                                } => overlaps(location),
                                // A completed constructor is an immutable
                                // captured value, not current writable storage.
                                // An unresolved write to it supplies no fact
                                // that the stored code survived unchanged.
                                crate::descriptor_results::DescriptorPayloadTarget::Storage {
                                    completed: Some(_), ..
                                } => true,
                                crate::descriptor_results::DescriptorPayloadTarget::Incoming(_) => true,
                            }))
                    });
                result.push(if invalidated {
                    if unresolved_address {
                        Source::Ceiling
                    } else {
                        self.written_argument(&mut analysis, machine, *producer, &arrival)
                            .unwrap_or(Source::Ceiling)
                    }
                } else {
                    Source::Value(CallableValueQuery::Storage {
                        machine,
                        position: *producer,
                        location: arrival,
                        contract,
                    })
                });
            }
        }
        if result.is_empty() {
            return Err("callable storage read has no feasible initialized source");
        }
        Ok(result)
    }

    fn result_queries(
        &self,
        machine: MachineId,
        projection: &Option<DescriptorLocation>,
        contract: CallableContractId,
    ) -> CallableValueResult<Vec<CallableValueQuery>> {
        let body = self.body(machine)?;
        match projection {
            None if body.scalar_result != Some(ScalarType::Callable(contract)) => {
                return Err("callable result query changes the selected result contract");
            }
            Some(_) if body.structural_result.is_none() => {
                return Err("callable result projection has no selected structural result");
            }
            _ => {}
        }
        let result = match projection {
            None => body
                .scalar_returns
                .iter()
                .map(|value| self.scalar_query(machine, *value, contract))
                .collect::<CallableValueResult<Vec<_>>>()?,
            Some(location) => body
                .structural_returns
                .iter()
                .map(|(position, root)| {
                    if self.flow(machine)?.place_types.get(root).copied() != body.structural_result
                    {
                        return Err("callable structural return changes its selected result type");
                    }
                    Ok(CallableValueQuery::Storage {
                        machine,
                        position: *position,
                        location: DescriptorLocation {
                            root: *root,
                            path: location.path.clone(),
                        },
                        contract,
                    })
                })
                .collect::<CallableValueResult<Vec<_>>>()?,
        };
        if result.is_empty() {
            return Err("callable result has no normal return source");
        }
        Ok(result)
    }
}

struct CallableQueryState {
    query: CallableValueQuery,
    value: CallableValuePossibilities,
    sources: Option<Vec<Source>>,
}

struct Solver<'a, 'program> {
    program: CallableValueView<'program>,
    // Discovery order is the solver's evaluation order. Only this compact
    // ordinal roster is sorted for repeated lookup of actual query rows.
    queries: Vec<CallableQueryState>,
    lookup: Vec<usize>,
    reached_inputs: Option<&'a [(CallableFormalInput, CallableValuePossibilities)]>,
    requested_inputs: Vec<CallableFormalInput>,
}

fn input_position(
    inputs: &[(CallableFormalInput, CallableValuePossibilities)],
    input: &CallableFormalInput,
) -> Result<usize, usize> {
    inputs.binary_search_by(|(candidate, _)| candidate.cmp(input))
}

impl Solver<'_, '_> {
    fn query_index(&self, query: &CallableValueQuery) -> Result<usize, usize> {
        self.lookup
            .binary_search_by(|index| self.queries[*index].query.cmp(query))
            .map(|position| self.lookup[position])
    }

    fn read(
        &mut self,
        query: CallableValueQuery,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let position = match self.query_index(&query) {
            Ok(index) => return Ok(self.queries[index].value.clone()),
            Err(position) => position,
        };
        self.program.validate_query(&query)?;
        if let CallableValueQuery::Storage {
            machine,
            position,
            location,
            contract,
        } = &query
            && self.queries.iter().any(|previous| {
                matches!(&previous.query,
                CallableValueQuery::Storage { machine: m, position: p, location: l, contract: c }
                if m == machine && p == position && c == contract && l.root == location.root
                    && l.path.len() < location.path.len() && location.path.starts_with(&l.path))
            })
        {
            return Ok(CallableValuePossibilities::ceiling(*contract));
        }
        let index = self.queries.len();
        self.queries.push(CallableQueryState {
            query,
            value: CallableValuePossibilities::default(),
            sources: None,
        });
        self.lookup.insert(position, index);
        Ok(CallableValuePossibilities::default())
    }

    fn invocation(
        &mut self,
        caller: MachineId,
        invocation: &CallableInvocation,
        output: &CallOutput,
        result_contract: CallableContractId,
    ) -> CallableValueResult<CallableValuePossibilities> {
        self.program.validate_occurrence(caller, invocation)?;
        let mut result = CallableValuePossibilities::default();
        let mut machines = Vec::new();
        match invocation.target {
            CallableInvocationTarget::Machine(machine) => {
                insert_ordered(&mut machines, machine);
            }
            CallableInvocationTarget::Value(value, contract) => {
                let query = self.program.scalar_query(caller, value, contract)?;
                let selected = self.read(query)?;
                if !selected.inputs.is_empty() || !selected.unresolved_ceilings.is_empty() {
                    result.join(CallableValuePossibilities::ceiling(result_contract));
                }
                for descriptor in selected.descriptors {
                    let descriptor = self
                        .program
                        .catalog
                        .descriptor(descriptor)
                        .ok_or("callable selection descriptor is absent or stale")?;
                    if descriptor.contract != contract
                        && !self
                            .program
                            .body(caller)?
                            .package_sites
                            .admits_descriptor(invocation, descriptor.contract)
                    {
                        return Err("callable selection descriptor changes its contract");
                    }
                    insert_ordered(&mut machines, descriptor.machine);
                }
            }
            CallableInvocationTarget::Opaque => {
                return Ok(CallableValuePossibilities::ceiling(result_contract));
            }
        }
        for machine in machines {
            self.program.validate_actuals(caller, machine, invocation)?;
            let outputs = match output {
                CallOutput::Result(projection) => {
                    self.program
                        .result_queries(machine, projection, result_contract)?
                }
                CallOutput::WrittenArgument(location) => self
                    .program
                    .flow(machine)?
                    .normal_exits
                    .iter()
                    .map(|position| CallableValueQuery::Storage {
                        machine,
                        position: *position,
                        location: location.clone(),
                        contract: result_contract,
                    })
                    .collect(),
            };
            for returned in outputs {
                let values = self.read(returned)?;
                if self.reached_inputs.is_some() {
                    result.join(values);
                    continue;
                }
                result.join(CallableValuePossibilities {
                    descriptors: values.descriptors,
                    unresolved_ceilings: values.unresolved_ceilings,
                    inputs: Vec::new(),
                });
                for input in values.inputs {
                    if input.machine != machine {
                        return Err("callable result summary retained another machine's formal");
                    }
                    let actual = self.program.input_actual(&input, caller, invocation)?;
                    result.join(match actual {
                        CallableActualValue::Value(query) => self.read(query)?,
                        CallableActualValue::Ceiling(contract) => {
                            CallableValuePossibilities::ceiling(contract)
                        }
                    });
                }
            }
        }
        Ok(result)
    }

    fn evaluate(
        &mut self,
        query: &CallableValueQuery,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let mut result = CallableValuePossibilities::default();
        let index = self
            .query_index(query)
            .map_err(|_| "callable query lost its source row")?;
        let sources = match &self.queries[index].sources {
            Some(sources) => sources.clone(),
            None => {
                let sources = self.program.sources(query)?;
                self.queries[index].sources = Some(sources.clone());
                sources
            }
        };
        for source in sources {
            match source {
                Source::Value(query) => {
                    result.join(self.read(query)?);
                }
                Source::Constructed(id) => {
                    let descriptor = self
                        .program
                        .catalog
                        .descriptor(id)
                        .ok_or("constructed callable descriptor is absent or stale")?;
                    if descriptor.contract != query.contract() {
                        return Err("constructed callable descriptor has the wrong exact contract");
                    }
                    self.program.body(descriptor.machine)?;
                    insert_ordered(&mut result.descriptors, id);
                }
                Source::Input(input) => match self.reached_inputs {
                    Some(inputs) => {
                        insert_ordered(&mut self.requested_inputs, input.clone());
                        if let Ok(position) = input_position(inputs, &input) {
                            result.join(inputs[position].1.clone());
                        }
                    }
                    None => {
                        insert_ordered(&mut result.inputs, input);
                    }
                },
                Source::Invocation(invocation, projection) => {
                    result.join(self.invocation(
                        query.machine(),
                        &invocation,
                        &projection,
                        query.contract(),
                    )?);
                }
                Source::Ceiling => {
                    result.join(CallableValuePossibilities::ceiling(query.contract()));
                }
            }
        }
        Ok(result)
    }
}

pub fn resolve_callable_value<'p>(
    program: impl Into<CallableValueView<'p>>,
    query: CallableValueQuery,
) -> CallableValueResult<CallableValuePossibilities> {
    let mut solver = Solver {
        program: program.into(),
        queries: Vec::new(),
        lookup: Vec::new(),
        reached_inputs: None,
        requested_inputs: Vec::new(),
    };
    solver.read(query.clone())?;
    loop {
        let count = solver.queries.len();
        let mut changed = false;
        for index in 0..count {
            let key = solver.queries[index].query.clone();
            let result = solver.evaluate(&key)?;
            changed |= solver.queries[index].value.join(result);
        }
        if changed || solver.queries.len() != count {
            continue;
        }
        let mut bottoms = false;
        for row in &mut solver.queries {
            if row.value.is_bottom() {
                row.value
                    .join(CallableValuePossibilities::ceiling(row.query.contract()));
                bottoms = true;
            }
        }
        if !bottoms {
            break;
        }
    }
    let index = solver
        .query_index(&query)
        .map_err(|_| "callable query lost its result")?;
    Ok(std::mem::take(&mut solver.queries[index].value))
}

// The outer reachability fixed point supplies only actual reached inputs.
fn resolve_reached_value(
    program: CallableValueView<'_>,
    query: CallableValueQuery,
    inputs: &[(CallableFormalInput, CallableValuePossibilities)],
) -> CallableValueResult<(CallableValuePossibilities, Vec<CallableFormalInput>)> {
    let mut solver = Solver {
        program,
        queries: Vec::new(),
        lookup: Vec::new(),
        reached_inputs: Some(inputs),
        requested_inputs: Vec::new(),
    };
    solver.read(query.clone())?;
    loop {
        let count = solver.queries.len();
        let mut changed = false;
        for index in 0..count {
            let key = solver.queries[index].query.clone();
            let result = solver.evaluate(&key)?;
            changed |= solver.queries[index].value.join(result);
        }
        if !changed && count == solver.queries.len() {
            break;
        }
    }
    let index = solver
        .query_index(&query)
        .map_err(|_| "reached callable query lost its result")?;
    Ok((
        std::mem::take(&mut solver.queries[index].value),
        solver.requested_inputs,
    ))
}

#[cfg(test)]
mod tests;
