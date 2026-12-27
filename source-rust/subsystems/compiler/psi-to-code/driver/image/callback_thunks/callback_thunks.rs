// Mechanism (Notes Last Updated: 2026-12-18)
//
// We close the retained target callback roster and plan private bodies in two
// phases split around the root's own physical frame planning:
//   1. `PreparedCallbackBodies::from_roster` walks every surviving installation
//      in the root and in each reachable private body, records its admitted
//      entry recipe (timer acknowledgement frame or fatal-context gate offsets)
//      in `PreparedEntryPlans`, and builds a CSR handler-dependency graph
//      (`handler_order`). It then plans every handler in `before_root` (the
//      transitive dependencies of the root's numeric stack guards) so the root
//      can read their physical stack and fault summaries before allocation.
//   2. Once the root has planned its frame, `finish_physical` plans the
//      remaining `after_root` private bodies and returns the full roster in
//      producer occurrence order.
//   3. `retained_handler_measurements` measures only placements referenced by a
//      surviving stack guard (cached once per `PlannedPrivateBody` via
//      `OnceLock`) so binding can check them across the whole program.
//
// `PreparedEntryPlans` also verifies that reentry never changes the parent
// installation, artifact, or callback association for a placement.

// Scope Boundary
//
// We own physical planning, installed-handler measurement, and entry-transport
// binding for private callbacks within one program image. Transitive discovery
// of reachable callbacks lives in `plan_callables`, and final object assembly
// lives in `object_emission`.

mod handler_order;

use super::plan_callables::{CallableTargetProduct, PrivateEntryContract};
use diagnostics::Diagnostic;
use image_emission::PrivateFunctionObject;
use provider_admission::{
    AdmittedInstalledInterruptCohort, AdmittedInstalledInterruptEntry,
    AdmittedInstalledInterruptScope, realization_error,
};
use runtime_abi::static_interrupts::{InstalledInterruptEntryPlan, InstalledInterruptFrame};
use std::sync::Arc;

pub(crate) struct PreparedCallbackBodies<'a> {
    selected: Vec<Option<PrivateEntryContract<'a>>>, // Indexed by `placement_index`.
    target_bodies: Vec<Option<CallableTargetProduct>>, // Taken once when each placement is planned.
    order: Vec<usize>, // Producer occurrence order of placement indices for final output.
    bodies: Vec<Option<PlannedPrivateBody>>, // Filled in `before_root` then `after_root` order.
    after_root: Vec<usize>, // Placements deferred until after the root's frame is planned.
    dependencies: handler_order::HandlerDependencyCsr,
    installed_plans: PreparedEntryPlans,
}

pub(crate) struct PlannedPrivateBody {
    pub identity: function_identity::MachineFunctionIdentity,
    pub callable: super::callable_objects::CallablePhysicalProduct,
    pub entry: entry_planning::PlannedPrivateEntry,
    measurement:
        std::sync::OnceLock<Result<entry_planning::MeasuredInstalledHandler, Vec<Diagnostic>>>, // Computed lazily on first guard/arrival query and reused during binding.
}

pub(super) type EncodedPrivateBody = PrivateBody<
    super::callable_objects::EncodedCallable,
    encoded_body::entries::EncodedPrivateEntry,
>;

pub(super) struct PrivateBody<Callable, Entry> {
    callable: Callable,
    entry: Entry,
}

pub(super) struct BoundPrivateBody {
    callable: super::callable_objects::BoundCallable,
    entry: bound_framed_machine::entries::BoundPrivateEntry<entry_planning::PhysicalRecipeOrigin>,
}
impl PlannedPrivateBody {
    fn measured_handler(
        &self,
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
    ) -> Result<&entry_planning::MeasuredInstalledHandler, Vec<Diagnostic>> {
        let measured = self
            .measurement
            .get_or_init(|| {
                entry_planning::plan(entry_planning::InstalledHandlerMeasurement {
                    identity: self.identity,
                    body: &self.callable.body.stage,
                    entry: &self.entry,
                })
                .map_err(|error| realization_error("installed handler stack", error))
            })
            .as_ref()
            .map_err(Clone::clone)?;
        let row = measured.requirement();
        if (row.installation_machine, row.operation) != (machine, operation) {
            return Err(realization_error(
                "installed handler stack",
                "installed stack guard has no retained physical handler",
            ));
        }
        Ok(measured)
    }

    pub(super) fn bind(
        self,
        handlers: &entry_planning::RetainedHandlerMeasurements,
    ) -> Result<BoundPrivateBody, Vec<Diagnostic>> {
        Ok(BoundPrivateBody {
            callable: self.callable.bind(handlers)?,
            entry: entry_planning::plan(entry_planning::PrivateEntryBinding(self.entry)),
        })
    }
}
impl BoundPrivateBody {
    pub(super) fn encode(self) -> Result<EncodedPrivateBody, Vec<Diagnostic>> {
        let callable = self.callable.encode()?;
        let entry = placement::encoding::encode(self.entry).map_err(|error| {
            realization_error(
                "callback entry ABI",
                format!("native entry transport: {error}"),
            )
        })?;
        Ok(PrivateBody { callable, entry })
    }
}

pub(super) struct PrivateBodyObject {
    pub object: PrivateFunctionObject,
    pub stage_originals:
        Option<std::sync::Arc<published_object_verification::RetainedPhysicalInputs>>,
}

impl EncodedPrivateBody {
    pub(super) fn publish_object(
        self,
        pcc_index: &native_pcc_verifier::PsiVerificationIndex,
    ) -> Result<PrivateBodyObject, Vec<Diagnostic>> {
        let entry = placement::publish(self.entry)
            .map_err(|error| realization_error("callback entry layout", error))?;
        let emitted = self.callable.publish_object(pcc_index)?;
        let object = image_emission::bind_private_function_entry(
            entry,
            Arc::new(emitted.projection.into_object()),
        )
        .map_err(|error| realization_error("callback entry ABI", error))?;
        Ok(PrivateBodyObject {
            object,
            stage_originals: emitted.stage_originals,
        })
    }
}

impl<'contract> PreparedCallbackBodies<'contract> {
    pub fn from_roster(
        roster: super::plan_callables::PlannedProgramBodies<'contract>,
    ) -> Result<(target_lowering::TargetLoweringOutput, Self), Vec<Diagnostic>> {
        let (root, placement_count, planned) = roster.into_parts();
        let mut selected = vec![None; placement_count];
        let mut target_bodies = (0..placement_count).map(|_| None).collect::<Vec<_>>();
        let mut order = Vec::with_capacity(planned.len());
        for (contract, body) in planned {
            let index = contract.placement_index;
            selected[index] = Some(contract);
            target_bodies[index] = Some(body);
            order.push(index);
        }
        let mut installed_plans = PreparedEntryPlans::new(placement_count);
        let mut root_handlers = Vec::new();
        installed_plans.visit_dependencies(&root.plan, &selected, |placement| {
            root_handlers.push(placement);
        })?;
        let mut raw_edges: Vec<(u32, u32)> = Vec::new();
        for &index in &order {
            let body = target_bodies[index]
                .as_ref()
                .expect("closed roster contains this target");
            let source = index as u32;
            installed_plans.visit_dependencies(&body.target.plan, &selected, |placement| {
                raw_edges.push((source, placement as u32));
            })?;
        }
        let edges =
            handler_order::HandlerDependencyCsr::from_directed_edges(placement_count, &raw_edges);
        let (before_root, after_root) =
            handler_order::handler_planning_order(&edges, &root_handlers, &order)
                .map_err(|reason| realization_error("installed handler stack", reason))?;
        let mut bodies = Self {
            selected,
            target_bodies,
            order,
            after_root,
            dependencies: edges,
            installed_plans,
            bodies: (0..placement_count).map(|_| None).collect(),
        };
        bodies.plan(&before_root)?;
        Ok((root, bodies))
    }

    /// Plan the longest ready prefix of the existing topological order.
    /// A handler's measured frame must be visible before its installer starts.
    fn plan(&mut self, mut order: &[usize]) -> Result<(), Vec<Diagnostic>> {
        use worker_budget::prelude::*;
        while !order.is_empty() {
            let ready = order
                .iter()
                .take_while(|&&index| {
                    self.dependencies
                        .dependencies(index)
                        .iter()
                        .all(|&dependency| self.bodies[dependency as usize].is_some())
                })
                .count();
            if ready == 0 {
                return Err(realization_error(
                    "installed handler stack",
                    "handler dependency was not planned before its installer",
                ));
            }
            let (batch, remaining) = order.split_at(ready);
            let jobs: Vec<_> = batch.iter().map(|&index| self.take_job(index)).collect();
            let outcomes: Vec<_> = jobs
                .into_par_iter()
                .map(|job| {
                    let (target, settlement) = job?;
                    plan_physical_callback(target, &settlement, self)
                })
                .collect();
            for (&index, outcome) in batch.iter().zip(outcomes) {
                self.bodies[index] = Some(outcome?);
            }
            order = remaining;
        }
        Ok(())
    }

    fn take_job(
        &mut self,
        index: usize,
    ) -> Result<(CallableTargetProduct, PrivateEntryContract<'contract>), Vec<Diagnostic>> {
        let settlement = self.selected[index].ok_or_else(|| {
            realization_error(
                "callback body closure",
                "closed private entry contract is missing",
            )
        })?;
        let target = self.target_bodies[index].take().ok_or_else(|| {
            realization_error(
                "callback body closure",
                "retained private target is missing",
            )
        })?;
        Ok((target, settlement))
    }
}

/// Measure only placements that a surviving guard actually references, after
/// physical planning has closed the callback roster.
pub(super) fn retained_handler_measurements(
    root: &crate::driver::register::compile_body::PreparedPhysicalBody,
    private: &[PlannedPrivateBody],
) -> Result<entry_planning::RetainedHandlerMeasurements, Vec<Diagnostic>> {
    let mut demanded: Vec<_> = std::iter::once(root)
        .chain(private.iter().map(|body| &body.callable.body))
        .flat_map(|body| body.stage.installations().installed_stack_requirements())
        .map(|row| (row.installation_machine, row.operation, row.placement_index))
        .collect();
    if demanded.is_empty() {
        return entry_planning::RetainedHandlerMeasurements::new(Vec::new())
            .map_err(|reason| realization_error("installed handler stack", reason));
    }
    if demanded.len() > 1 {
        if !demanded.is_sorted() {
            demanded.sort_unstable();
        }
        demanded.dedup();
    }
    let mut positions: Vec<_> = private
        .iter()
        .filter_map(|body| {
            body.identity
                .callback_thunk_placement_index()
                .map(|placement_index| (placement_index, body))
        })
        .collect();
    // Preserve last-entry-wins semantics if a placement index ever repeats.
    if !positions.is_sorted_by_key(|(placement, _)| *placement) {
        positions.sort_by_key(|(placement, _)| *placement);
    }
    let mut measured = Vec::with_capacity(demanded.len());
    for (machine, operation, placement) in demanded {
        let end = positions.partition_point(|(entry, _)| *entry <= placement);
        let body = end
            .checked_sub(1)
            .filter(|&position_index| positions[position_index].0 == placement)
            .map(|position_index| positions[position_index].1)
            .ok_or_else(|| {
                realization_error(
                    "installed handler stack",
                    "installed stack guard has no retained physical handler",
                )
            })?;
        measured.push(body.measured_handler(machine, operation)?.clone());
    }
    entry_planning::RetainedHandlerMeasurements::new(measured)
        .map_err(|reason| realization_error("installed handler stack", reason))
}

struct RetainedInstallation<'a> {
    scope: &'a AdmittedInstalledInterruptScope,
    entries: Vec<&'a AdmittedInstalledInterruptEntry>,
}

fn retained_installations(
    target: &native_body_plan::NativeBodyPlan,
) -> Result<Vec<RetainedInstallation<'_>>, Vec<Diagnostic>> {
    let cohort = target.semantic_facts().admission.installed_interrupts();
    // The plan lists the installations that survived lowering, sorted and unique.
    let operations = &target.execution_plan().plan().installation_operations;
    if cohort.entries().is_empty() && operations.is_empty() {
        return Ok(Vec::new());
    }
    let mut entries: Vec<_> = cohort.entries().iter().collect();
    if entries.len() > 1
        && !entries.is_sorted_by_key(|entry| {
            (
                (entry.machine, entry.operation),
                entry.placement.application_index,
            )
        })
    {
        entries.sort_unstable_by_key(|entry| {
            (
                (entry.machine, entry.operation),
                entry.placement.application_index,
            )
        });
    }
    if entries.windows(2).any(|pair| {
        (
            (pair[0].machine, pair[0].operation),
            pair[0].placement.application_index,
        ) == (
            (pair[1].machine, pair[1].operation),
            pair[1].placement.application_index,
        )
    }) {
        return Err(realization_error(
            "installed handler stack",
            "installation application is duplicated",
        ));
    }
    let mut scopes = Vec::new();
    for scope in cohort.scopes().iter().filter(|scope| {
        operations
            .binary_search(&(scope.machine(), scope.operation()))
            .is_ok()
    }) {
        let key = (scope.machine(), scope.operation());
        let first = entries.partition_point(|entry| (entry.machine, entry.operation) < key);
        let last = first
            + entries[first..].partition_point(|entry| (entry.machine, entry.operation) == key);
        scopes.push(RetainedInstallation {
            scope,
            entries: entries[first..last].to_vec(),
        });
    }
    Ok(scopes)
}

pub(crate) fn prepare_installed_callbacks(
    target: &native_body_plan::NativeBodyPlan,
    bodies: &PreparedCallbackBodies<'_>,
    physical_entry: Option<installation_conditions::InstalledPhysicalStackRoot>,
) -> Result<Vec<installation_conditions::InstalledInterruptStackRequirement>, Vec<Diagnostic>> {
    let mut requirements = Vec::new();
    for RetainedInstallation { scope, entries } in retained_installations(target)? {
        let first_requirement = requirements.len();
        for &entry in &entries {
            let body = bodies
                .bodies
                .get(entry.placement_index)
                .and_then(Option::as_ref)
                .filter(|body| {
                    body.identity == entry.callback_function
                        && body.callable.body.stage.program().frame.instructions.entry
                            == entry.entry().machine()
                })
                .ok_or_else(|| {
                    realization_error(
                        "installed handler stack",
                        "arrival has no matching retained physical handler",
                    )
                })?;
            let measured = body.measured_handler(entry.machine, entry.operation)?;
            requirements.push(measured.requirement().clone());
        }
        installation_admission::arrival::compose(
            scope,
            &entries,
            &mut requirements[first_requirement..],
            physical_entry,
        )
        .map_err(|error| realization_error("installed arrival stack", error))?;
    }
    Ok(requirements)
}

impl PreparedCallbackBodies<'_> {
    pub fn finish_physical(mut self) -> Result<Vec<PlannedPrivateBody>, Vec<Diagnostic>> {
        let after_root = std::mem::take(&mut self.after_root);
        self.plan(&after_root)?;
        self.order
            .into_iter()
            .map(|index| {
                self.bodies[index].take().ok_or_else(|| {
                    realization_error(
                        "callback body closure",
                        "reachable private body was not retained",
                    )
                })
            })
            .collect()
    }
}

fn plan_physical_callback(
    prepared: CallableTargetProduct,
    settlement: &PrivateEntryContract<'_>,
    prepared_objects: &PreparedCallbackBodies<'_>,
) -> Result<PlannedPrivateBody, Vec<Diagnostic>> {
    let installed_plan = prepared_objects.installed_plans.for_body(
        settlement,
        prepared
            .target
            .plan
            .semantic_facts()
            .admission
            .installed_interrupts(),
    )?;
    let execution = installed_plan
        .as_ref()
        .map(|(_, execution)| execution.clone());
    let requirements = prepare_installed_callbacks(&prepared.target.plan, prepared_objects, None)?;
    let callable =
        super::callable_objects::prepare_callable_physical(prepared, execution, requirements)?;
    let emitted = &callable
        .body
        .stage
        .program()
        .frame
        .instructions
        .contracts
        .function_abi(settlement.entry)
        .ok_or_else(|| realization_error("callback entry ABI", "callable body entry plan missing"))?
        .call_plan;
    let declared = &settlement.boundary_entry_plan.call;
    if emitted.parameters.len() != declared.parameters.len()
        || emitted.parameters.len() != settlement.parameter_formals.len()
        || settlement.entry_parameters.len() != declared.parameters.len()
    {
        return Err(realization_error(
            "callback entry ABI",
            "callback signature drifts from its boundary entry plan",
        ));
    }
    let inbound_ordinals = settlement
        .parameter_formals
        .iter()
        .map(|formal| {
            let mut matching = settlement.entry_parameters.iter().filter(|parameter| {
                parameter.origin
                    == calling_conventions::BoundaryNativeParameterOrigin::SemanticFormal {
                        formal_ordinal: *formal,
                    }
            });
            let Some(parameter) = matching.next() else {
                return Err(realization_error(
                    "callback entry ABI",
                    "callback formal has no native parameter origin",
                ));
            };
            let boundary = usize::try_from(parameter.application.native_ordinal)
                .ok()
                .and_then(|ordinal| declared.parameters.get(ordinal));
            if matching.next().is_some()
                || boundary.is_none_or(|boundary| {
                    parameter.application.placement != *boundary
                        || parameter.application.shape != boundary.shape
                })
            {
                return Err(realization_error(
                    "callback entry ABI",
                    "callback native parameter application differs",
                ));
            }
            Ok(parameter.application.native_ordinal)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let entry = entry_planning::plan(entry_planning::PrivateFunctionEntryPlanning {
        identity: settlement.callback_function,
        frame: &callable.body.stage.program().frame,
        installations: callable.body.stage.installations().for_entry_planning(),
        inbound: settlement.boundary_entry_plan,
        inbound_ordinals: &inbound_ordinals,
        installed_plan: installed_plan.map(|(plan, _)| plan),
    })
    .map_err(|error| realization_error("callback entry ABI", error))?;
    Ok(PlannedPrivateBody {
        measurement: std::sync::OnceLock::new(),
        identity: settlement.callback_function,
        callable,
        entry,
    })
}

#[derive(Clone, PartialEq, Eq)]
struct PreparedEntry {
    scope: Arc<AdmittedInstalledInterruptScope>,
    entry: AdmittedInstalledInterruptEntry,
    plan: InstalledInterruptEntryPlan,
}

struct PreparedEntryPlans {
    entries: Vec<Option<PreparedEntry>>,
}

impl PreparedEntryPlans {
    fn new(count: usize) -> Self {
        Self {
            entries: vec![None; count],
        }
    }

    fn visit_dependencies(
        &mut self,
        body: &native_body_plan::NativeBodyPlan,
        selected: &[Option<PrivateEntryContract<'_>>],
        mut push: impl FnMut(usize),
    ) -> Result<(), Vec<Diagnostic>> {
        for RetainedInstallation { scope, entries } in retained_installations(body)? {
            self.retain(scope, &entries)?;
            for entry in entries {
                let known = selected.get(entry.placement_index).and_then(Option::as_ref);
                if !known.is_some_and(|row| {
                    row.callback_function == entry.callback_function
                        && row.terminal_operation == entry.operation
                        && row.entry == entry.entry().machine()
                }) {
                    return Err(realization_error(
                        "installed handler stack",
                        "arrival has no matching retained body and entry plan",
                    ));
                }
                push(entry.placement_index);
            }
        }
        Ok(())
    }

    fn retain(
        &mut self,
        scope: &AdmittedInstalledInterruptScope,
        entries: &[&AdmittedInstalledInterruptEntry],
    ) -> Result<(), Vec<Diagnostic>> {
        let fail = |reason| realization_error("installed entry preparation", reason);
        let anchor = scope
            .context_anchor()
            .ok_or_else(|| fail("executing installation has no retained timer anchor"))?;
        let timer = find_unique_by_key(entries, anchor.application(), |entry| {
            entry.placement.application_index
        })
        .ok_or_else(|| fail("timer anchor has no unique admitted callback"))?;
        if timer.callback_function != anchor.function()
            || timer.machine != scope.machine()
            || timer.operation != scope.operation()
            || timer.placement.application_index != scope.acknowledgement_application()
        {
            return Err(fail(
                "timer anchor differs from its admitted installation entry",
            ));
        }
        let ack_index =
            IndexedKeySlice::new(scope.acknowledgement_entries(), entries.len(), |ack| {
                (ack.application(), ack.machine())
            });
        let fatal_index = IndexedKeySlice::new(scope.fatal_entries(), entries.len(), |fatal| {
            (fatal.application(), fatal.machine())
        });
        let scope = Arc::new(scope.clone());
        for entry in entries {
            if entry.machine != scope.machine()
                || entry.operation != scope.operation()
                || entry.entry().psi() != timer.entry().psi()
                || entry.entry().target() != timer.entry().target()
            {
                return Err(fail(
                    "installed entry changed its parent program, target or operation",
                ));
            }
            let entry_key = (entry.placement.application_index, entry.entry().machine());
            let plan = if let Some(ack) =
                ack_index.find_first(entry_key, |ack| (ack.application(), ack.machine()))
            {
                InstalledInterruptEntryPlan::new(if ack.has_error_code() {
                    InstalledInterruptFrame::ErrorCode
                } else {
                    InstalledInterruptFrame::NoErrorCode
                })
            } else {
                let Some(fatal) = fatal_index
                    .find_unique(entry_key, |fatal| (fatal.application(), fatal.machine()))
                else {
                    return Err(fail("private entry has no exact admitted fatal handler"));
                };
                InstalledInterruptEntryPlan::fatal_context(
                    anchor.gate_byte_offset(),
                    fatal.gate_byte_offset(),
                    anchor.table_bytes(),
                )
                .ok_or_else(|| fail("fatal context has invalid retained gate geometry"))?
            };
            let retained = PreparedEntry {
                scope: Arc::clone(&scope),
                entry: (*entry).clone(),
                plan,
            };
            let slot = self
                .entries
                .get_mut(entry.placement_index)
                .ok_or_else(|| fail("installed placement exceeds the original callback roster"))?;
            if slot.as_ref().is_some_and(|prior| prior != &retained) {
                return Err(fail(
                    "one private placement has incompatible parent installation evidence",
                ));
            }
            *slot = Some(retained);
        }
        Ok(())
    }

    fn for_body(
        &self,
        settlement: &PrivateEntryContract<'_>,
        cohort: &AdmittedInstalledInterruptCohort,
    ) -> Result<
        Option<(
            InstalledInterruptEntryPlan,
            provider_admission::AdmittedInstalledEntryExecution,
        )>,
        Vec<Diagnostic>,
    > {
        let fail = |reason| realization_error("installed private entry", reason);
        let mut matching = cohort
            .entries()
            .iter()
            .filter(|entry| entry.placement_index == settlement.placement_index);
        let entry = matching.next();
        if matching.next().is_some() {
            return Err(fail(
                "private body has duplicate admitted placement identities",
            ));
        }
        let retained = self
            .entries
            .get(settlement.placement_index)
            .ok_or_else(|| fail("private placement exceeds the original callback roster"))?;
        match (entry, retained) {
            (None, None) => Ok(None),
            (Some(entry), Some(retained))
                if *entry == retained.entry
                    && entry.entry().psi() == settlement.psi
                    && entry.entry().machine() == settlement.entry
                    && entry.operation == settlement.terminal_operation
                    && entry.callback_function == settlement.callback_function
                    && retained.scope.machine() == entry.machine
                    && retained.scope.operation() == entry.operation =>
            {
                let execution = provider_admission::AdmittedInstalledEntryExecution::for_entry(
                    Arc::clone(&retained.scope),
                    entry,
                    cohort,
                )
                .map_err(fail)?;
                Ok(Some((retained.plan, execution)))
            }
            _ => Err(fail(
                "private entry changed its original installation, artifact or callback association",
            )),
        }
    }
}

fn find_unique_by_key<T, K: Copy + Ord>(
    slice: &[T],
    target: K,
    key_of: impl Fn(&T) -> K,
) -> Option<&T> {
    if slice.len() > 4 && slice.is_sorted_by_key(&key_of) {
        let start = slice.partition_point(|item| key_of(item) < target);
        let item = slice.get(start).filter(|item| key_of(item) == target)?;
        if slice
            .get(start + 1)
            .is_some_and(|next| key_of(next) == target)
        {
            return None;
        }
        return Some(item);
    }
    let mut matching = slice.iter().filter(|item| key_of(item) == target);
    match (matching.next(), matching.next()) {
        (Some(item), None) => Some(item),
        _ => None,
    }
}

// Adaptive lookup over small or pre-sorted slices: avoids allocating a sort
// buffer for single-query or <=4-element rosters while guaranteeing O(log n)
// lookups when many entries are queried against an unsorted slice.
enum IndexedKeySlice<'a, K, T> {
    Linear(&'a [T]),
    DirectSorted(&'a [T]),
    Sorted {
        slice: &'a [T],
        order: Vec<(K, usize)>,
    },
}

impl<'a, K: Copy + Ord, T> IndexedKeySlice<'a, K, T> {
    fn new(slice: &'a [T], query_count: usize, key_of: impl Fn(&T) -> K) -> Self {
        if query_count <= 1 || slice.len() <= 4 {
            return Self::Linear(slice);
        }
        if slice.is_sorted_by_key(&key_of) {
            return Self::DirectSorted(slice);
        }
        let mut order: Vec<(K, usize)> = slice
            .iter()
            .enumerate()
            .map(|(item_index, item)| (key_of(item), item_index))
            .collect();
        // Stable sort preserves first-match order on ties.
        order.sort_by_key(|(key, _)| *key);
        Self::Sorted { slice, order }
    }

    fn find_first(&self, target: K, key_of: impl Fn(&T) -> K) -> Option<&'a T> {
        match self {
            Self::Linear(slice) => slice.iter().find(|item| key_of(item) == target),
            Self::DirectSorted(slice) => {
                let item_position = slice.partition_point(|item| key_of(item) < target);
                slice
                    .get(item_position)
                    .filter(|item| key_of(item) == target)
            }
            Self::Sorted { slice, order } => {
                let item_position = order.partition_point(|(key, _)| *key < target);
                order
                    .get(item_position)
                    .filter(|(key, _)| *key == target)
                    .map(|&(_, item_index)| &slice[item_index])
            }
        }
    }

    fn find_unique(&self, target: K, key_of: impl Fn(&T) -> K) -> Option<&'a T> {
        match self {
            Self::Linear(slice) => {
                let mut matching = slice.iter().filter(|item| key_of(item) == target);
                match (matching.next(), matching.next()) {
                    (Some(item), None) => Some(item),
                    _ => None,
                }
            }
            Self::DirectSorted(slice) => {
                let start = slice.partition_point(|item| key_of(item) < target);
                let item = slice.get(start).filter(|item| key_of(item) == target)?;
                if slice
                    .get(start + 1)
                    .is_some_and(|next| key_of(next) == target)
                {
                    return None;
                }
                Some(item)
            }
            Self::Sorted { slice, order } => {
                let start = order.partition_point(|(key, _)| *key < target);
                let &(_, item_index) = order.get(start).filter(|(key, _)| *key == target)?;
                if order.get(start + 1).is_some_and(|(key, _)| *key == target) {
                    return None;
                }
                Some(&slice[item_index])
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{IndexedKeySlice, find_unique_by_key};

    #[test]
    fn indexed_key_slice_matches_linear_across_all_modes() {
        let sorted = [(1u32, 10u32), (2, 20), (2, 21), (4, 40), (5, 50)];
        let unsorted = [(5u32, 50u32), (2, 20), (1, 10), (4, 40), (2, 21)];

        let linear = IndexedKeySlice::new(&unsorted, 1, |&(k, _)| k);
        assert!(matches!(linear, IndexedKeySlice::Linear(_)));

        let direct = IndexedKeySlice::new(&sorted, 5, |&(k, _)| k);
        assert!(matches!(direct, IndexedKeySlice::DirectSorted(_)));

        let indexed = IndexedKeySlice::new(&unsorted, 5, |&(k, _)| k);
        assert!(matches!(indexed, IndexedKeySlice::Sorted { .. }));

        for key in 0u32..=6 {
            let expected_first = unsorted.iter().find(|&&(k, _)| k == key);
            assert_eq!(linear.find_first(key, |&(k, _)| k), expected_first);
            assert_eq!(direct.find_first(key, |&(k, _)| k), expected_first);
            assert_eq!(indexed.find_first(key, |&(k, _)| k), expected_first);

            let expected_unique = if key == 2 { None } else { expected_first };
            assert_eq!(linear.find_unique(key, |&(k, _)| k), expected_unique);
            assert_eq!(direct.find_unique(key, |&(k, _)| k), expected_unique);
            assert_eq!(indexed.find_unique(key, |&(k, _)| k), expected_unique);

            assert_eq!(
                find_unique_by_key(&sorted, key, |&(k, _)| k),
                expected_unique
            );
            assert_eq!(
                find_unique_by_key(&unsorted, key, |&(k, _)| k),
                expected_unique
            );
        }
    }
}
