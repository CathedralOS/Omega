//! Publish one canonical service namespace and each call's public reach.
//!
//! Source envelopes retain source service identities until the complete used
//! closure is known. Only ServiceMap converts them to hermetically ordered
//! Terminal identities. The receiving checker independently judges every call.

use super::identity;
use crate::source_state::TypedTrees;
use arena::IdTable;
use semantic_vocabulary::ServiceReachId;
use semantic_vocabulary::{MachineId, ServiceId};
use std::hash::BuildHasher;
use terminal_check_tables::{Checked, contracts::StaticCallableEnvelope};
use terminal_psi::{
    ServiceDeclaration, TerminalCallableEnvelope, TerminalCallableTermination, TerminalModule,
};
use terminal_semantics::body_services::ServiceCallers;

use crate::Elaboration;

pub(crate) type SourceInvocation = semantic_vocabulary::SynchronousInvocation<ServiceReachId>;

/// These identities belong to frozen typed trees, not a Terminal namespace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SourceEnvelope {
    pub service_reach: Vec<ServiceReachId>,
    pub invocations: Vec<SourceInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub termination: TerminalCallableTermination,
}

#[derive(Debug, Clone)]
struct ServiceSource {
    id: ServiceId,
    identity: String,
    name: String,
    parents: Vec<ServiceId>,
    schema: crate::source_state::service_declarations::RetainedServiceSurface,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct ServiceMap {
    declarations: Vec<ServiceSource>,
    bindings: Vec<(ServiceReachId, ServiceId)>,
    binding_slots: Vec<Option<usize>>,
    /// Source services a generic machine read at a call's type arguments
    /// resolves at those arguments, keyed by that machine.
    applied: Vec<(MachineId, ServiceReachId, ServiceId)>,
    applied_slots: Vec<Option<usize>>,
}
impl ServiceMap {
    const INLINE_LOOKUP_LIMIT: usize = 16;

    fn hash_binding_key(source: ServiceReachId) -> usize {
        arena::BuildIndexHasher.hash_one(source) as usize
    }

    fn hash_applied_key(context: MachineId, source: ServiceReachId) -> usize {
        arena::BuildIndexHasher.hash_one((context, source)) as usize
    }

    fn build_binding_slots(bindings: &[(ServiceReachId, ServiceId)]) -> Vec<Option<usize>> {
        if bindings.len() <= Self::INLINE_LOOKUP_LIMIT {
            return Vec::new();
        }
        let slot_capacity = ((bindings.len() * 10) / 7 + 1).next_power_of_two().max(32);
        let mut slots: Vec<Option<usize>> = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (binding_index, &(source, _)) in bindings.iter().enumerate() {
            let mut slot_index = Self::hash_binding_key(source) & slot_mask;
            loop {
                match slots[slot_index] {
                    Some(existing_index) => {
                        if bindings[existing_index].0 == source {
                            break;
                        }
                        slot_index = (slot_index + 1) & slot_mask;
                    }
                    None => {
                        slots[slot_index] = Some(binding_index);
                        break;
                    }
                }
            }
        }
        slots
    }

    fn build_applied_slots(
        applied: &[(MachineId, ServiceReachId, ServiceId)],
    ) -> Vec<Option<usize>> {
        if applied.len() <= Self::INLINE_LOOKUP_LIMIT {
            return Vec::new();
        }
        let slot_capacity = ((applied.len() * 10) / 7 + 1).next_power_of_two().max(32);
        let mut slots: Vec<Option<usize>> = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (applied_index, &(machine, source, _)) in applied.iter().enumerate() {
            let mut slot_index = Self::hash_applied_key(machine, source) & slot_mask;
            loop {
                match slots[slot_index] {
                    Some(existing_index) => {
                        let (existing_machine, existing_source, _) = applied[existing_index];
                        if existing_machine == machine && existing_source == source {
                            break;
                        }
                        slot_index = (slot_index + 1) & slot_mask;
                    }
                    None => {
                        slots[slot_index] = Some(applied_index);
                        break;
                    }
                }
            }
        }
        slots
    }

    fn lookup_applied(&self, context: MachineId, source: ServiceReachId) -> Option<ServiceId> {
        if self.applied_slots.is_empty() {
            return self.applied.iter().find_map(|(machine, known, id)| {
                (*machine == context && *known == source).then_some(*id)
            });
        }
        let slot_mask = self.applied_slots.len() - 1;
        let mut slot_index = Self::hash_applied_key(context, source) & slot_mask;
        loop {
            let applied_index = self.applied_slots[slot_index]?;
            let (machine, known, id) = self.applied[applied_index];
            if machine == context && known == source {
                return Some(id);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    fn lookup_binding(&self, source: ServiceReachId) -> Option<ServiceId> {
        if self.binding_slots.is_empty() {
            return self
                .bindings
                .iter()
                .find_map(|(known, id)| (*known == source).then_some(*id));
        }
        let slot_mask = self.binding_slots.len() - 1;
        let mut slot_index = Self::hash_binding_key(source) & slot_mask;
        loop {
            let binding_index = self.binding_slots[slot_index]?;
            let (known, id) = self.bindings[binding_index];
            if known == source {
                return Some(id);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    pub(crate) fn prepare(
        typed: &TypedTrees,
        context: MachineId,
        registry: &IdTable<
            ServiceId,
            (
                crate::source_state::trait_definition::AppliedTraitScope<'_>,
                Vec<ServiceId>,
            ),
        >,
        bindings: Vec<(ServiceReachId, ServiceId)>,
        applied: Vec<(MachineId, ServiceReachId, ServiceId)>,
        catalog: crate::source_state::service_declarations::ServiceCatalog<'_>,
    ) -> Checked<Self> {
        let mut identities = Vec::with_capacity(registry.len());
        for (_, (scope, parents)) in registry.iter() {
            if !scope.declaration.is_boundary {
                return Err(identity(
                    context,
                    "ordinary trait cannot enter the service namespace",
                ));
            }
            for parent in parents {
                let (parent_scope, _) = registry
                    .get(*parent)
                    .ok_or_else(|| identity(context, "service parent has no exact registry row"))?;
                if !parent_scope.declaration.is_boundary {
                    return Err(identity(
                        context,
                        "service parent names an ordinary contract trait",
                    ));
                }
            }
            let identity_text = scope
                .canonical_service_application_identity(typed)
                .and_then(|identity| typed.type_identity_text(identity))
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| {
                    identity(
                        context,
                        "service has no complete exact application identity",
                    )
                })?;
            identities.push(identity_text);
        }
        if identities.len() > 1 {
            let mut ordered = identities.iter().map(String::as_str).collect::<Vec<_>>();
            ordered.sort_unstable();
            if ordered.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(identity(
                    context,
                    "distinct source services have one application identity",
                ));
            }
        }
        let applications = registry
            .iter()
            .zip(&identities)
            .map(|((_, (scope, _)), identity)| (scope.declaration.symbol, identity.as_str()))
            .collect::<Vec<_>>();
        let schemas = catalog
            .retain_service_applications(&applications)
            .map_err(|error| crate::read::services::unavailable(context, error.message))?;
        let declarations = registry
            .iter()
            .zip(identities)
            .zip(schemas)
            .map(
                |(((id, (scope, parents)), identity), schema)| ServiceSource {
                    id,
                    identity,
                    name: scope.declaration.name.as_str().to_owned(),
                    parents: parents.clone(),
                    schema,
                },
            )
            .collect();
        for id in bindings
            .iter()
            .map(|(_, id)| id)
            .chain(applied.iter().map(|(_, _, id)| id))
        {
            if registry.get(*id).is_none() {
                return Err(identity(
                    context,
                    "source service binding has no exact registry row",
                ));
            }
        }
        let binding_slots = Self::build_binding_slots(&bindings);
        let applied_slots = Self::build_applied_slots(&applied);
        Ok(Self {
            declarations,
            bindings,
            binding_slots,
            applied,
            applied_slots,
        })
    }
    pub(crate) fn service(&self, context: MachineId, source: ServiceReachId) -> Checked<ServiceId> {
        self.lookup_applied(context, source)
            .or_else(|| self.lookup_binding(source))
            .ok_or_else(|| identity(context, "service is outside the retained canonical closure"))
    }
    pub(crate) fn identity(&self, service: ServiceId) -> Option<&str> {
        let probe = (service.get() as usize).saturating_sub(1);
        if let Some(source) = self.declarations.get(probe)
            && source.id == service
        {
            return Some(source.identity.as_str());
        }
        self.declarations
            .iter()
            .find(|source| source.id == service)
            .map(|source| source.identity.as_str())
    }
    pub(crate) fn row(
        &self,
        context: MachineId,
        sources: &[ServiceReachId],
    ) -> Checked<Vec<ServiceId>> {
        if sources.is_empty() {
            return Ok(Vec::new());
        }
        let mut row = sources
            .iter()
            .map(|source| self.service(context, *source))
            .collect::<Checked<Vec<_>>>()?;
        if row.len() > 1 && !row.windows(2).all(|pair| pair[0] < pair[1]) {
            row.sort();
            row.dedup();
        }
        Ok(row)
    }
    pub(crate) fn envelope(
        &self,
        context: MachineId,
        source: &SourceEnvelope,
    ) -> Checked<TerminalCallableEnvelope> {
        let mut invocations = source
            .invocations
            .iter()
            .map(|target| target.try_map_service(|id| self.service(context, *id)))
            .collect::<Checked<Vec<_>>>()?;
        if invocations.len() > 1 && !invocations.windows(2).all(|pair| pair[0] < pair[1]) {
            invocations.sort();
            invocations.dedup();
        }
        Ok(TerminalCallableEnvelope {
            service_reach: self.row(context, &source.service_reach)?,
            invocations,
            suspends: source.suspends,
            blocks: source.blocks,
            termination: source.termination.clone(),
        })
    }
    pub(crate) fn publish(
        &self,
        context: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<Vec<String>> {
        if !module.interfaces.services.is_empty() {
            return Err(identity(context, "service namespace was already published"));
        }
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let mut names = Vec::with_capacity(self.declarations.len());
        let mut schemas = Vec::with_capacity(self.declarations.len());
        let prepared = (|| {
            for source in &self.declarations {
                let schema = source
                    .schema
                    .surface()
                    .map_err(|error| crate::read::services::unavailable(context, error.message))?;
                if schema.declaration.root_application_identity() != Some(source.identity.as_str())
                {
                    return Err(identity(
                        context,
                        "service schema changed its exact namespace application",
                    ));
                }
                let declaration = schema
                    .nominal_identity
                    .as_ref()
                    .map_err(|error| identity(context, error.message.clone()))?;
                let application = identities.intern(&source.identity);
                schemas.push(terminal_psi::TerminalServiceSchema {
                    declaration: identities.intern(declaration),
                    application,
                    surface: std::sync::Arc::clone(schema.declaration),
                });
                module.interfaces.services.push(ServiceDeclaration {
                    id: source.id,
                    identity: application,
                    parents: source.parents.clone(),
                });
                names.push(source.name.clone());
            }
            Ok(())
        })();
        module.identities = identities.build();
        prepared?;
        module.interfaces.service_schemas =
            terminal_psi::TerminalServiceSchema::join(&module.interfaces.service_schemas, &schemas)
                .map_err(|reason| identity(context, reason))?;
        Ok(names)
    }
}

pub use terminal_check_tables::contracts::ServiceReach;

#[derive(Default)]
struct CompletedServiceSet {
    items: Vec<ServiceReachId>,
    slots: Vec<Option<usize>>,
}

impl CompletedServiceSet {
    const INLINE_LIMIT: usize = 16;

    fn hash_service(service: ServiceReachId) -> usize {
        arena::BuildIndexHasher.hash_one(service) as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (item_index, &service) in self.items.iter().enumerate() {
            let mut slot_index = Self::hash_service(service) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(item_index);
        }
        self.slots = next_slots;
    }

    fn contains(&self, service: ServiceReachId) -> bool {
        if self.slots.is_empty() {
            return self.items.contains(&service);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_service(service) & slot_mask;
        while let Some(item_index) = self.slots[slot_index] {
            if self.items[item_index] == service {
                return true;
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
        false
    }

    fn insert(&mut self, service: ServiceReachId) {
        if self.slots.is_empty() {
            if self.items.contains(&service) {
                return;
            }
            self.items.push(service);
            if self.items.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return;
        }
        if (self.items.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_service(service) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(item_index) => {
                    if self.items[item_index] == service {
                        return;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let item_index = self.items.len();
                    self.items.push(service);
                    self.slots[slot_index] = Some(item_index);
                    return;
                }
            }
        }
    }

    fn into_sorted(mut self) -> Vec<ServiceReachId> {
        if self.items.len() > 1 && !self.items.is_sorted() {
            self.items.sort_unstable();
        }
        self.items
    }
}

pub(crate) fn source_closure(
    typed: &TypedTrees,
    context: MachineId,
    roots: &[ServiceReachId],
) -> Checked<Vec<ServiceReachId>> {
    struct Frame<'a> {
        service: ServiceReachId,
        siblings: &'a [ServiceReachId],
    }

    // Borrow the remaining siblings in each row. The stack grows only with
    // inheritance depth, even when many roots or parents point to one service.
    let mut path: Vec<Frame<'_>> = Vec::new();
    let mut completed = CompletedServiceSet::default();
    let mut remaining = roots;
    loop {
        let Some((&source, siblings)) = remaining.split_last() else {
            let Some(frame) = path.pop() else {
                return Ok(completed.into_sorted());
            };
            completed.insert(frame.service);
            remaining = frame.siblings;
            continue;
        };

        remaining = siblings;
        let service = typed.service_reaches.canonical_id(source);
        if completed.contains(service) {
            continue;
        }
        let definition = typed
            .service_reaches
            .definition(service)
            .ok_or_else(|| identity(context, "service reach names an unknown declaration"))?;
        if definition.parents.is_empty() {
            completed.insert(service);
            continue;
        }
        if path.iter().any(|frame| frame.service == service) {
            return Err(crate::reject(
                context,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::MachineEntry),
                "service inheritance has a cycle",
            ));
        }
        path.push(Frame { service, siblings });
        remaining = &definition.parents;
    }
}

/// Writtenness comes from the exact source declaration, including a closed
/// requirement's retained template. A normalized empty row cannot supply it.
pub(crate) fn has_authored_ceiling(
    typed: &TypedTrees,
    context: MachineId,
    symbol: symbols::SymbolHandle,
) -> Checked<bool> {
    authored_ceiling_owner(typed, context, symbol).map(|owner| owner.is_some())
}

pub(crate) fn authored_ceiling_owner(
    typed: &TypedTrees,
    context: MachineId,
    symbol: symbols::SymbolHandle,
) -> Checked<Option<symbols::SymbolHandle>> {
    let mut current = symbol;
    let mut inline = [symbols::SymbolHandle::invalid(); 8];
    let mut inline_len = 0usize;
    let mut spill: Vec<symbols::SymbolHandle> = Vec::new();
    loop {
        if !typed.symbols.symbols().nodes().is_valid(current)
            || inline[..inline_len].contains(&current)
            || spill.contains(&current)
        {
            return Err(identity(
                context,
                "service ceiling has stale or cyclic declaration provenance",
            ));
        }
        if inline_len < inline.len() {
            inline[inline_len] = current;
            inline_len += 1;
        } else {
            spill.push(current);
        }
        if typed
            .authored_service_reach_rows_for(current)
            .next()
            .is_some()
        {
            return Ok(Some(current));
        }
        if let Some(application) = typed.closed_requirement_application(current) {
            current = application.template;
            continue;
        }
        if let Some(machine) = typed.machine_by_own_or_state_symbol(current) {
            if machine.symbol != current {
                current = machine.symbol;
                continue;
            }
            if let Some(template) = crate::template_of(typed, current) {
                current = template;
                continue;
            }
        }
        return Ok(None);
    }
}

/// An interned empty row also represents an omitted clause. Only authored
/// provenance (including a generated machine's template) establishes a promise.
pub(crate) fn written_ceiling(
    typed: &TypedTrees,
    context: MachineId,
    symbol: symbols::SymbolHandle,
) -> Checked<Option<Vec<ServiceReachId>>> {
    let machine = typed
        .machine_by_symbol(symbol)
        .ok_or_else(|| identity(context, "reach header has no exact machine declaration"))?;
    authored_source_ceiling(typed, context, symbol, machine.service_reach_row)
}

/// Source provenance distinguishes omission from an explicitly empty row.
/// Members belong to the prepared application, whose receiver and method
/// arguments have already been substituted into this row.
pub(crate) fn authored_source_ceiling(
    typed: &TypedTrees,
    context: MachineId,
    symbol: symbols::SymbolHandle,
    row: semantic_vocabulary::ServiceReachRowId,
) -> Checked<Option<Vec<ServiceReachId>>> {
    if !has_authored_ceiling(typed, context, symbol)? {
        return Ok(None);
    }
    crate::read::services::finite_reach(typed, context, row).map(Some)
}

/// Infer the services needed by native borrows and external instructions even
/// in a machine with no calls or authored ceiling.
fn operation_reach(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> Checked<Vec<ServiceId>> {
    let mut reached = Vec::new();
    let mut pending = Vec::new();
    for operation in machine.operations() {
        let row = terminal_semantics::storage::native_borrows::required_services(module, operation)
            .map_err(|reason| crate::read::services::unavailable(machine.id, reason))?;
        union(&mut reached, &row);
        if let Some(terminal_psi::ExternalReach::InstructionService(Some(service))) =
            operation.kind.external_reach()
        {
            pending.clear();
            pending.push(service);
            while let Some(service) = pending.pop() {
                if reached.binary_search(&service).is_ok() {
                    continue;
                }
                let declaration = module.service(service).ok_or_else(|| {
                    identity(machine.id, "external instruction names an absent service")
                })?;
                union(&mut reached, &[service]);
                pending.extend_from_slice(&declaration.parents);
            }
        }
    }
    Ok(reached)
}

/// State canonical rows from actual lowered direct, callable and boundary calls.
/// No acceptance follows from this computation; the receiving judgment checks it.
pub(crate) fn publish(
    entry: Option<MachineId>,
    services: &ServiceMap,
    install_work_machines: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    elaboration: &mut Elaboration,
) -> Checked<()> {
    // A declaration module has no executable root. Its diagnostic coordinate
    // still locates failures while every machine's reach is published below.
    let diagnostic = entry.unwrap_or_else(|| MachineId::new(1).expect("1 is nonzero"));
    if !elaboration.reach.ceilings.is_empty() || !elaboration.reach.names.is_empty() {
        return Err(identity(
            diagnostic,
            "service request metadata was already published",
        ));
    }
    elaboration.reach.names = services.publish(diagnostic, &mut elaboration.module)?;
    let mut ceilings = Vec::with_capacity(elaboration.module.machines.len());
    for machine in &elaboration.module.machines {
        // Lowering retained the authored bound and its applied service
        // identities. Publish those records for named machines and for
        // conformance entries built from requirement signatures.
        // A bodyless requirement keeps its authored bound too. Retaining
        // that contract creates neither an executable body nor an envelope.
        ceilings.push(machine.declared_service_reach.clone());
    }
    let mut published = elaboration
        .module
        .machines
        .iter()
        .zip(&ceilings)
        .map(|(machine, ceiling)| match ceiling {
            Some(row) => Ok(row.clone()),
            None => operation_reach(&elaboration.module, machine),
        })
        .collect::<Checked<Vec<_>>>()?;
    let position = |machine: MachineId| {
        usize::try_from(machine.get() - 1)
            .map_err(|_| identity(diagnostic, "machine coordinate exceeds host width"))
    };
    // Logical requirements have no body from which to infer reach. Calls use
    // their retained abstract bounds without publishing an executable declaration.
    // An omitted bound remains open in requirement_ceilings.
    for requirement in &elaboration.requirements {
        let ceiling = elaboration
            .requirement_ceilings
            .get(*requirement)
            .ok_or_else(|| identity(*requirement, "requirement lost its service ceiling"))?;
        if let crate::Ceiling::Authored(reach) = &ceiling.reaches {
            *published.get_mut(position(*requirement)?).ok_or_else(|| {
                identity(
                    *requirement,
                    "requirement has no published reach coordinate",
                )
            })? = reach.clone();
        }
    }
    // Identify the selected StaticInterruptWork machine for each
    // X86StaticInterruptScope::run boundary so its checked reach propagates
    // through the installer without adding InterruptControl when Work stays masked.
    let install_work = InstallWorkIndex::new(
        install_work_machines
            .iter()
            .filter_map(|&(boundary_id, work_id)| Some((boundary_id, position(work_id).ok()?)))
            .collect(),
    );
    let has_callable_calls = elaboration
        .module
        .machines
        .iter()
        .any(|machine| machine.callable_invocations().next().is_some());
    let callable_values = has_callable_calls
        .then(|| {
            terminal_semantics::callable_values::terminal_callable_values(&elaboration.module).ok()
        })
        .flatten();
    // Resolve fixed contributions once. Only dependencies on other machine
    // rows need to be revisited when a callee gains a service.
    let mut callers = ServiceCallers::new(published.len());
    let machine_count = published.len();
    for machine in &elaboration.module.machines {
        let caller = position(machine.id)?;
        if ceilings
            .get(caller)
            .ok_or_else(|| identity(machine.id, "machine has no authored reach metadata"))?
            .is_some()
        {
            continue;
        }
        let row = published
            .get_mut(caller)
            .ok_or_else(|| identity(machine.id, "caller lost its published reach row"))?;
        for call in machine.module_invocations() {
            let callee = position(call.inputs.callee)?;
            if callee >= machine_count {
                return Err(identity(
                    machine.id,
                    "reach call names a machine outside the module",
                ));
            }
            callers.record(caller, callee);
        }
        for call in machine.callable_invocations() {
            let narrowed = callable_values.as_ref().and_then(|values| {
                let possibilities = terminal_semantics::callable_values::resolve_callable_value(
                    values,
                    terminal_semantics::callable_values::CallableValueQuery::Scalar {
                        machine: machine.id,
                        value: call.inputs.callee,
                        contract: call.inputs.contract,
                    },
                )
                .ok()?;
                (!possibilities.descriptors.is_empty()
                    || !possibilities.inputs.is_empty()
                    || !possibilities.unresolved_ceilings.is_empty())
                .then_some(possibilities)
            });
            if let Some(possibilities) = narrowed {
                for descriptor_id in &possibilities.descriptors {
                    let descriptor = elaboration
                        .module
                        .execution
                        .callables
                        .descriptor(*descriptor_id)
                        .ok_or_else(|| {
                            identity(
                                machine.id,
                                "reach call lost its retained callable descriptor",
                            )
                        })?;
                    let callee = position(descriptor.machine)?;
                    if callee >= machine_count {
                        return Err(identity(
                            machine.id,
                            "reach descriptor names a machine outside the module",
                        ));
                    }
                    callers.record(caller, callee);
                }
                for input in &possibilities.inputs {
                    let contract = elaboration
                        .module
                        .execution
                        .callables
                        .contract(input.contract)
                        .ok_or_else(|| {
                            identity(machine.id, "reach call lost its retained callable contract")
                        })?;
                    union(row, &contract.envelope.service_reach);
                }
                for ceiling in &possibilities.unresolved_ceilings {
                    let contract = elaboration
                        .module
                        .execution
                        .callables
                        .contract(*ceiling)
                        .ok_or_else(|| {
                            identity(machine.id, "reach call lost its retained callable contract")
                        })?;
                    union(row, &contract.envelope.service_reach);
                }
            } else {
                let contract = elaboration
                    .module
                    .execution
                    .callables
                    .contract(call.inputs.contract)
                    .ok_or_else(|| {
                        identity(machine.id, "reach call lost its retained callable contract")
                    })?;
                union(row, &contract.envelope.service_reach);
            }
        }
        for call in machine.boundary_invocations() {
            let boundary = elaboration
                .module
                .boundary_machine(call.boundary)
                .ok_or_else(|| {
                    identity(
                        machine.id,
                        "reach call lost its retained boundary declaration",
                    )
                })?;
            union(row, &boundary.published_service_ceiling);
            if let Some(work_pos) = install_work.first_work_position(call.boundary)
                && work_pos < machine_count
            {
                callers.record(caller, work_pos);
            }
        }
    }
    callers.propagate(&mut published);
    let boundary_machine_lookup = BoundaryRowLookup::for_slice(
        &elaboration.module.interfaces.boundary_machines,
        install_work.entries.len(),
        |row| row.id,
    );
    let boundary_envelope_lookup = BoundaryRowLookup::for_optional_slice(
        &elaboration.module.execution.callables.boundary_envelopes,
        install_work.entries.len(),
        |row| row.boundary,
    );
    for &(boundary_id, work_pos) in &install_work.entries {
        if let Some(work_row) = published.get(work_pos) {
            if let Some(boundary_index) = boundary_machine_lookup.first_in_slice(
                &elaboration.module.interfaces.boundary_machines,
                boundary_id,
                |row| row.id,
            ) {
                let boundary = &mut elaboration.module.interfaces.boundary_machines[boundary_index];
                union(&mut boundary.published_service_ceiling, work_row);
                if !boundary.service_reach_is_installation_bound {
                    union(&mut boundary.fixed_service_reach, work_row);
                }
            }
            if let Some(slot_index) = boundary_envelope_lookup.first_in_optional_slice(
                &elaboration.module.execution.callables.boundary_envelopes,
                boundary_id,
                |row| row.boundary,
            ) && let Some(slot) =
                elaboration.module.execution.callables.boundary_envelopes[slot_index].as_mut()
            {
                union(&mut slot.envelope.service_reach, work_row);
            }
        }
    }
    for machine in &mut elaboration.module.machines {
        let at = position(machine.id)?;
        let ceiling = ceilings
            .get(at)
            .ok_or_else(|| identity(machine.id, "machine lost its reach ceiling"))?;
        let row = published
            .get(at)
            .ok_or_else(|| identity(machine.id, "machine lost its published reach"))?;
        machine.declared_service_reach = ceiling.clone();
        machine.published_service_ceiling = row.clone();
        if let Some(named) = elaboration
            .module
            .execution
            .callables
            .machine_envelopes
            .get_mut(at)
            .and_then(Option::as_mut)
        {
            if named.machine != machine.id {
                return Err(identity(
                    machine.id,
                    "source and lowered reach projections disagree",
                ));
            }
            if named.envelope.service_reach != *row {
                if ceiling.is_none()
                    && row
                        .iter()
                        .all(|service| named.envelope.service_reach.binary_search(service).is_ok())
                {
                    named.envelope.service_reach = row.clone();
                } else {
                    return Err(identity(
                        machine.id,
                        "source and lowered reach projections disagree",
                    ));
                }
            }
        }
    }
    if let Some(entry) = entry {
        elaboration.module.interfaces.root_service_reach.concrete = published
            .get(position(entry)?)
            .ok_or_else(|| identity(entry, "program entry has no published reach"))?
            .clone();
    }
    for ceiling in ceilings {
        elaboration.reach.ceilings.push(ceiling);
    }
    Ok(())
}
struct InstallWorkIndex {
    entries: Vec<(semantic_vocabulary::BoundaryMachineId, usize)>,
    first_by_boundary: Vec<(semantic_vocabulary::BoundaryMachineId, usize)>,
}

impl InstallWorkIndex {
    const INLINE_LOOKUP_LIMIT: usize = 4;

    fn new(entries: Vec<(semantic_vocabulary::BoundaryMachineId, usize)>) -> Self {
        let first_by_boundary = if entries.len() <= Self::INLINE_LOOKUP_LIMIT {
            Vec::new()
        } else {
            let mut indexed: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> = entries
                .iter()
                .enumerate()
                .map(|(entry_index, &(boundary_id, _))| (boundary_id, entry_index))
                .collect();
            if !indexed.windows(2).all(|pair| pair[0].0 < pair[1].0) {
                indexed
                    .sort_unstable_by_key(|&(boundary_id, entry_index)| (boundary_id, entry_index));
                indexed.dedup_by_key(|(boundary_id, _)| *boundary_id);
            }
            indexed
        };
        Self {
            entries,
            first_by_boundary,
        }
    }

    fn first_work_position(
        &self,
        boundary_id: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<usize> {
        if self.first_by_boundary.is_empty() {
            return self
                .entries
                .iter()
                .find(|&&(id, _)| id == boundary_id)
                .map(|&(_, work_pos)| work_pos);
        }
        let found_index = self
            .first_by_boundary
            .binary_search_by_key(&boundary_id, |&(id, _)| id)
            .ok()?;
        let entry_index = self.first_by_boundary[found_index].1;
        Some(self.entries[entry_index].1)
    }
}

enum BoundaryRowLookup {
    Inline,
    SortedDirect,
    FirstByBoundary(Vec<(semantic_vocabulary::BoundaryMachineId, usize)>),
}

impl BoundaryRowLookup {
    const INLINE_ROW_LIMIT: usize = 8;

    fn for_slice<T>(
        rows: &[T],
        query_count: usize,
        boundary_of: impl Fn(&T) -> semantic_vocabulary::BoundaryMachineId,
    ) -> Self {
        if query_count <= 1 || rows.len() <= Self::INLINE_ROW_LIMIT {
            return Self::Inline;
        }
        if rows
            .windows(2)
            .all(|pair| boundary_of(&pair[0]) < boundary_of(&pair[1]))
        {
            return Self::SortedDirect;
        }
        let mut indexed: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> = rows
            .iter()
            .enumerate()
            .map(|(row_index, row)| (boundary_of(row), row_index))
            .collect();
        indexed.sort_unstable_by_key(|&(boundary_id, row_index)| (boundary_id, row_index));
        indexed.dedup_by_key(|(boundary_id, _)| *boundary_id);
        Self::FirstByBoundary(indexed)
    }

    fn first_in_slice<T>(
        &self,
        rows: &[T],
        boundary_id: semantic_vocabulary::BoundaryMachineId,
        boundary_of: impl Fn(&T) -> semantic_vocabulary::BoundaryMachineId,
    ) -> Option<usize> {
        match self {
            Self::Inline => rows.iter().position(|row| boundary_of(row) == boundary_id),
            Self::SortedDirect => rows.binary_search_by_key(&boundary_id, boundary_of).ok(),
            Self::FirstByBoundary(indexed) => indexed
                .binary_search_by_key(&boundary_id, |&(id, _)| id)
                .ok()
                .map(|found_index| indexed[found_index].1),
        }
    }

    fn for_optional_slice<T>(
        rows: &[Option<T>],
        query_count: usize,
        boundary_of: impl Fn(&T) -> semantic_vocabulary::BoundaryMachineId,
    ) -> Self {
        if query_count <= 1 || rows.len() <= Self::INLINE_ROW_LIMIT {
            return Self::Inline;
        }
        let mut indexed: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> = rows
            .iter()
            .enumerate()
            .filter_map(|(slot_index, slot)| {
                slot.as_ref().map(|row| (boundary_of(row), slot_index))
            })
            .collect();
        if !indexed.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            indexed.sort_unstable_by_key(|&(boundary_id, slot_index)| (boundary_id, slot_index));
            indexed.dedup_by_key(|(boundary_id, _)| *boundary_id);
        }
        Self::FirstByBoundary(indexed)
    }

    fn first_in_optional_slice<T>(
        &self,
        rows: &[Option<T>],
        boundary_id: semantic_vocabulary::BoundaryMachineId,
        boundary_of: impl Fn(&T) -> semantic_vocabulary::BoundaryMachineId,
    ) -> Option<usize> {
        match self {
            Self::Inline => rows.iter().position(|slot| {
                slot.as_ref()
                    .is_some_and(|row| boundary_of(row) == boundary_id)
            }),
            Self::SortedDirect => unreachable!("optional slices never select SortedDirect"),
            Self::FirstByBoundary(indexed) => indexed
                .binary_search_by_key(&boundary_id, |&(id, _)| id)
                .ok()
                .map(|found_index| indexed[found_index].1),
        }
    }
}

fn union<T: Ord + Clone>(to: &mut Vec<T>, from: &[T]) {
    if from.is_empty() {
        return;
    }
    if let [item] = from {
        if let Err(pos) = to.binary_search(item) {
            to.insert(pos, item.clone());
        }
        return;
    }
    if to.is_empty() {
        to.extend_from_slice(from);
        if to.len() > 1 && !to.windows(2).all(|pair| pair[0] < pair[1]) {
            to.sort();
            to.dedup();
        }
        return;
    }
    let prefix_len = to.len();
    for item in from {
        if to[..prefix_len].binary_search(item).is_err() {
            to.push(item.clone());
        }
    }
    if to.len() != prefix_len {
        to.sort();
        to.dedup();
    }
}

/// A conformance witness can call a generic helper whose service reach closes
/// only once its exact callback arguments have been applied to the lowered calls.
pub(crate) fn retain_check_form_envelopes(
    elaboration: &mut Elaboration,
    checking: &IdTable<MachineId, Option<StaticCallableEnvelope>>,
) -> Result<(), &'static str> {
    if !elaboration.check_form_envelopes.is_empty() {
        return Err("check-form envelopes were already retained");
    }
    if elaboration.undeclared.len() > 1 && !elaboration.undeclared.is_sorted_by_key(|(id, _)| *id) {
        elaboration.undeclared.sort_unstable_by_key(|(id, _)| *id);
    }
    for &(id, _) in &elaboration.undeclared {
        let slot = &mut elaboration.module.execution.callables.machine_envelopes;
        if let Some(row) = slot.get_mut((id.get() - 1) as usize).and_then(Option::take) {
            if row.machine != id {
                return Err("check-form envelope belongs to another machine");
            }
            elaboration.check_form_envelopes.push(row);
            continue;
        }
        let Some(known) = checking.get(id).and_then(Option::as_ref) else {
            continue;
        };
        let Ok(position) = elaboration
            .static_reach_summaries
            .binary_search_by_key(&id, |row| row.machine)
        else {
            continue;
        };
        let term = &elaboration.static_reach_summaries[position].term;
        if !term.parameters.is_empty() {
            continue;
        }
        let machine = elaboration
            .module
            .machine(id)
            .ok_or("check-form reach has no machine")?;
        if machine.blocks.is_empty() || machine.published_service_ceiling != term.concrete {
            continue;
        }
        elaboration
            .check_form_envelopes
            .push(terminal_psi::TerminalMachineEnvelope {
                machine: id,
                envelope: TerminalCallableEnvelope {
                    service_reach: term.concrete.clone(),
                    invocations: known.invocations.clone(),
                    suspends: known.suspends,
                    blocks: known.blocks,
                    termination: known.termination.clone(),
                },
            });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::trait_definition::{AppliedTraitScope, TraitDefinition};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn source_closure_visits_every_root_and_canonicalizes_shared_parents() {
        let context = MachineId::new(1).unwrap();
        let mut typed = TypedTrees::default();
        let services = &mut typed.service_reaches;
        let base = services.intern(symbols::SymbolHandle::from_parts(1, 1), "Base");
        let alias = services.intern(symbols::SymbolHandle::from_parts(2, 1), "Alias");
        let left = services.intern(symbols::SymbolHandle::from_parts(3, 1), "Left");
        let right = services.intern(symbols::SymbolHandle::from_parts(4, 1), "Right");
        let root = services.intern(symbols::SymbolHandle::from_parts(5, 1), "Root");
        services.set_canonical_id(alias, base);
        services.set_parents(left, vec![alias]);
        services.set_parents(right, vec![base]);
        services.set_parents(root, vec![left, right]);
        let mut roots = [alias; 65];
        roots[64] = root;
        assert_eq!(
            source_closure(&typed, context, &roots).unwrap(),
            [base, left, right, root]
        );
        assert!(source_closure(&typed, context, &[]).unwrap().is_empty());
    }

    #[test]
    fn source_closure_walks_a_deep_inheritance_chain() {
        let context = MachineId::new(1).unwrap();
        let mut typed = TypedTrees::default();
        let chain: [ServiceReachId; 70] = std::array::from_fn(|index| {
            let symbol = symbols::SymbolHandle::from_parts(index as u32 + 1, 1);
            typed
                .service_reaches
                .intern(symbol, &format!("Service{index}"))
        });
        for pair in chain.windows(2) {
            typed.service_reaches.set_parents(pair[1], vec![pair[0]]);
        }
        assert_eq!(
            source_closure(&typed, context, &chain[69..]).unwrap(),
            chain
        );
    }

    #[test]
    fn source_closure_rejects_unknown_parents_and_cycles() {
        let context = MachineId::new(1).unwrap();
        let mut typed = TypedTrees::default();
        let first = typed
            .service_reaches
            .intern(symbols::SymbolHandle::from_parts(1, 1), "First");
        let second = typed
            .service_reaches
            .intern(symbols::SymbolHandle::from_parts(2, 1), "Second");
        typed.service_reaches.set_parents(first, vec![second]);
        typed
            .service_reaches
            .set_parents(second, vec![ServiceReachId::NULL]);
        assert_eq!(
            source_closure(&typed, context, &[first])
                .unwrap_err()
                .detail,
            "service reach names an unknown declaration"
        );
        typed.service_reaches.set_parents(second, vec![first]);
        assert_eq!(
            source_closure(&typed, context, &[first])
                .unwrap_err()
                .detail,
            "service inheritance has a cycle"
        );
    }

    #[test]
    fn ordinary_contract_traits_cannot_enter_the_service_namespace() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declaration = symbols
            .insert_children(
                root,
                [(SymbolKind::Trait, SymbolNameRef::Static("Contract"))],
            )
            .handle_at(0);
        let typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let ordinary = TraitDefinition {
            symbol: declaration,
            name: crate::source_state::name::Identifier::generated("Contract"),
            is_boundary: false,
            ..Default::default()
        };
        let mut registry = IdTable::default();
        registry.push((AppliedTraitScope::abstract_scope(&ordinary), Vec::new()));
        let context = crate::source_state::provider_declarations::ProviderPlanningContext::new(
            &typed,
            source_provenance::DependencyScope::Product,
        );
        let catalog = std::sync::Arc::new(
            crate::source_state::service_declarations::PreparedServiceCatalog::prepare(
                context,
                &[],
            ),
        );
        let refusal = ServiceMap::prepare(
            &typed,
            MachineId::new(1).unwrap(),
            &registry,
            Vec::new(),
            Vec::new(),
            catalog.bind(context).unwrap(),
        )
        .unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert_eq!(
            refusal.detail,
            "ordinary trait cannot enter the service namespace"
        );
    }

    #[test]
    fn sorted_union_fast_paths_preserve_sorted_deduplicated_set() {
        let mut target = Vec::new();
        union(&mut target, &[]);
        assert!(target.is_empty());

        union(&mut target, &[5u32]);
        union(&mut target, &[2u32]);
        union(&mut target, &[5u32]);
        assert_eq!(target, vec![2, 5]);

        // Subset merge leaves the vector untouched.
        union(&mut target, &[5, 2]);
        assert_eq!(target, vec![2, 5]);

        // Unsorted superset merges and deduplicates cleanly.
        union(&mut target, &[7, 2, 4, 7]);
        assert_eq!(target, vec![2, 4, 5, 7]);
    }

    #[test]
    fn service_map_open_index_preserves_applied_override_and_first_wins() {
        let mut typed = TypedTrees::default();
        let reaches: Vec<ServiceReachId> = (1u32..=40u32)
            .map(|reach_index| {
                typed.service_reaches.intern(
                    symbols::SymbolHandle::from_parts(reach_index, 1),
                    &format!("Reach{reach_index}"),
                )
            })
            .collect();
        let mut bindings: Vec<(ServiceReachId, ServiceId)> = reaches
            .iter()
            .enumerate()
            .map(|(offset, &reach)| (reach, ServiceId::new(offset as u64 + 1).unwrap()))
            .collect();
        // Duplicate binding must preserve first-wins semantics.
        bindings.push((reaches[5], ServiceId::new(999).unwrap()));

        let context_one = MachineId::new(1).unwrap();
        let context_two = MachineId::new(2).unwrap();
        let mut applied: Vec<(MachineId, ServiceReachId, ServiceId)> = reaches
            .iter()
            .enumerate()
            .map(|(offset, &reach)| {
                (
                    context_two,
                    reach,
                    ServiceId::new(offset as u64 + 101).unwrap(),
                )
            })
            .collect();
        // Duplicate applied override must also preserve first-wins semantics.
        applied.push((context_two, reaches[5], ServiceId::new(888).unwrap()));

        let binding_slots = ServiceMap::build_binding_slots(&bindings);
        let applied_slots = ServiceMap::build_applied_slots(&applied);
        assert!(!binding_slots.is_empty());
        assert!(!applied_slots.is_empty());
        let map = ServiceMap {
            declarations: Vec::new(),
            bindings,
            binding_slots,
            applied,
            applied_slots,
        };

        for (offset, &reach) in reaches.iter().enumerate() {
            assert_eq!(
                map.service(context_one, reach).unwrap(),
                ServiceId::new(offset as u64 + 1).unwrap()
            );
            assert_eq!(
                map.service(context_two, reach).unwrap(),
                ServiceId::new(offset as u64 + 101).unwrap()
            );
        }
        assert!(map.service(context_one, ServiceReachId::NULL).is_err());
    }

    #[test]
    fn install_work_and_boundary_row_lookups_preserve_first_match() {
        let make_boundary = |raw: u64| semantic_vocabulary::BoundaryMachineId::new(raw).unwrap();
        let entries = vec![
            (make_boundary(9), 10),
            (make_boundary(3), 20),
            (make_boundary(7), 30),
            (make_boundary(3), 99),
            (make_boundary(1), 40),
            (make_boundary(5), 50),
        ];
        let install_work = InstallWorkIndex::new(entries.clone());
        assert!(!install_work.first_by_boundary.is_empty());
        for raw in 1u64..=12u64 {
            let boundary_id = make_boundary(raw);
            let expected = entries
                .iter()
                .find(|&&(id, _)| id == boundary_id)
                .map(|&(_, work_pos)| work_pos);
            assert_eq!(install_work.first_work_position(boundary_id), expected);
        }

        // Strictly sorted slice uses zero-allocation SortedDirect fast path.
        let sorted_rows: Vec<semantic_vocabulary::BoundaryMachineId> =
            (1u64..=12u64).map(make_boundary).collect();
        let sorted_lookup = BoundaryRowLookup::for_slice(&sorted_rows, 3, |&id| id);
        assert!(matches!(sorted_lookup, BoundaryRowLookup::SortedDirect));
        for raw in 1u64..=15u64 {
            let boundary_id = make_boundary(raw);
            let expected = sorted_rows.iter().position(|&id| id == boundary_id);
            assert_eq!(
                sorted_lookup.first_in_slice(&sorted_rows, boundary_id, |&id| id),
                expected
            );
        }

        // Unsorted slice with duplicates preserves exact first-match index.
        let unsorted_rows: Vec<semantic_vocabulary::BoundaryMachineId> =
            [8, 2, 10, 2, 5, 1, 9, 5, 4, 7]
                .into_iter()
                .map(make_boundary)
                .collect();
        let unsorted_lookup = BoundaryRowLookup::for_slice(&unsorted_rows, 4, |&id| id);
        assert!(matches!(
            unsorted_lookup,
            BoundaryRowLookup::FirstByBoundary(_)
        ));
        for raw in 1u64..=12u64 {
            let boundary_id = make_boundary(raw);
            let expected = unsorted_rows.iter().position(|&id| id == boundary_id);
            assert_eq!(
                unsorted_lookup.first_in_slice(&unsorted_rows, boundary_id, |&id| id),
                expected
            );
        }

        // Optional slice with None holes and duplicates preserves exact first-match slot.
        let optional_rows: Vec<Option<semantic_vocabulary::BoundaryMachineId>> = vec![
            None,
            Some(make_boundary(6)),
            None,
            Some(make_boundary(2)),
            Some(make_boundary(6)),
            Some(make_boundary(9)),
            None,
            Some(make_boundary(4)),
            Some(make_boundary(2)),
            Some(make_boundary(1)),
        ];
        let optional_lookup = BoundaryRowLookup::for_optional_slice(&optional_rows, 3, |&id| id);
        assert!(matches!(
            optional_lookup,
            BoundaryRowLookup::FirstByBoundary(_)
        ));
        for raw in 1u64..=10u64 {
            let boundary_id = make_boundary(raw);
            let expected = optional_rows
                .iter()
                .position(|slot| slot.is_some_and(|id| id == boundary_id));
            assert_eq!(
                optional_lookup.first_in_optional_slice(&optional_rows, boundary_id, |&id| id),
                expected
            );
        }
    }
}
