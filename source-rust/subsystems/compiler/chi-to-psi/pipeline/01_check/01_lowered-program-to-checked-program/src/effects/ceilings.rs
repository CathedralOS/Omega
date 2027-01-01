// Verifies that every call, tail jump, and privileged operation stays within its caller's published service reach, synchronous entry, suspension, blocking, and termination ceilings.

use semantic_vocabulary::{
    CallableContractId, InvocationPathSegment, InvocationSite, MachineId, ServiceId,
    TargetMachineCallable,
};
use std::borrow::Cow;
use terminal_check_tables::edges::Callee;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{
    BoundaryParameterKind, TerminalCallableEnvelope, TerminalCallableInvocation as Entry,
    TerminalMachine, TerminalModule,
};
use terminal_semantics::callable_envelopes::CallableOperationalView;
use terminal_semantics::callable_values::{
    CallableFormalInput, CallableInvocationSite, CallableParameter, CallableValuePossibilities,
    CallableValueProgram, CallableValueQuery, resolve_callable_value, terminal_callable_values,
};

use crate::refusal;

pub use terminal_check_tables::contracts::CeilingAxis as Axis;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Permission {
    Entry(Entry),
    MaySuspend,
    MayBlock,
    MayDiverge,
}

#[derive(Clone, Copy)]
enum EntriesRef<'a> {
    Invocations(&'a [Entry]),
    Services(&'a [ServiceId]),
}

impl<'a> EntriesRef<'a> {
    fn has_parameter(self) -> bool {
        match self {
            Self::Invocations(entries) => entries.iter().any(|entry| entry.parameter().is_some()),
            Self::Services(_) => false,
        }
    }

    fn contains_entry(self, target: &Entry) -> bool {
        match self {
            Self::Invocations(entries) => entries.binary_search(target).is_ok(),
            Self::Services(services) => match target {
                Entry::Service(service) => services.binary_search(service).is_ok(),
                Entry::Parameter(_) | Entry::ProjectedParameter { .. } => false,
            },
        }
    }
}

pub(crate) struct MachineIdLookup<'a>(Cow<'a, [MachineId]>);

impl<'a> MachineIdLookup<'a> {
    pub(crate) fn new(machines: &'a [MachineId]) -> Self {
        if machines.len() <= 1 || machines.is_sorted() {
            Self(Cow::Borrowed(machines))
        } else {
            let mut sorted = machines.to_vec();
            sorted.sort_unstable();
            Self(Cow::Owned(sorted))
        }
    }

    pub(crate) fn contains(&self, machine: MachineId) -> bool {
        self.0.binary_search(&machine).is_ok()
    }
}

#[derive(Clone, Copy)]
enum Envelope<'a> {
    Runtime(&'a TerminalCallableEnvelope),
    Generic(&'a terminal_check_tables::contracts::StaticCallableEnvelope),
    /// These source-only signatures are not encoded, sealed or executable.
    /// An unknown bound stays unknown when its other contract axes are known.
    Abstract(&'a terminal_check_tables::contracts::RequirementCeilings),
}
impl<'a> Envelope<'a> {
    fn reach(self) -> Option<&'a [ServiceId]> {
        match self {
            Self::Runtime(envelope) => Some(&envelope.service_reach),
            Self::Generic(envelope) => match &envelope.service_reach {
                terminal_check_tables::contracts::StaticServiceCeiling::Open => None,
                terminal_check_tables::contracts::StaticServiceCeiling::Closed(row) => Some(row),
            },
            Self::Abstract(envelope) => match &envelope.reaches {
                terminal_check_tables::contracts::Ceiling::Inferred => None,
                terminal_check_tables::contracts::Ceiling::Authored(row) => Some(row),
            },
        }
    }
    fn borrowed_entries(self) -> Option<EntriesRef<'a>> {
        match self {
            Self::Runtime(envelope) => Some(EntriesRef::Invocations(&envelope.invocations)),
            Self::Generic(envelope) => Some(EntriesRef::Invocations(&envelope.invocations)),
            Self::Abstract(envelope) if envelope.envelope.is_some() => Some(
                EntriesRef::Invocations(&envelope.envelope.as_ref()?.invocations),
            ),
            Self::Abstract(envelope) => match &envelope.invokes {
                terminal_check_tables::contracts::Ceiling::Inferred => None,
                terminal_check_tables::contracts::Ceiling::Authored(row) => {
                    Some(EntriesRef::Services(row))
                }
            },
        }
    }
    fn entries(self) -> Option<Vec<Entry>> {
        match self.borrowed_entries()? {
            EntriesRef::Invocations(entries) => Some(entries.to_vec()),
            EntriesRef::Services(services) => {
                Some(services.iter().copied().map(Entry::Service).collect())
            }
        }
    }
    fn suspension(self) -> Option<bool> {
        match self {
            Self::Runtime(envelope) => Some(envelope.suspends),
            Self::Generic(envelope) => Some(envelope.suspends),
            Self::Abstract(envelope) => envelope.suspension,
        }
    }
    fn blocking(self) -> Option<bool> {
        match self {
            Self::Runtime(envelope) => Some(envelope.blocks),
            Self::Generic(envelope) => Some(envelope.blocks),
            Self::Abstract(envelope) => envelope.blocking,
        }
    }
    fn termination(self) -> &'a terminal_psi::TerminalCallableTermination {
        match self {
            Self::Runtime(envelope) => &envelope.termination,
            Self::Generic(envelope) => &envelope.termination,
            Self::Abstract(envelope) => &envelope.termination,
        }
    }
    fn row(self, axis: Axis) -> Option<Vec<Permission>> {
        match axis {
            Axis::Reach => self.reach().map(|row| {
                row.iter()
                    .copied()
                    .map(Entry::Service)
                    .map(Permission::Entry)
                    .collect()
            }),
            Axis::Entries => self
                .entries()
                .map(|row| row.into_iter().map(Permission::Entry).collect()),
            Axis::Suspension => self.suspension().map(|allowed| {
                allowed
                    .then_some(Permission::MaySuspend)
                    .into_iter()
                    .collect()
            }),
            Axis::Blocking => self.blocking().map(|allowed| {
                allowed
                    .then_some(Permission::MayBlock)
                    .into_iter()
                    .collect()
            }),
            Axis::Termination => Some(
                matches!(
                    self.termination(),
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                )
                .then_some(Permission::MayDiverge)
                .into_iter()
                .collect(),
            ),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Contributor {
    Call(Callee),
    Operation(&'static str),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Excess {
    pub axis: Axis,
    pub machine: MachineId,
    pub at: Construct,
    pub contributor: Contributor,
    pub ceiling: Vec<Permission>, // Sorted permissions permitted by the caller on this axis.
    pub contributes: Vec<Permission>, // Sorted permissions contributed by the call or operation.
    pub outside: Vec<Permission>, // Non-empty subset of contributes absent from ceiling.
}

fn fault(
    site: impl Into<terminal_check_tables::RefusalSite>,
    detail: &str,
) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal::at(RefusalReason::ForeignIdentity, site.into(), detail)
}

/// One service catalog per checking pass. Static headers and runtime envelopes
/// use the same declaration and parent checks.
pub(crate) struct ServiceIndex<'module> {
    pub(crate) module: &'module TerminalModule,
    rows: std::cell::OnceCell<arena::FlatFnvMap<u64, &'module terminal_psi::ServiceDeclaration>>,
}

impl<'module> ServiceIndex<'module> {
    pub(crate) fn new(module: &'module TerminalModule) -> Self {
        Self {
            module,
            rows: Default::default(),
        }
    }

    pub(crate) fn get(
        &self,
        service: ServiceId,
    ) -> Option<&'module terminal_psi::ServiceDeclaration> {
        self.rows
            .get_or_init(|| {
                let declarations = &self.module.interfaces.services;
                let mut rows = arena::FlatFnvMap::with_capacity(declarations.len());
                for declaration in declarations.iter().rev() {
                    rows.insert(declaration.id.get(), declaration);
                }
                rows
            })
            .get(service.get())
            .copied()
    }
}

pub(crate) fn service_row(
    services: &ServiceIndex<'_>,
    site: impl Into<terminal_check_tables::RefusalSite>,
    row: &[ServiceId],
    parents: bool,
) -> Checked<()> {
    if row.is_empty() {
        return Ok(());
    }
    let site = site.into();
    if row.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(fault(
            site,
            "published service row is not strictly increasing",
        ));
    }
    for &service in row {
        let declaration = services
            .get(service)
            .ok_or_else(|| fault(site, "published row names an undeclared service"))?;
        if parents
            && declaration
                .parents
                .iter()
                .any(|parent| row.binary_search(parent).is_err())
        {
            return Err(fault(site, "service reach row omits a boundary parent"));
        }
    }
    Ok(())
}

fn services_match(envelope: &TerminalCallableEnvelope, expected: &[ServiceId]) -> bool {
    envelope
        .invocations
        .iter()
        .filter_map(|entry| match entry {
            Entry::Service(service) => Some(*service),
            Entry::Parameter(_) | Entry::ProjectedParameter { .. } => None,
        })
        .eq(expected.iter().copied())
}

fn machine_envelope<'a>(
    elaboration: &'a terminal_check_tables::program::Elaboration,
    machine: MachineId,
) -> Checked<Envelope<'a>> {
    let runtime = elaboration
        .module
        .execution
        .callables
        .machine_envelope(machine);
    if let Ok(position) = elaboration
        .check_form_envelopes
        .binary_search_by_key(&machine, |row| row.machine)
    {
        if runtime.is_some() {
            return Err(fault(machine, "check-form and runtime envelopes overlap"));
        }
        return Ok(Envelope::Runtime(
            &elaboration.check_form_envelopes[position].envelope,
        ));
    }
    if let Some(envelope) = runtime {
        return Ok(Envelope::Runtime(envelope));
    }
    if let Ok(position) = elaboration
        .generic_callable_declarations
        .binary_search_by_key(&machine, |row| row.machine)
    {
        return Ok(Envelope::Generic(
            &elaboration.generic_callable_declarations[position].envelope,
        ));
    }
    // validate_requirement_envelopes joins a retained requirement envelope
    // to this exact bodyless machine, even when its form takes callbacks.
    if let Some(bounds) = elaboration.requirement_ceilings.get(machine)
        && (bounds.envelope.is_some()
            || (!elaboration.requirements.is_empty()
                && elaboration.module.execution.callables.contracts.is_empty()
                && elaboration
                    .module
                    .execution
                    .callables
                    .descriptors
                    .is_empty()))
    {
        return Ok(Envelope::Abstract(bounds));
    }
    Err(fault(
        machine,
        "named machine has no exact complete operational envelope",
    ))
}

fn envelope_for<'a>(
    elaboration: &'a terminal_check_tables::program::Elaboration,
    caller: MachineId,
    inputs: crate::call_contracts::Inputs<'_>,
) -> Checked<Envelope<'a>> {
    let module = &elaboration.module;
    match inputs.callee {
        Callee::Declared(TargetMachineCallable::Machine(machine)) => {
            if let Some(required) = inputs.required_contract {
                module
                    .invocation_machine_contract(machine, Some(required))
                    .ok_or_else(|| fault(caller, "selected call has no exact public contract"))?;
                module
                    .execution
                    .callables
                    .declaration_envelope(required)
                    .map(Envelope::Runtime)
                    .ok_or_else(|| {
                        fault(
                            caller,
                            "selected public contract has no complete operational envelope",
                        )
                    })
            } else {
                machine_envelope(elaboration, machine)
            }
        }
        Callee::Declared(TargetMachineCallable::Boundary(boundary)) => {
            crate::boundary_envelope_or_generated(module, boundary)
                .map(Envelope::Runtime)
                .ok_or_else(|| {
                    fault(
                        caller,
                        "boundary invocation has no complete operational envelope",
                    )
                })
        }
        Callee::Selected { .. } => inputs
            .contract
            .and_then(|contract| module.execution.callables.contract(contract))
            .map(|contract| Envelope::Runtime(&contract.envelope))
            .ok_or_else(|| {
                fault(
                    caller,
                    "selected invocation has no complete operational envelope",
                )
            }),
    }
}

fn union<T: Ord>(into: &mut Vec<T>, values: impl IntoIterator<Item = T>) {
    into.extend(values);
    if into.len() > 1 {
        if !into.is_sorted() {
            into.sort_unstable();
        }
        into.dedup();
    }
}

#[derive(Default)]
struct Contributions {
    reach: Vec<ServiceId>, // Sorted, deduplicated services reached by the call or operation.
    entries: Vec<Entry>, // Sorted, deduplicated synchronous entries (services and parameter invokes).
    suspends: bool,
    blocks: bool,
    may_diverge: bool,
}

impl Contributions {
    fn operational_from(
        &mut self,
        envelope: Envelope<'_>,
        ceiling: Envelope<'_>,
    ) -> Result<(), &'static str> {
        if (envelope.suspension().is_none() && ceiling.suspension().is_some())
            || (envelope.blocking().is_none() && ceiling.blocking().is_some())
        {
            return Err(
                "abstract callable must declare a closed suspension, blocking, or progress signature",
            );
        }
        self.operational(envelope);
        Ok(())
    }

    fn operational(&mut self, envelope: Envelope<'_>) {
        // Unknown source bounds contribute no asserted boolean. The caller
        // cannot use one to justify a known bound in operational_from.
        if let Some(suspends) = envelope.suspension() {
            self.suspends |= suspends;
        }
        if let Some(blocks) = envelope.blocking() {
            self.blocks |= blocks;
        }
        match envelope.termination() {
            terminal_psi::TerminalCallableTermination::NotGuaranteed => self.may_diverge = true,
            // Progress premises are published on the callee's contract and
            // covered at each call by the membership analysis
            // (termination.md, "Opaque progress profiles").
            terminal_psi::TerminalCallableTermination::Terminates { .. } => {}
        }
    }
    fn row(&self, axis: Axis) -> Vec<Permission> {
        match axis {
            Axis::Reach => self
                .reach
                .iter()
                .copied()
                .map(Entry::Service)
                .map(Permission::Entry)
                .collect(),
            Axis::Entries => self
                .entries
                .iter()
                .cloned()
                .map(Permission::Entry)
                .collect(),
            Axis::Suspension => self
                .suspends
                .then_some(Permission::MaySuspend)
                .into_iter()
                .collect(),
            Axis::Blocking => self
                .blocks
                .then_some(Permission::MayBlock)
                .into_iter()
                .collect(),
            Axis::Termination => self
                .may_diverge
                .then_some(Permission::MayDiverge)
                .into_iter()
                .collect(),
        }
    }
}

struct Calls<'a> {
    module: &'a TerminalModule,
    type_index:
        &'a std::cell::OnceCell<terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>>,
    requirements: &'a MachineIdLookup<'a>,
    values: Option<&'a CallableValueProgram<'a>>,
    caller: &'a TerminalMachine,
    ceiling: Envelope<'a>,
    axes: &'a [Axis],
    at: Construct,
}
impl<'a> Calls<'a> {
    fn type_index(&self) -> &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a> {
        self.type_index.get_or_init(|| {
            terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                &self.module.types.structural_types,
            )
        })
    }
    fn operational(&self, envelope: Envelope<'_>, reached: &mut Contributions) -> Checked<()> {
        if self
            .axes
            .iter()
            .any(|axis| matches!(axis, Axis::Suspension | Axis::Blocking | Axis::Termination))
        {
            reached
                .operational_from(envelope, self.ceiling)
                .map_err(|reason| {
                    refusal(RefusalReason::Conflict, self.caller.id, self.at, reason)
                })?;
        }
        Ok(())
    }
    fn foreign(&self, detail: &'static str) -> terminal_check_tables::Refusal {
        refusal(
            RefusalReason::ForeignIdentity,
            self.caller.id,
            self.at,
            detail,
        )
    }
    fn exceeded(&self, axis: Axis, detail: &'static str) -> terminal_check_tables::Refusal {
        refusal(
            RefusalReason::ExceededCeiling(axis),
            self.caller.id,
            self.at,
            detail,
        )
    }
    fn unsupported(&self, detail: &'static str) -> terminal_check_tables::Refusal {
        refusal(RefusalReason::Unsupported, self.caller.id, self.at, detail)
    }
    fn contract(&self, id: CallableContractId) -> Checked<&terminal_psi::TerminalCallableContract> {
        self.module
            .execution
            .callables
            .contract(id)
            .ok_or_else(|| self.foreign("invoked callable lost its exact contract"))
    }
    fn resolve(&self, query: CallableValueQuery) -> Checked<CallableValuePossibilities> {
        let values = self.values.ok_or_else(|| {
            self.foreign("callable origins were not prepared for this invocation")
        })?;
        resolve_callable_value(values, query).map_err(|reason| self.foreign(reason))
    }
    fn formal(&self, input: &CallableFormalInput) -> Checked<Entry> {
        if input.machine != self.caller.id {
            return Err(
                self.foreign("invoked value retained another machine's unsubstituted formal")
            );
        }
        let (kind, position, path) = match &input.parameter {
            CallableParameter::Scalar(position) => {
                if self
                    .caller
                    .parameters
                    .get(*position)
                    .map(|formal| formal.scalar_type)
                    != Some(semantic_vocabulary::ScalarType::Callable(input.contract))
                {
                    return Err(
                        self.foreign("invoked scalar origin disagrees with its formal contract")
                    );
                }
                (BoundaryParameterKind::Scalar, *position, Vec::new())
            }
            CallableParameter::Structural { position, path } => {
                let formal = self
                    .caller
                    .structural_parameters
                    .get(*position)
                    .ok_or_else(|| {
                        self.foreign("invoked structural origin names no actual formal")
                    })?;
                let path = terminal_semantics::callable_envelopes::named_invocation_path(
                    self.module,
                    formal.structural_type,
                    path,
                )
                .ok_or_else(|| self.foreign("invoked field has no published storage path"))?;
                let (contract, _) = self.structural_callable(formal.structural_type, &path)?;
                if contract != input.contract {
                    return Err(self.foreign("invoked field differs from the formal callable type"));
                }
                (BoundaryParameterKind::Structural, *position, path)
            }
        };
        let authored = self
            .caller
            .parameter_order
            .iter()
            .enumerate()
            .filter(|(_, candidate)| **candidate == kind)
            .nth(position)
            .map(|(position, _)| position)
            .ok_or_else(|| self.foreign("invoked formal has no authored parameter coordinate"))?;
        let parameter = u32::try_from(authored)
            .map_err(|_| self.foreign("invoked formal coordinate is too large"))?;
        Ok(if path.is_empty() {
            Entry::Parameter(parameter)
        } else {
            Entry::ProjectedParameter { parameter, path }
        })
    }
    /// Contribute the operational and reach demands of a runtime callable value
    /// using its resolved selections' published envelopes, falling back to the
    /// governing callable contract for unknown formal inputs or unresolved
    /// alternatives (`wiki/spec/language/effects.md#known-dynamic-selections`).
    fn resolved_callable(
        &self,
        elaboration: &terminal_check_tables::program::Elaboration,
        query: CallableValueQuery,
        parameter: &mut impl FnMut(
            u32,
            &[InvocationPathSegment],
            bool,
            &mut Contributions,
        ) -> Checked<()>,
        reached: &mut Contributions,
    ) -> Checked<()> {
        let values = self.resolve(query)?;
        if values.descriptors.is_empty()
            && values.inputs.is_empty()
            && values.unresolved_ceilings.is_empty()
        {
            return Err(self.foreign("invoked callable has no value origin or explicit ceiling"));
        }
        for descriptor_id in &values.descriptors {
            let descriptor = self
                .module
                .execution
                .callables
                .descriptor(*descriptor_id)
                .ok_or_else(|| {
                    self.foreign("invoked value names no exact constructed descriptor")
                })?;
            if self.module.machine(descriptor.machine).is_none() {
                return Err(self.foreign("invoked descriptor has no selected machine"));
            }
            let target_envelope = machine_envelope(elaboration, descriptor.machine)?;
            if let Some(reach) = target_envelope.reach() {
                union(&mut reached.reach, reach.iter().copied());
            } else if self.ceiling.reach().is_some() {
                return Err(self.exceeded(
                    Axis::Reach,
                    "open abstract service reach cannot establish a finite caller reach limit",
                ));
            }
            let checked_callee_body = !self.requirements.contains(descriptor.machine);
            match target_envelope.borrowed_entries() {
                Some(EntriesRef::Invocations(entries)) => {
                    for entry in entries {
                        match entry {
                            Entry::Service(service) => {
                                union(&mut reached.entries, [Entry::Service(*service)]);
                            }
                            Entry::Parameter(position) => {
                                parameter(*position, &[], checked_callee_body, reached)?
                            }
                            Entry::ProjectedParameter {
                                parameter: position,
                                path,
                            } => parameter(*position, path, checked_callee_body, reached)?,
                        }
                    }
                }
                Some(EntriesRef::Services(services)) => {
                    union(
                        &mut reached.entries,
                        services.iter().copied().map(Entry::Service),
                    );
                }
                None if self.ceiling.borrowed_entries().is_some() => {
                    return Err(self.exceeded(
                        Axis::Entries,
                        "open abstract call reach limit cannot establish a finite caller reach limit",
                    ));
                }
                None => {}
            }
            self.operational(target_envelope, reached)?;
        }
        for input in &values.inputs {
            union(&mut reached.entries, [self.formal(input)?]);
            let envelope = &self.contract(input.contract)?.envelope;
            self.operational(Envelope::Runtime(envelope), reached)?;
            union(&mut reached.reach, envelope.service_reach.iter().copied());
            for entry in &envelope.invocations {
                match entry {
                    Entry::Service(service) => {
                        union(&mut reached.entries, [Entry::Service(*service)]);
                    }
                    Entry::Parameter(position) => parameter(*position, &[], false, reached)?,
                    Entry::ProjectedParameter {
                        parameter: position,
                        path,
                    } => parameter(*position, path, false, reached)?,
                }
            }
        }
        for ceiling in &values.unresolved_ceilings {
            let envelope = &self.contract(*ceiling)?.envelope;
            self.operational(Envelope::Runtime(envelope), reached)?;
            union(&mut reached.reach, envelope.service_reach.iter().copied());
            for entry in &envelope.invocations {
                match entry {
                    Entry::Service(service) => {
                        union(&mut reached.entries, [Entry::Service(*service)]);
                    }
                    Entry::Parameter(position) => parameter(*position, &[], false, reached)?,
                    Entry::ProjectedParameter {
                        parameter: position,
                        path,
                    } => parameter(*position, path, false, reached)?,
                }
            }
        }
        Ok(())
    }
    fn structural_callable(
        &self,
        root: semantic_vocabulary::StructuralTypeId,
        path: &[InvocationPathSegment],
    ) -> Checked<(
        CallableContractId,
        Vec<terminal_semantics::descriptor_lifetimes::DescriptorPathSegment>,
    )> {
        if path.is_empty() {
            if let Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(
                semantic_vocabulary::ScalarType::Callable(contract),
            )) = self.module.structural_type(root).map(|decl| &decl.shape)
            {
                return Ok((*contract, Vec::new()));
            }
            return Err(
                self.foreign("invokes names a structural parameter without a callable field")
            );
        }
        terminal_semantics::callable_envelopes::projected_callable(self.module, root, path)
            .ok_or_else(|| {
                self.foreign("invokes names no callable at this structural parameter path")
            })
    }
    fn parameter_query(
        &self,
        position: u32,
        path: &[InvocationPathSegment],
        site: InvocationSite,
        call: &crate::call_contracts::Invocation<'_>,
    ) -> Checked<(CallableContractId, CallableValueQuery)> {
        let position = usize::try_from(position)
            .map_err(|_| self.foreign("invokes parameter coordinate is too large"))?;
        let order = call.contract.parameter_order;
        let kind = *order
            .get(position)
            .ok_or_else(|| self.foreign("invokes parameter escapes the public signature"))?;
        let lane = order[..position]
            .iter()
            .filter(|candidate| **candidate == kind)
            .count();
        Ok(match kind {
            BoundaryParameterKind::Scalar if !path.is_empty() => {
                return Err(self.foreign("a scalar callable has no field path"));
            }
            BoundaryParameterKind::Scalar => {
                let Some(semantic_vocabulary::ScalarType::Callable(contract)) =
                    call.contract.scalar_parameters.scalar_type(lane)
                else {
                    return Err(self.foreign("invokes parameter names a non-callable actual"));
                };
                let actual = *call.inputs.arguments.get(lane).ok_or_else(|| {
                    self.foreign("invoked parameter lost its exact scalar actual")
                })?;
                (
                    contract,
                    CallableValueQuery::Scalar {
                        machine: self.caller.id,
                        value: actual,
                        contract,
                    },
                )
            }
            BoundaryParameterKind::Structural => {
                let formal = call
                    .contract
                    .structural_parameters
                    .get(lane)
                    .ok_or_else(|| {
                        self.foreign("invoked parameter lost its exact structural formal")
                    })?;
                let (contract, suffix) = self.structural_callable(formal.structural_type, path)?;
                let values = self
                    .values
                    .ok_or_else(|| self.foreign("structural callable origins were not prepared"))?;
                let body = values
                    .body(self.caller.id)
                    .map_err(|reason| self.foreign(reason))?;
                let key = match site {
                    InvocationSite::Cleanup {
                        edge,
                        action_ordinal,
                    } => CallableInvocationSite::CleanupAction {
                        edge,
                        action_ordinal,
                    },
                    other @ InvocationSite::Operation(_)
                    | other @ InvocationSite::ExternalCompletion(_)
                    | other @ InvocationSite::InvokeNoNormal(_) => {
                        CallableInvocationSite::Invocation(other)
                    }
                };
                let invocation = body
                    .invocation(key)
                    .map_err(|reason| self.foreign(reason))?;
                let actual_matches = invocation.structural_actual_types.get(lane).is_some_and(
                    |&(actual_type, actual_access)| {
                        (actual_type == formal.structural_type
                            && terminal_psi::structural_access_covers(actual_access, formal.access))
                            || terminal_semantics::descriptor_reborrow_matches(
                                self.type_index(),
                                actual_type,
                                actual_access,
                                Some(actual_access),
                                formal.structural_type,
                                formal.access,
                            )
                    },
                );
                if invocation.scalar_arguments != call.inputs.arguments || !actual_matches {
                    return Err(self.foreign(
                        "structural callable actual differs from its retained invocation",
                    ));
                }
                let mut location = invocation
                    .structural_arguments
                    .get(lane)
                    .ok_or_else(|| {
                        self.foreign("invoked structural parameter lost its actual location")
                    })?
                    .clone();
                location.path.extend(suffix);
                (
                    contract,
                    CallableValueQuery::Storage {
                        machine: self.caller.id,
                        position: invocation.position,
                        location,
                        contract,
                    },
                )
            }
        })
    }

    fn parameter(
        &self,
        elaboration: &terminal_check_tables::program::Elaboration,
        position: u32,
        path: &[InvocationPathSegment],
        site: InvocationSite,
        call: &crate::call_contracts::Invocation<'_>,
        checked_callee_body: bool,
        reached: &mut Contributions,
    ) -> Checked<()> {
        let (contract, query) = self.parameter_query(position, path, site, call)?;
        self.invoke_value(elaboration, contract, query, checked_callee_body, reached)
    }

    fn tail_parameter_query(
        &self,
        position: u32,
        path: &[InvocationPathSegment],
        call: &crate::call_contracts::TailCall<'_>,
    ) -> Checked<(CallableContractId, CallableValueQuery)> {
        let position = usize::try_from(position)
            .map_err(|_| self.foreign("tail invokes coordinate is too large"))?;
        let order = &call.callee.parameter_order;
        let kind = *order
            .get(position)
            .ok_or_else(|| self.foreign("tail invokes escapes its callable signature"))?;
        let lane = order[..position]
            .iter()
            .filter(|candidate| **candidate == kind)
            .count();
        Ok(match kind {
            BoundaryParameterKind::Scalar if !path.is_empty() => {
                return Err(self.foreign("a scalar callable has no field path"));
            }
            BoundaryParameterKind::Scalar => {
                let Some(semantic_vocabulary::ScalarType::Callable(contract)) = call
                    .callee
                    .parameters
                    .get(lane)
                    .map(|formal| formal.scalar_type)
                else {
                    return Err(self.foreign("tail invokes names a non-callable formal"));
                };
                let value = *call
                    .arguments
                    .get(lane)
                    .ok_or_else(|| self.foreign("tail invokes lost its actual value"))?;
                (
                    contract,
                    CallableValueQuery::Scalar {
                        machine: self.caller.id,
                        value,
                        contract,
                    },
                )
            }
            BoundaryParameterKind::Structural => {
                let formal = call
                    .callee
                    .structural_parameters
                    .get(lane)
                    .ok_or_else(|| self.foreign("tail invokes lost its structural formal"))?;
                let (contract, suffix) = self.structural_callable(formal.structural_type, path)?;
                let actual = call
                    .structural_arguments
                    .get(lane)
                    .ok_or_else(|| self.foreign("tail invokes lost its structural actual"))?;
                let root = self
                    .caller
                    .structural_place_type(actual.place)
                    .ok_or_else(|| {
                        self.foreign("tail callable actual has no source declaration")
                    })?;
                let type_index = self.type_index();
                let projected =
                    terminal_semantics::runtime_structural_path_tip(type_index, root, &actual.path)
                        .ok_or_else(|| {
                            self.foreign("tail callable actual has no exact structural type")
                        })?;
                if projected.id != formal.structural_type
                    || !terminal_psi::structural_access_covers(actual.access, formal.access)
                {
                    return Err(self.foreign("tail callable actual differs from its formal"));
                }
                let mut location = type_index
                    .descriptor_location(actual.place, root, &actual.path, None)
                    .ok_or_else(|| {
                        self.foreign("tail callable actual has no exact descriptor coordinate")
                    })?;
                location.path.extend(suffix);
                let position = (
                    call.block.id,
                    u32::try_from(call.block.operations.len())
                        .map_err(|_| self.foreign("tail callable storage cut is too large"))?,
                );
                (
                    contract,
                    CallableValueQuery::Storage {
                        machine: self.caller.id,
                        position,
                        location,
                        contract,
                    },
                )
            }
        })
    }

    fn tail_parameter(
        &self,
        elaboration: &terminal_check_tables::program::Elaboration,
        position: u32,
        path: &[InvocationPathSegment],
        call: &crate::call_contracts::TailCall<'_>,
        checked_callee_body: bool,
        reached: &mut Contributions,
    ) -> Checked<()> {
        let (contract, query) = self.tail_parameter_query(position, path, call)?;
        self.invoke_value(elaboration, contract, query, checked_callee_body, reached)
    }

    fn invoke_value(
        &self,
        elaboration: &terminal_check_tables::program::Elaboration,
        _contract: CallableContractId,
        query: CallableValueQuery,
        checked_callee_body: bool,
        reached: &mut Contributions,
    ) -> Checked<()> {
        self.resolved_callable(
            elaboration,
            query,
            &mut |_, _, _, _| {
                if checked_callee_body {
                    Ok(())
                } else {
                    Err(self.unsupported(
                        "nested callable invocation needs its exact invocation actual mapping",
                    ))
                }
            },
            reached,
        )
    }
}

fn validate_check_form_envelopes(
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Checked<()> {
    let rows = &elaboration.check_form_envelopes;
    let Some(first) = rows.first() else {
        return Ok(());
    };
    if rows
        .windows(2)
        .any(|pair| pair[0].machine >= pair[1].machine)
    {
        return Err(fault(
            first.machine,
            "check-form envelopes repeat or disorder a machine identity",
        ));
    }
    let mut undeclared = elaboration
        .undeclared
        .iter()
        .map(|(machine, _)| *machine)
        .collect::<Vec<_>>();
    if undeclared.len() > 1 && !undeclared.is_sorted() {
        undeclared.sort_unstable();
    }
    let requirements = MachineIdLookup::new(&elaboration.requirements);
    let module = &elaboration.module;
    for row in rows {
        let machine = module
            .machine(row.machine)
            .ok_or_else(|| fault(row.machine, "check-form envelope names an unknown machine"))?;
        if machine.declaration.is_some()
            || module
                .execution
                .callables
                .machine_envelope(row.machine)
                .is_some()
        {
            return Err(fault(
                row.machine,
                "check-form envelope overlaps a named runtime declaration",
            ));
        }
        if undeclared.binary_search(&row.machine).is_err() {
            return Err(fault(
                row.machine,
                "check-form envelope has no explicitly undeclared source frame",
            ));
        }
        if requirements.contains(row.machine) || machine.blocks.is_empty() {
            return Err(fault(
                row.machine,
                "check-form envelope names a bodyless requirement",
            ));
        }
        terminal_semantics::callable_envelopes::validate_callable_envelope(
            module,
            &row.envelope,
            &machine.parameter_order,
            &machine.parameters,
            &machine.structural_parameters,
        )
        .map_err(|reason| fault(row.machine, reason))?;
        if row.envelope.service_reach != machine.published_service_ceiling
            || !services_match(&row.envelope, &machine.published_synchronous_entries)
            || row.envelope.suspends != machine.published_may_suspend
            || row.envelope.blocks != machine.published_may_block
        {
            return Err(fault(
                row.machine,
                "check-form envelope differs from its complete published projections",
            ));
        }
    }
    Ok(())
}

fn validate_requirement_envelopes(
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Checked<()> {
    use terminal_check_tables::contracts::{Ceiling, StaticServiceCeiling};
    if elaboration.requirement_ceilings.is_empty() && elaboration.requirements.is_empty() {
        return Ok(());
    }
    let module = &elaboration.module;
    let mut requirements = elaboration.requirements.clone();
    if requirements.len() > 1 && !requirements.is_sorted() {
        requirements.sort_unstable();
    }
    let declarations = crate::static_contracts::requirement_declarations(elaboration)?;
    for (id, row) in elaboration.requirement_ceilings.iter() {
        let declaration = declarations.get(id).and_then(|source| *source);
        let Some(envelope) = &row.envelope else {
            if declaration.is_some() {
                return Err(fault(
                    id,
                    "abstract requirement lost its declared operational row",
                ));
            }
            continue;
        };
        let declaration = declaration.ok_or_else(|| {
            fault(
                id,
                "abstract requirement has no complete source declaration",
            )
        })?;
        if envelope != &declaration.envelope
            || row.suspension != Some(envelope.suspends)
            || row.blocking != Some(envelope.blocks)
            || row.termination != envelope.termination
        {
            return Err(fault(
                id,
                "abstract envelope differs from its complete source declaration",
            ));
        }
        let machine = module
            .machine(id)
            .ok_or_else(|| fault(id, "abstract envelope names no exact machine"))?;
        if requirements.binary_search(&id).is_err()
            || !machine.blocks.is_empty()
            || machine.declaration.is_some()
            || module.execution.callables.machine_envelope(id).is_some()
        {
            return Err(fault(
                id,
                "abstract envelope does not belong to a bodyless requirement",
            ));
        }
        let reach = match (&row.reaches, &envelope.service_reach) {
            (Ceiling::Inferred, StaticServiceCeiling::Open) => None,
            (Ceiling::Authored(expected), StaticServiceCeiling::Closed(actual))
                if expected == actual =>
            {
                Some(actual.as_slice())
            }
            _ => {
                return Err(fault(
                    id,
                    "abstract envelope changes its declared service ceiling",
                ));
            }
        };
        let entries = envelope
            .invocations
            .iter()
            .filter_map(|entry| match entry {
                Entry::Service(service) => Some(*service),
                Entry::Parameter(_) | Entry::ProjectedParameter { .. } => None,
            })
            .collect::<Vec<_>>();
        if !matches!(&row.invokes, Ceiling::Authored(expected) if expected == &entries)
            || reach.is_some_and(|reach| reach != machine.published_service_ceiling)
            || entries != machine.published_synchronous_entries
            || envelope.suspends != machine.published_may_suspend
            || envelope.blocks != machine.published_may_block
            || (machine.contract.termination == semantic_vocabulary::Termination::Terminates)
                != matches!(
                    envelope.termination,
                    terminal_psi::TerminalCallableTermination::Terminates { .. }
                )
        {
            return Err(fault(
                id,
                "abstract envelope differs from its exact published header",
            ));
        }
        terminal_semantics::callable_envelopes::validate_callable_bounds(
            module,
            reach,
            CallableOperationalView {
                invocations: &envelope.invocations,
                suspends: envelope.suspends,
                blocks: envelope.blocks,
                termination: &envelope.termination,
            },
            &machine.parameter_order,
            &machine.parameters,
            &machine.structural_parameters,
        )
        .map_err(|reason| fault(id, reason))?;
    }
    Ok(())
}

pub(crate) fn judge(
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Checked<Vec<Excess>> {
    judge_axes(elaboration, &Axis::ALL)
}

/// A logical refinement proves the declared service and entry rows without
/// claiming executable acceptance. Its caller still owes operational refinement
/// at descriptor admission, where every axis is checked independently.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn judge_declared_rows(
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Checked<Vec<Excess>> {
    judge_axes(elaboration, &[Axis::Reach, Axis::Entries])
}

fn judge_axes(
    elaboration: &terminal_check_tables::program::Elaboration,
    axes: &[Axis],
) -> Checked<Vec<Excess>> {
    let module = &elaboration.module;
    let service_declarations = ServiceIndex::new(module);
    let tables = &elaboration.tables;
    if elaboration
        .installation_bound_refinement
        .is_some_and(|root| module.entry != Some(TargetMachineCallable::Machine(root)))
    {
        return Err(fault(
            elaboration
                .installation_bound_refinement
                .expect("present refinement root"),
            "installation reach refinement does not name its proof root",
        ));
    }
    validate_check_form_envelopes(elaboration)?;
    validate_requirement_envelopes(elaboration)?;
    let Some(first) = module.machines.first().map(|machine| machine.id) else {
        return Ok(Vec::new());
    };
    terminal_semantics::callable_envelopes::validate_callable_envelope_catalog(module)
        .map_err(|reason| fault(first, reason))?;
    if let Err((descriptor_id, machine, reason)) =
        terminal_semantics::callable_envelopes::check_callable_descriptor_refinements(module)
    {
        let (site_machine, at) = module
            .machines
            .iter()
            .find_map(|candidate| {
                candidate.operations().find_map(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::SelectMachine { descriptor }
                            if descriptor == descriptor_id
                    )
                    .then_some((candidate.id, Construct::Operation(operation.id)))
                })
            })
            .unwrap_or((machine, Construct::Machine));
        return Err(refusal(RefusalReason::Conflict, site_machine, at, reason));
    }
    for requirement in &elaboration.requirements {
        if elaboration.requirement_ceilings.get(*requirement).is_none()
            || module.machine(*requirement).is_none()
        {
            return Err(fault(
                first,
                "abstract requirement lost its exact source ceiling row",
            ));
        }
    }
    if elaboration.requirements.is_empty() && !elaboration.requirement_ceilings.is_empty() {
        return Err(fault(
            first,
            "concrete module contains abstract signature ceiling rows",
        ));
    }
    if !elaboration.requirements.is_empty()
        && (elaboration.requirement_ceilings.len() != module.machines.len()
            || elaboration
                .requirement_ceilings
                .keys()
                .any(|id| module.machine(id).is_none()))
    {
        return Err(fault(
            first,
            "abstract signature ceiling rows do not cover the exact named namespace",
        ));
    }
    let mut found = Vec::new();
    for machine in &module.machines {
        let envelope = machine_envelope(elaboration, machine.id)?;
        for operation in machine.operations() {
            let mut required =
                terminal_semantics::storage::native_borrows::required_services(module, operation)
                    .map_err(|detail| fault(machine.id, &detail))?;
            if let Some(terminal_psi::ExternalReach::InstructionService(Some(service))) =
                operation.kind.external_reach()
                && machine
                    .published_service_ceiling
                    .binary_search(&service)
                    .is_err()
            {
                let declaration = module.service(service).ok_or_else(|| {
                    fault(machine.id, "external instruction names an unknown service")
                })?;
                required.push(service);
                required.extend_from_slice(&declaration.parents);
                if required.len() > 1 {
                    if !required.is_sorted() {
                        required.sort_unstable();
                    }
                    required.dedup();
                }
            }
            if required
                .iter()
                .all(|id| machine.published_service_ceiling.binary_search(id).is_ok())
            {
                continue;
            }
            // Inference must publish every service used. An authored restriction
            // instead places an obligation on the operation that uses the service.
            if machine.declared_service_reach.is_none()
                || envelope.reach() != Some(machine.published_service_ceiling.as_slice())
            {
                return Err(fault(
                    machine.id,
                    "operation is outside its published service projection",
                ));
            }
            let name =
                terminal_semantics::storage::native_borrows::required_authority(module, operation)
                    .map_err(|detail| fault(machine.id, detail))?
                    .map_or("external instruction", |(name, _)| name);
            contain(
                envelope,
                &Contributions {
                    reach: required,
                    ..Contributions::default()
                },
                machine.id,
                Contributor::Operation(name),
                Construct::Operation(operation.id),
                &mut found,
                &[Axis::Reach],
            );
        }
        for block in &machine.blocks {
            if let terminal_psi::Terminator::PrivilegeExit {
                machine_control,
                interrupt_control,
                ..
            } = block.terminator
            {
                for service in [machine_control, interrupt_control] {
                    if machine
                        .published_service_ceiling
                        .binary_search(&service)
                        .is_err()
                    {
                        return Err(fault(
                            machine.id,
                            "privilege exit exceeds its published service ceiling",
                        ));
                    }
                }
            }
        }
        if let Some(reach) = envelope.reach() {
            service_row(&service_declarations, machine.id, reach, true)?;
        }
        if let Envelope::Runtime(envelope) = envelope {
            service_row(
                &service_declarations,
                machine.id,
                &machine.published_synchronous_entries,
                false,
            )?;
            if envelope.service_reach != machine.published_service_ceiling
                || !services_match(envelope, &machine.published_synchronous_entries)
            {
                return Err(fault(
                    machine.id,
                    "named envelope differs from its published service projections",
                ));
            }
            if let Some(reach) = &machine.declared_service_reach {
                service_row(&service_declarations, machine.id, reach, true)?;
                if *reach != envelope.service_reach {
                    return Err(fault(
                        machine.id,
                        "written service ceiling is not the published row",
                    ));
                }
            }
        } else if let Some(entries) = envelope.borrowed_entries() {
            match entries {
                EntriesRef::Services(services) => {
                    service_row(&service_declarations, machine.id, services, false)?;
                }
                EntriesRef::Invocations(entries) => {
                    let services: Vec<_> = entries
                        .iter()
                        .filter_map(|entry| match entry {
                            Entry::Service(service) => Some(*service),
                            Entry::Parameter(_) | Entry::ProjectedParameter { .. } => None,
                        })
                        .collect();
                    service_row(&service_declarations, machine.id, &services, false)?;
                }
            }
        }
    }
    for boundary in &module.interfaces.boundary_machines {
        let envelope =
            crate::boundary_envelope_or_generated(module, boundary.id).ok_or_else(|| {
                fault(
                    first,
                    "internal compiler error: boundary is missing a complete effect signature",
                )
            })?;
        service_row(&service_declarations, first, &envelope.service_reach, true)?;
        service_row(
            &service_declarations,
            first,
            &boundary.published_synchronous_entries,
            false,
        )?;
        if envelope.service_reach != boundary.published_service_ceiling
            || !services_match(envelope, &boundary.published_synchronous_entries)
        {
            return Err(fault(
                first,
                "boundary envelope differs from its published service projections",
            ));
        }
        service_row(
            &service_declarations,
            first,
            &boundary.fixed_service_reach,
            true,
        )?;
        if boundary
            .fixed_service_reach
            .iter()
            .any(|service| envelope.service_reach.binary_search(service).is_err())
        {
            return Err(fault(
                first,
                "boundary fixed reach is outside its published ceiling",
            ));
        }
    }
    for contract in &module.execution.callables.contracts {
        service_row(
            &service_declarations,
            first,
            &contract.envelope.service_reach,
            true,
        )?;
    }
    for row in &module.execution.callables.declaration_envelopes {
        service_row(
            &service_declarations,
            first,
            &row.envelope.service_reach,
            true,
        )?;
    }
    if let Some(TargetMachineCallable::Machine(entry)) = module.entry
        && let Envelope::Runtime(envelope) = machine_envelope(elaboration, entry)?
    {
        // An unresolved installation row is bounded by its requirement, not
        // an unconditional contribution to this root's concrete services.
        let root_ceiling = if module
            .interfaces
            .root_service_reach
            .installation_dependencies
            .is_empty()
        {
            Cow::Borrowed(module.interfaces.root_service_reach.concrete.as_slice())
        } else {
            let mut ceiling = module.interfaces.root_service_reach.concrete.clone();
            for dependency in &module
                .interfaces
                .root_service_reach
                .installation_dependencies
            {
                ceiling.extend(dependency.upper_bound.iter().copied());
            }
            if ceiling.len() > 1 {
                if !ceiling.is_sorted() {
                    ceiling.sort_unstable();
                }
                ceiling.dedup();
            }
            Cow::Owned(ceiling)
        };
        if envelope.service_reach.as_slice() != root_ceiling.as_ref() {
            return Err(fault(
                entry,
                "root service reach is not the entry's published row",
            ));
        }
    }
    // Ordinary service-only calls need no storage/version reconstruction.
    // Code-value queries stay symbolic, preserving each formal's identity.
    let needs_values = tables.machines.values().any(|machine| {
        machine
            .invocations
            .values()
            .any(|call| matches!(call.callee, Callee::Selected { .. }))
    }) || elaboration.requirement_ceilings.values().any(|row| {
        row.envelope.as_ref().is_some_and(|envelope| {
            envelope
                .invocations
                .iter()
                .any(|entry| entry.parameter().is_some())
        })
    }) || elaboration.check_form_envelopes.iter().any(|row| {
        row.envelope
            .invocations
            .iter()
            .any(|entry| entry.parameter().is_some())
    }) || module
        .execution
        .callables
        .machine_envelopes
        .iter()
        .flatten()
        .any(|row| {
            row.envelope
                .invocations
                .iter()
                .any(|entry| entry.parameter().is_some())
        })
        || module
            .execution
            .callables
            .boundary_envelopes
            .iter()
            .flatten()
            .any(|row| {
                row.envelope
                    .invocations
                    .iter()
                    .any(|entry| entry.parameter().is_some())
            });
    let needs_values = needs_values
        || module
            .execution
            .callables
            .declaration_envelopes
            .iter()
            .any(|row| {
                row.envelope
                    .invocations
                    .iter()
                    .any(|entry| entry.parameter().is_some())
            });
    let values = needs_values
        .then(|| terminal_callable_values(module))
        .transpose()
        .map_err(|reason| fault(first, &reason))?;
    let type_index = std::cell::OnceCell::new();
    let requirements = MachineIdLookup::new(&elaboration.requirements);
    for caller in &module.machines {
        let rows = tables
            .machines
            .get(caller.id)
            .ok_or_else(|| fault(caller.id, "machine has no check tables"))?;
        let ceiling = machine_envelope(elaboration, caller.id)?;
        let sites = crate::call_contracts::MachineCalls::new(caller, rows)?;
        for (_, row) in rows.invocations.iter() {
            let at = match row.site {
                InvocationSite::Operation(operation) => Construct::Operation(operation),
                InvocationSite::ExternalCompletion(edge)
                | InvocationSite::InvokeNoNormal(edge)
                | InvocationSite::Cleanup { edge, .. } => Construct::Edge(edge),
            };
            let call = sites.invocation(module, caller, rows, row)?;
            let envelope = envelope_for(elaboration, caller.id, call.inputs)?;
            let context = Calls {
                module,
                type_index: &type_index,
                requirements: &requirements,
                values: values.as_ref(),
                caller,
                ceiling,
                axes,
                at,
            };
            if let Callee::Selected { callable } = call.inputs.callee {
                let contract = call.inputs.contract.ok_or_else(|| {
                    context.foreign("selected invocation lost its exact contract")
                })?;
                let mut reached = Contributions::default();
                context.resolved_callable(
                    elaboration,
                    CallableValueQuery::Scalar {
                        machine: caller.id,
                        value: callable,
                        contract,
                    },
                    &mut |position, path, checked_callee_body, reached| {
                        context.parameter(
                            elaboration,
                            position,
                            path,
                            row.site,
                            &call,
                            checked_callee_body,
                            reached,
                        )
                    },
                    &mut reached,
                )?;
                contain(
                    ceiling,
                    &reached,
                    caller.id,
                    Contributor::Call(call.inputs.callee),
                    at,
                    &mut found,
                    axes,
                );
                continue;
            }
            let applied =
                crate::static_reach::call_reach(elaboration, caller.id, row.site, call.inputs)?;
            let checked_callee_body = call.inputs.required_contract.is_none()
                && matches!(
                    call.inputs.callee,
                    Callee::Declared(TargetMachineCallable::Machine(callee))
                        if !requirements.contains(callee)
                );
            contribution(
                elaboration,
                &context,
                envelope,
                applied,
                &mut |position, path, reached| {
                    context.parameter(
                        elaboration,
                        position,
                        path,
                        row.site,
                        &call,
                        checked_callee_body,
                        reached,
                    )
                },
                (call.inputs.callee, call.inputs.required_contract),
                &mut found,
            )?;
        }
        let tails = crate::call_contracts::TailCallSites::new(caller);
        for formation in &caller.call_formations {
            if let (terminal_psi::CallSite::Edge(edge), Some(callee)) =
                (formation.site, formation.tail_callee)
            {
                tail_contribution(
                    elaboration,
                    Calls {
                        module,
                        type_index: &type_index,
                        requirements: &requirements,
                        values: values.as_ref(),
                        caller,
                        ceiling,
                        axes,
                        at: Construct::Edge(edge),
                    },
                    &tails,
                    callee,
                    edge,
                    &mut found,
                )?;
            }
        }
    }
    Ok(found)
}

fn axis_contained(ceiling: Envelope<'_>, reached: &Contributions, axis: Axis) -> bool {
    match axis {
        Axis::Reach => {
            if let Some(ceiling_reach) = ceiling.reach() {
                reached
                    .reach
                    .iter()
                    .all(|service| ceiling_reach.binary_search(service).is_ok())
            } else {
                true
            }
        }
        Axis::Entries => {
            if let Some(ceiling_entries) = ceiling.borrowed_entries() {
                reached
                    .entries
                    .iter()
                    .all(|entry| ceiling_entries.contains_entry(entry))
            } else {
                true
            }
        }
        Axis::Suspension => !reached.suspends || ceiling.suspension() != Some(false),
        Axis::Blocking => !reached.blocks || ceiling.blocking() != Some(false),
        Axis::Termination => {
            !reached.may_diverge
                || matches!(
                    ceiling.termination(),
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                )
        }
    }
}

fn contain(
    ceiling: Envelope<'_>,
    reached: &Contributions,
    machine: MachineId,
    contributor: Contributor,
    at: Construct,
    found: &mut Vec<Excess>,
    axes: &[Axis],
) {
    for &axis in axes {
        if axis_contained(ceiling, reached, axis) {
            continue;
        }
        let Some(ceiling) = ceiling.row(axis) else {
            continue;
        };
        let contributes = reached.row(axis);
        let outside: Vec<_> = contributes
            .iter()
            .filter(|&permission| ceiling.binary_search(permission).is_err())
            .cloned()
            .collect();
        if !outside.is_empty() {
            found.push(Excess {
                axis,
                machine,
                at,
                contributor,
                ceiling,
                contributes,
                outside,
            });
        }
    }
}

/// A frame-reusing jump retains its exact nominal interface. It is not an
/// invocation row: substitute the jump's actual scalar values directly.
fn tail_contribution(
    elaboration: &terminal_check_tables::program::Elaboration,
    context: Calls<'_>,
    tails: &crate::call_contracts::TailCallSites<'_>,
    callee: MachineId,
    edge: semantic_vocabulary::EdgeId,
    found: &mut Vec<Excess>,
) -> Checked<()> {
    let tail = crate::call_contracts::tail_call(
        &elaboration.module,
        &elaboration.nominal_calls,
        tails,
        callee,
        edge,
    )?;
    let checked_callee_body = !context.requirements.contains(callee);
    contribution(
        elaboration,
        &context,
        machine_envelope(elaboration, callee)?,
        None,
        &mut |position, path, reached| {
            context.tail_parameter(
                elaboration,
                position,
                path,
                &tail,
                checked_callee_body,
                reached,
            )
        },
        (Callee::Declared(callee.into()), None),
        found,
    )
}

/// What one call or tail jump contributes, contained in the caller's
/// ceiling (`contain`). Both reach their callee's envelope the same way. An
/// invocation row first takes the reach the static analysis applied to it
/// (`applied`).
fn contribution(
    elaboration: &terminal_check_tables::program::Elaboration,
    context: &Calls<'_>,
    envelope: Envelope<'_>,
    applied: Option<crate::static_reach::ReachContribution>,
    parameter: &mut impl FnMut(u32, &[InvocationPathSegment], &mut Contributions) -> Checked<()>,
    (callee, required_contract): (Callee, Option<semantic_vocabulary::ContractId>),
    found: &mut Vec<Excess>,
) -> Checked<()> {
    let caller = context.caller;
    let ceiling = context.ceiling;
    let mut reached = Contributions::default();
    if let Some(applied) = applied {
        reached.reach.extend(applied.services);
        if applied.open && ceiling.reach().is_some() {
            return Err(context.exceeded(
                Axis::Reach,
                "open abstract service reach cannot establish a finite caller reach limit",
            ));
        }
    } else if ceiling.reach().is_some()
        && required_contract.is_none()
        && let Callee::Declared(TargetMachineCallable::Machine(callee_id)) = callee
        && envelope
            .borrowed_entries()
            .is_some_and(EntriesRef::has_parameter)
        && elaboration
            .module
            .machine(callee_id)
            .is_some_and(|machine| {
                machine.declared_service_reach.is_none() && !machine.blocks.is_empty()
            })
    {
        // An inferred helper that invokes a callable parameter carries its
        // parameter's conservative bound in `envelope.reach()`, while the loop
        // below substitutes the caller's actual callable values for each
        // parameter entry. Collect only the helper's non-parameter reach here
        // so known dynamic selections narrow across forwarding helpers
        // (`wiki/spec/language/effects.md#known-dynamic-selections`).
        let direct = direct_reach_excluding_parameters(
            elaboration,
            context.requirements,
            context.values,
            callee_id,
            caller.id,
            context.axes,
        )?;
        union(&mut reached.reach, direct);
    } else if let Some(reach) = envelope.reach() {
        reached.reach.extend_from_slice(reach);
    } else if ceiling.reach().is_some() {
        return Err(context.exceeded(
            Axis::Reach,
            "open abstract service reach cannot establish a finite caller reach limit",
        ));
    }
    match envelope.borrowed_entries() {
        Some(EntriesRef::Invocations(entries)) => {
            for entry in entries {
                match entry {
                    Entry::Service(service) => {
                        union(&mut reached.entries, [Entry::Service(*service)]);
                    }
                    Entry::Parameter(position) => parameter(*position, &[], &mut reached)?,
                    Entry::ProjectedParameter {
                        parameter: position,
                        path,
                    } => parameter(*position, path, &mut reached)?,
                }
            }
        }
        Some(EntriesRef::Services(services)) => {
            union(
                &mut reached.entries,
                services.iter().copied().map(Entry::Service),
            );
        }
        None if ceiling.borrowed_entries().is_some() => {
            return Err(context.exceeded(
                Axis::Entries,
                "open abstract call reach limit cannot establish a finite caller reach limit",
            ));
        }
        None => {}
    }
    context.operational(envelope, &mut reached)?;
    // A generic machine authoring `terminates` discharges silent static
    // callback calls and forwarded generic calls through its published binder
    // termination premises (verified in `effects::static_reach`).
    if reached.may_diverge
        && required_contract.is_none()
        && let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee_id)) =
            callee
    {
        let is_binder = elaboration
            .static_reach_parameters
            .iter()
            .any(|row| row.requirement == callee_id);
        let is_premised_generic = elaboration
            .generic_callable_declarations
            .iter()
            .any(|decl| decl.machine == callee_id && !decl.termination.concrete);
        let caller_permits_premise = !elaboration.static_reach_parameters.is_empty()
            && (is_binder
                || (is_premised_generic
                    && elaboration
                        .generic_callable_declarations
                        .iter()
                        .any(|decl| decl.machine == caller.id && !decl.termination.concrete)));
        if caller_permits_premise {
            reached.may_diverge = false;
        }
    }
    if elaboration.installation_bound_refinement == Some(caller.id)
        && let (Some(ceiling), Callee::Declared(callee)) = (ceiling.reach(), callee)
        && reached
            .reach
            .iter()
            .any(|service| ceiling.binary_search(service).is_err())
    {
        reached.reach = fixed_refinement_reach(
            &elaboration.module,
            &elaboration.tables,
            context.values,
            caller.id,
            callee,
            required_contract,
        )?;
    }
    contain(
        ceiling,
        &reached,
        caller.id,
        Contributor::Call(callee),
        context.at,
        found,
        context.axes,
    );
    Ok(())
}

/// Only the proof of an abstract installation requirement may leave its child
/// rows conditional. Explicit machine headers and ordinary boundary headers
/// remain pinned; inferred helpers contribute their known calls and services.
fn fixed_refinement_reach(
    module: &TerminalModule,
    tables: &terminal_check_tables::CheckTables,
    values: Option<&CallableValueProgram<'_>>,
    from: MachineId,
    callee: TargetMachineCallable,
    required_contract: Option<semantic_vocabulary::ContractId>,
) -> Checked<Vec<ServiceId>> {
    let mut pending = vec![(callee, required_contract)];
    let mut visited = tables.machines.map(|_, _| false);
    let mut fixed = Vec::new();
    while let Some((callee, required_contract)) = pending.pop() {
        match callee {
            TargetMachineCallable::Boundary(id) => {
                let boundary = module
                    .boundary_machine(id)
                    .ok_or_else(|| fault(from, "refinement lost a boundary declaration"))?;
                if !boundary.service_reach_is_installation_bound {
                    fixed.extend(boundary.published_service_ceiling.iter().copied());
                }
            }
            TargetMachineCallable::Machine(id) => {
                let contract = module
                    .invocation_machine_contract(id, required_contract)
                    .ok_or_else(|| fault(from, "refinement lost a machine contract"))?;
                if required_contract.is_some() || contract.declared_service_reach.is_some() {
                    fixed.extend(contract.published_service_ceiling.iter().copied());
                    continue;
                }
                let seen = visited
                    .get_mut(id)
                    .ok_or_else(|| fault(from, "refinement machine has no checking rows"))?;
                if std::mem::replace(seen, true) {
                    continue;
                }
                let body = crate::terminal_machine(&module.machines, id, from)?;
                if body.blocks.is_empty() {
                    return Err(fault(from, "inferred reach has no executable body"));
                }
                let rows = tables
                    .machines
                    .get(id)
                    .ok_or_else(|| fault(from, "refinement lost a machine's checking rows"))?;
                let mut sites = None;
                // Generated owned cleanup uses these same exact invocation rows,
                // including the selected consumer and its required contract.
                for (_, call) in rows.invocations.iter() {
                    match call.callee {
                        Callee::Declared(callee) => pending.push((callee, call.required_contract)),
                        Callee::Selected { callable } => {
                            if sites.is_none() {
                                sites = Some(crate::call_contracts::MachineCalls::new(body, rows)?);
                            }
                            let resolved_call = sites
                                .as_ref()
                                .expect("initialized above")
                                .invocation(module, body, rows, call)?;
                            let contract = resolved_call.inputs.contract.ok_or_else(|| {
                                fault(from, "selected invocation lost its exact contract")
                            })?;
                            let values = values.ok_or_else(|| {
                                fault(
                                    from,
                                    "callable origins were not prepared for this invocation",
                                )
                            })?;
                            let possibilities = resolve_callable_value(
                                values,
                                CallableValueQuery::Scalar {
                                    machine: id,
                                    value: callable,
                                    contract,
                                },
                            )
                            .map_err(|reason| fault(from, reason))?;
                            if possibilities.descriptors.is_empty()
                                && possibilities.inputs.is_empty()
                                && possibilities.unresolved_ceilings.is_empty()
                            {
                                return Err(fault(
                                    from,
                                    "invoked callable has no value origin or explicit ceiling",
                                ));
                            }
                            for descriptor_id in &possibilities.descriptors {
                                let descriptor = module
                                    .execution
                                    .callables
                                    .descriptor(*descriptor_id)
                                    .ok_or_else(|| {
                                        fault(
                                            from,
                                            "invoked value names no exact constructed descriptor",
                                        )
                                    })?;
                                pending.push((
                                    TargetMachineCallable::Machine(descriptor.machine),
                                    None,
                                ));
                            }
                            for input in &possibilities.inputs {
                                let contract = module
                                    .execution
                                    .callables
                                    .contract(input.contract)
                                    .ok_or_else(|| {
                                        fault(from, "invoked callable lost its exact contract")
                                    })?;
                                fixed.extend(contract.envelope.service_reach.iter().copied());
                            }
                            for ceiling in &possibilities.unresolved_ceilings {
                                let contract =
                                    module.execution.callables.contract(*ceiling).ok_or_else(
                                        || fault(from, "invoked callable lost its exact contract"),
                                    )?;
                                fixed.extend(contract.envelope.service_reach.iter().copied());
                            }
                        }
                    }
                }
                for formation in &body.call_formations {
                    if let (terminal_psi::CallSite::Edge(_), Some(callee)) =
                        (formation.site, formation.tail_callee)
                    {
                        pending.push((callee.into(), None));
                    }
                }
                for operation in body.operations() {
                    fixed.extend(
                        terminal_semantics::storage::native_borrows::required_services(
                            module, operation,
                        )
                        .map_err(|detail| fault(from, &detail))?,
                    );
                    let service = match &operation.kind {
                        terminal_psi::OperationKind::PortWrite { service, .. }
                        | terminal_psi::OperationKind::GlobalDescriptorTable { service, .. }
                        | terminal_psi::OperationKind::ReadTaskRegister { service }
                        | terminal_psi::OperationKind::ReadSegmentSelector { service, .. }
                        | terminal_psi::OperationKind::ReloadSegmentDescriptors {
                            service, ..
                        }
                        | terminal_psi::OperationKind::ActivateTaskRegister { service, .. } => {
                            Some(*service)
                        }
                        terminal_psi::OperationKind::RegisterAccess { service, .. }
                        | terminal_psi::OperationKind::ScalarDeclassify { service, .. } => *service,
                        terminal_psi::OperationKind::CpuSupports { .. }
                        | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                        | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                        | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                        | terminal_psi::OperationKind::PackedFloatUnary { .. }
                        | terminal_psi::OperationKind::PackedFloatBinary { .. }
                        | terminal_psi::OperationKind::PackedFloatTernary { .. }
                        | terminal_psi::OperationKind::ReadScalarApplication { .. }
                        | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                        | terminal_psi::OperationKind::MachineAddress { .. }
                        | terminal_psi::OperationKind::BorrowAt { .. }
                        | terminal_psi::OperationKind::UpgradeMutability { .. }
                        | terminal_psi::OperationKind::StorageAddress { .. }
                        | terminal_psi::OperationKind::StorageAlignment { .. }
                        | terminal_psi::OperationKind::FixedArrayLength { .. }
                        | terminal_psi::OperationKind::FxState { .. }
                        | terminal_psi::OperationKind::EstablishAccessReference { .. }
                        | terminal_psi::OperationKind::EstablishReference { .. }
                        | terminal_psi::OperationKind::ReleaseReference { .. }
                        | terminal_psi::OperationKind::EstablishScalarArray { .. }
                        | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                        | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                        | terminal_psi::OperationKind::SplitActivationClaim { .. }
                        | terminal_psi::OperationKind::MergeActivationClaim { .. }
                        | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                        | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                        | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                        | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                        | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                        | terminal_psi::OperationKind::StructuralByteSequenceFieldLength {
                            ..
                        }
                        | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                            ..
                        }
                        | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                        | terminal_psi::OperationKind::ByteSequenceStore { .. }
                        | terminal_psi::OperationKind::StructuralByteSequenceFieldStore {
                            ..
                        }
                        | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                        | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                        | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                        | terminal_psi::OperationKind::MoveStructuralField { .. }
                        | terminal_psi::OperationKind::StoreStructuralField { .. }
                        | terminal_psi::OperationKind::EstablishScalarCase { .. }
                        | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                        | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                        | terminal_psi::OperationKind::MoveStructuralValue { .. }
                        | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                        | terminal_psi::OperationKind::TransformContent { .. }
                        | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                        | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                        | terminal_psi::OperationKind::EstablishByteSequenceConcatenation {
                            ..
                        }
                        | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                        | terminal_psi::OperationKind::ByteSequenceLength { .. }
                        | terminal_psi::OperationKind::ByteSequenceRead { .. }
                        | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                        | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                        | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                        | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                        | terminal_psi::OperationKind::EstablishElementView { .. }
                        | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                        | terminal_psi::OperationKind::ElementViewLength { .. }
                        | terminal_psi::OperationKind::ElementViewRead { .. }
                        | terminal_psi::OperationKind::ElementViewSubslice { .. }
                        | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                        | terminal_psi::OperationKind::ElementViewWrite { .. }
                        | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                        | terminal_psi::OperationKind::EstablishRecord { .. }
                        | terminal_psi::OperationKind::SelectMachine { .. }
                        | terminal_psi::OperationKind::CallMachine { .. }
                        | terminal_psi::OperationKind::Call { .. }
                        | terminal_psi::OperationKind::CallUnit { .. }
                        | terminal_psi::OperationKind::CallStructuralScalar { .. }
                        | terminal_psi::OperationKind::CallStructural { .. }
                        | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                            ..
                        }
                        | terminal_psi::OperationKind::BoundaryCall { .. }
                        | terminal_psi::OperationKind::IntegerConstant { .. }
                        | terminal_psi::OperationKind::BooleanConstant { .. }
                        | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                        | terminal_psi::OperationKind::FloatResultPolicy { .. }
                        | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                        | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                        | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                            ..
                        }
                        | terminal_psi::OperationKind::ScalarStructuralField { .. }
                        | terminal_psi::OperationKind::BooleanNot { .. }
                        | terminal_psi::OperationKind::BooleanEqual { .. }
                        | terminal_psi::OperationKind::IntegerEqual { .. }
                        | terminal_psi::OperationKind::IntegerLessThan { .. }
                        | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                        | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                        | terminal_psi::OperationKind::IntegerBitOp { .. }
                        | terminal_psi::OperationKind::IntegerWiden { .. }
                        | terminal_psi::OperationKind::IntegerExactCast { .. }
                        | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                        | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                        | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                        | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                        | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                        | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                        | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                        | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                        | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                        | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                        | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                        | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                        | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                        | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                        | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                        | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                        | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                        | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                        | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                        | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                        | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                        | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                        | terminal_psi::OperationKind::TrappingInteger { .. }
                        | terminal_psi::OperationKind::ScalarSelect { .. }
                        | terminal_psi::OperationKind::ScalarClassify { .. }
                        | terminal_psi::OperationKind::ReclassifyStorage { .. }
                        | terminal_psi::OperationKind::AtomicAccess { .. }
                        | terminal_psi::OperationKind::AtomicFence { .. } => None,
                    };
                    if let Some(service) = service {
                        let declaration = module
                            .service(service)
                            .ok_or_else(|| fault(from, "refinement lost an instruction service"))?;
                        fixed.push(service);
                        fixed.extend(declaration.parents.iter().copied());
                    }
                }
                for block in &body.blocks {
                    if let terminal_psi::Terminator::PrivilegeExit {
                        machine_control,
                        interrupt_control,
                        ..
                    } = block.terminator
                    {
                        for service in [machine_control, interrupt_control] {
                            let declaration = module.service(service).ok_or_else(|| {
                                fault(from, "refinement lost a privilege-exit service")
                            })?;
                            fixed.push(service);
                            fixed.extend(declaration.parents.iter().copied());
                        }
                    }
                }
            }
        }
    }
    if fixed.len() > 1 {
        if !fixed.is_sorted() {
            fixed.sort_unstable();
        }
        fixed.dedup();
    }
    Ok(fixed)
}

/// Collect the concrete services reached by an inferred helper machine `root`
/// outside the callable parameters published in its `invokes` entries.
///
/// The caller substitutes its actual callable arguments for `root`'s parameter
/// entries separately, so excluding only those forwarded formal inputs lets
/// known dynamic selections narrow through private forwarding helpers without
/// losing any direct service call or locally selected descriptor reach.
fn direct_reach_excluding_parameters(
    elaboration: &terminal_check_tables::program::Elaboration,
    requirements: &MachineIdLookup<'_>,
    values: Option<&CallableValueProgram<'_>>,
    root: MachineId,
    from: MachineId,
    axes: &[Axis],
) -> Checked<Vec<ServiceId>> {
    let module = &elaboration.module;
    let tables = &elaboration.tables;
    let mut pending = vec![root];
    let mut visited = tables.machines.map(|_, _| false);
    let mut services = Vec::new();
    let type_index = std::cell::OnceCell::new();
    while let Some(id) = pending.pop() {
        let seen = visited
            .get_mut(id)
            .ok_or_else(|| fault(from, "helper machine has no checking rows"))?;
        if std::mem::replace(seen, true) {
            continue;
        }
        let body = crate::terminal_machine(&module.machines, id, from)?;
        let body_envelope = machine_envelope(elaboration, id)?;
        let body_entries = body_envelope.borrowed_entries();
        if body.declared_service_reach.is_some()
            || body.blocks.is_empty()
            || !body_entries.is_some_and(EntriesRef::has_parameter)
        {
            services.extend(body.published_service_ceiling.iter().copied());
            continue;
        }
        let rows = tables
            .machines
            .get(id)
            .ok_or_else(|| fault(from, "helper lost its checking rows"))?;
        let sites = crate::call_contracts::MachineCalls::new(body, rows)?;
        let add_resolved = |calls: &Calls<'_>,
                            query: CallableValueQuery,
                            out: &mut Vec<ServiceId>|
         -> Checked<()> {
            let possibilities = calls.resolve(query)?;
            for descriptor_id in &possibilities.descriptors {
                let descriptor = module
                    .execution
                    .callables
                    .descriptor(*descriptor_id)
                    .ok_or_else(|| {
                        calls.foreign("invoked value names no exact constructed descriptor")
                    })?;
                let target_envelope = machine_envelope(elaboration, descriptor.machine)?;
                if let Some(reach) = target_envelope.reach() {
                    out.extend_from_slice(reach);
                } else {
                    return Err(calls.exceeded(
                        Axis::Reach,
                        "open abstract service reach cannot establish a finite caller reach limit",
                    ));
                }
            }
            for ceiling in &possibilities.unresolved_ceilings {
                out.extend_from_slice(&calls.contract(*ceiling)?.envelope.service_reach);
            }
            for input in &possibilities.inputs {
                let entry = calls.formal(input)?;
                if !body_entries.is_some_and(|entries| entries.contains_entry(&entry)) {
                    out.extend_from_slice(&calls.contract(input.contract)?.envelope.service_reach);
                }
            }
            Ok(())
        };
        for operation in body.operations() {
            services.extend(
                terminal_semantics::storage::native_borrows::required_services(module, operation)
                    .map_err(|detail| fault(from, &detail))?,
            );
            if let Some(terminal_psi::ExternalReach::InstructionService(Some(service))) =
                operation.kind.external_reach()
            {
                let declaration = module
                    .service(service)
                    .ok_or_else(|| fault(from, "helper lost an instruction service"))?;
                services.push(service);
                services.extend(declaration.parents.iter().copied());
            }
        }
        for block in &body.blocks {
            if let terminal_psi::Terminator::PrivilegeExit {
                machine_control,
                interrupt_control,
                ..
            } = block.terminator
            {
                for service in [machine_control, interrupt_control] {
                    let declaration = module
                        .service(service)
                        .ok_or_else(|| fault(from, "helper lost a privilege-exit service"))?;
                    services.push(service);
                    services.extend(declaration.parents.iter().copied());
                }
            }
        }
        for (_, row) in rows.invocations.iter() {
            let at = match row.site {
                InvocationSite::Operation(operation) => Construct::Operation(operation),
                InvocationSite::ExternalCompletion(edge)
                | InvocationSite::InvokeNoNormal(edge)
                | InvocationSite::Cleanup { edge, .. } => Construct::Edge(edge),
            };
            let call = sites.invocation(module, body, rows, row)?;
            let calls = Calls {
                module,
                type_index: &type_index,
                requirements,
                values,
                caller: body,
                ceiling: body_envelope,
                axes,
                at,
            };
            match call.inputs.callee {
                Callee::Declared(TargetMachineCallable::Boundary(boundary_id)) => {
                    let boundary = module
                        .boundary_machine(boundary_id)
                        .ok_or_else(|| fault(from, "helper lost a boundary declaration"))?;
                    services.extend_from_slice(&boundary.published_service_ceiling);
                }
                Callee::Selected { callable } => {
                    let contract = call.inputs.contract.ok_or_else(|| {
                        calls.foreign("selected invocation lost its exact contract")
                    })?;
                    add_resolved(
                        &calls,
                        CallableValueQuery::Scalar {
                            machine: id,
                            value: callable,
                            contract,
                        },
                        &mut services,
                    )?;
                }
                Callee::Declared(TargetMachineCallable::Machine(sub_id)) => {
                    if let Some(required) = call.inputs.required_contract {
                        let contract =
                            module
                                .invocation_machine_contract(sub_id, Some(required))
                                .ok_or_else(|| fault(from, "helper lost a machine contract"))?;
                        services.extend_from_slice(&contract.published_service_ceiling);
                        continue;
                    }
                    let sub_body = crate::terminal_machine(&module.machines, sub_id, from)?;
                    let sub_env = machine_envelope(elaboration, sub_id)?;
                    if sub_body.declared_service_reach.is_none()
                        && !sub_body.blocks.is_empty()
                        && let Some(EntriesRef::Invocations(sub_entries)) =
                            sub_env.borrowed_entries()
                        && sub_entries.iter().any(|entry| entry.parameter().is_some())
                    {
                        pending.push(sub_id);
                        for entry in sub_entries {
                            let (position, path): (u32, &[InvocationPathSegment]) = match entry {
                                Entry::Service(_) => continue,
                                Entry::Parameter(position) => (*position, &[]),
                                Entry::ProjectedParameter { parameter, path } => {
                                    (*parameter, path.as_slice())
                                }
                            };
                            let (_, query) =
                                calls.parameter_query(position, path, row.site, &call)?;
                            add_resolved(&calls, query, &mut services)?;
                        }
                    } else {
                        services.extend_from_slice(&sub_body.published_service_ceiling);
                    }
                }
            }
        }
        let tails = crate::call_contracts::TailCallSites::new(body);
        for formation in &body.call_formations {
            if let (terminal_psi::CallSite::Edge(edge), Some(sub_id)) =
                (formation.site, formation.tail_callee)
            {
                let sub_body = crate::terminal_machine(&module.machines, sub_id, from)?;
                let sub_env = machine_envelope(elaboration, sub_id)?;
                if sub_body.declared_service_reach.is_none()
                    && !sub_body.blocks.is_empty()
                    && let Some(EntriesRef::Invocations(sub_entries)) = sub_env.borrowed_entries()
                    && sub_entries.iter().any(|entry| entry.parameter().is_some())
                {
                    let tail = crate::call_contracts::tail_call(
                        module,
                        &elaboration.nominal_calls,
                        &tails,
                        sub_id,
                        edge,
                    )?;
                    let calls = Calls {
                        module,
                        type_index: &type_index,
                        requirements,
                        values,
                        caller: body,
                        ceiling: body_envelope,
                        axes,
                        at: Construct::Edge(edge),
                    };
                    pending.push(sub_id);
                    for entry in sub_entries {
                        let (position, path): (u32, &[InvocationPathSegment]) = match entry {
                            Entry::Service(_) => continue,
                            Entry::Parameter(position) => (*position, &[]),
                            Entry::ProjectedParameter { parameter, path } => {
                                (*parameter, path.as_slice())
                            }
                        };
                        let (_, query) = calls.tail_parameter_query(position, path, &tail)?;
                        add_resolved(&calls, query, &mut services)?;
                    }
                } else {
                    services.extend_from_slice(&sub_body.published_service_ceiling);
                }
            }
        }
    }
    if services.len() > 1 {
        if !services.is_sorted() {
            services.sort_unstable();
        }
        services.dedup();
    }
    Ok(services)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RouteVerdict;

    fn lower_entry(source: &str) -> terminal_check_tables::program::Elaboration {
        crate::test_pipeline::lower_entry_with_core(source)
    }

    #[test]
    fn sparse_service_rows_require_declared_ids_and_exact_parents() {
        let mut module = TerminalModule::declarations();
        let parent = ServiceId::new(7).unwrap();
        let child = ServiceId::new(u64::MAX).unwrap();
        for (id, parents) in [(parent, vec![]), (child, vec![parent])] {
            module
                .interfaces
                .services
                .push(terminal_psi::ServiceDeclaration {
                    id,
                    identity: terminal_psi::TerminalIdentityIndex(0),
                    parents,
                });
        }
        let services = ServiceIndex::new(&module);
        let check = |row: &[ServiceId]| {
            service_row(
                &services,
                terminal_check_tables::RefusalSite::Program,
                row,
                true,
            )
        };
        check(&[parent, child]).unwrap();
        assert_eq!(
            check(&[child]).unwrap_err().detail.as_ref(),
            "service reach row omits a boundary parent"
        );
        assert_eq!(
            check(&[ServiceId::new(1).unwrap()])
                .unwrap_err()
                .detail
                .as_ref(),
            "published row names an undeclared service"
        );
        assert_eq!(
            check(&[child, parent]).unwrap_err().detail.as_ref(),
            "published service row is not strictly increasing"
        );
    }

    #[test]
    fn selected_higher_order_callable_judges_checked_descriptor_and_refuses_unknown_formal() {
        let base = r#"
data Leaf = machine() -> u32 reaches none;
data Higher = machine(h: Leaf) -> u32 reaches none;
data Apply = machine(cb: Higher) -> u32 reaches none invokes cb;
machine leaf() -> u32 reaches none { 1u32 }
machine run_higher(h: Leaf) -> u32 reaches none { 1u32 }
machine apply(cb: Higher) -> u32 reaches none invokes cb {
    let h: Leaf = leaf;
    invoke cb(h)
}
"#;
        let attach_nested_parameter_entry =
            |form: &mut terminal_check_tables::program::Elaboration| {
                // Add `invokes h` (`Entry::Parameter(0)`) to `Higher` and `run_higher`
                // directly on the lowered Terminal Psi so stage 06's `resolved_callable`
                // and `invoke_value` paths are exercised without depending on stage 05.
                let mut patched_contracts = 0usize;
                for contract in &mut form.module.execution.callables.contracts {
                    if contract.scalar_parameters.len() == 1
                        && contract.envelope.invocations.is_empty()
                        && matches!(
                            contract.scalar_parameters[0].scalar_type,
                            semantic_vocabulary::ScalarType::Callable(_)
                        )
                    {
                        contract.envelope.invocations.push(Entry::Parameter(0));
                        patched_contracts += 1;
                    }
                }
                assert!(patched_contracts >= 1, "expected Higher callable contract");
                let mut patched_machines = 0usize;
                for row in form
                    .module
                    .execution
                    .callables
                    .machine_envelopes
                    .iter_mut()
                    .flatten()
                {
                    let Some(machine) = form
                        .module
                        .machines
                        .iter()
                        .find(|candidate| candidate.id == row.machine)
                    else {
                        continue;
                    };
                    if machine.parameters.len() == 1
                        && row.envelope.invocations.is_empty()
                        && matches!(
                            machine.parameters[0].scalar_type,
                            semantic_vocabulary::ScalarType::Callable(_)
                        )
                    {
                        row.envelope.invocations.push(Entry::Parameter(0));
                        patched_machines += 1;
                    }
                }
                assert_eq!(patched_machines, 1, "expected run_higher machine envelope");
            };

        // Positive twin: invoking a known checked higher-order descriptor
        // through a runtime callable variable is judged cleanly.
        let mut known_descriptor = lower_entry(&format!(
            "{base}\nmachine entry() -> u32 reaches none {{\n    let cb: Higher = run_higher;\n    let f: Apply = apply;\n    invoke f(cb)\n}}\n"
        ));
        attach_nested_parameter_entry(&mut known_descriptor);
        let accepted = crate::judge(Ok(known_descriptor))
            .expect("judge selected checked higher-order descriptor");
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "selected checked higher-order descriptor must pass: {accepted:?}"
        );

        // Retained Unsupported soundness boundary: invoking an unknown formal
        // higher-order callable without a checked body cannot establish what
        // argument it passes to `cb`'s inner `invokes h` parameter.
        let mut unknown_formal = lower_entry(&format!(
            "{base}\nmachine entry(f: Apply) -> u32 reaches none invokes f {{\n    let cb: Higher = run_higher;\n    invoke f(cb)\n}}\n"
        ));
        attach_nested_parameter_entry(&mut unknown_formal);
        let fallback =
            crate::judge(Ok(unknown_formal)).expect("judge unknown formal higher-order callable");
        assert!(
            matches!(
                fallback,
                RouteVerdict::Unsupported(ref refused)
                    if refused.reason == RefusalReason::Unsupported
                        && refused
                            .detail
                            .contains("nested callable invocation needs its exact invocation actual mapping")
            ),
            "unknown higher-order formal must stay Unsupported: {fallback:?}"
        );
    }
}
