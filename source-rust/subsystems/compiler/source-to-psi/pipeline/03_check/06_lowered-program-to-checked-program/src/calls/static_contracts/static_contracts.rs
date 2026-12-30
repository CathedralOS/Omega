// Admits static schemas and static conformance questions without runtime
// facsimiles, then publishes proved `provider_candidates` onto the `TerminalModule`.
//
// `admit` validates every `static_schemas` binding, requirement signature, and
// operational envelope in its positional formal/result scope (`schema_context`,
// `check_envelope`), joins `static_reach_applications` to their conformance
// questions, and verifies every `static_conformances` entry against its
// implementation (`Machine`, `Parameter`, `Requirement`, or checked `Native`).
// For each question, we prepare the checking header (`captured::checking_header`
// and `forwarded_binder_header`), check service reach, deferred callback crash
// coverage (`check_deferred_callback_crashes`), and operational refinement
// (`callable_operational_refines`), then discharge the contract refinement
// goals through `crate::derive_contract_obligation`.
//
// `publish` calls `admit`, checks that each selected provider candidate still
// matches its lowered boundary header, sorts candidates canonically by interned
// text (`order_provider_candidates`), verifies content conservation, and checks
// process-ending providers (`external_completion_providers`).
//
// Helper lookup tables (`SmallKeySet`, `ReachArgumentLookup`,
// `BinderRenamingLookup`) stay as plain linear slices up to
// `STATIC_CONTRACT_INLINE_THRESHOLD` (16) entries and promote to open-addressed
// linear-probing tables with `EMPTY_SLOT = u32::MAX` only past that cutoff.

// Captured scalar static inputs and boundary-established result domains are
// isolated in `captured.rs`. Native external-provider conformance admission
// belongs to `external_providers.rs`. Static envelopes carrying progress
// premises remain `Unsupported` until declaration subjects are retained.

mod captured;

use arena::IdTable;
use semantic_vocabulary::CallableCrashPolicy;
use semantic_vocabulary::{
    MachineId, ObligationId, PlaceId, PropositionContext, ServiceId, StructuralPlaceKind, ValueId,
};
use terminal_check_tables::contracts::{
    CallableHeader, StaticCallableEnvelope, StaticImplementation, StaticRequirementSchema,
    StaticServiceCeiling, StaticSignature as Signature, StaticValueType as ValueType,
};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, RefusalSite};
use terminal_semantics::callable_envelopes::{
    CallableOperationalView, callable_operational_refines,
};
use terminal_semantics::calls::callable_refinement::{
    CallableContractView, CallableRefinementGoalKind, contract_refinement_context,
    contract_refinement_goals,
};

fn fault(site: impl Into<RefusalSite>, detail: &'static str) -> Refusal {
    Refusal::at(RefusalReason::ForeignIdentity, site.into(), detail)
}
fn operational(envelope: &StaticCallableEnvelope) -> CallableOperationalView<'_> {
    CallableOperationalView {
        invocations: &envelope.invocations,
        suspends: envelope.suspends,
        blocks: envelope.blocks,
        termination: &envelope.termination,
    }
}
/// A required termination guarantee with the progress premises its applied
/// contract publishes.
fn required_progress(
    termination: &terminal_psi::TerminalCallableTermination,
    header: &CallableHeader,
) -> Result<terminal_psi::TerminalCallableTermination, &'static str> {
    let terminal_psi::TerminalCallableTermination::Terminates { premises } = termination else {
        return Ok(termination.clone());
    };
    let mut premises = premises.clone();
    for premise in terminal_semantics::callable_envelopes::contract_progress_premises(
        &header.parameter_order,
        &header.structural_parameters,
        &header.proof.termination_premises,
    )? {
        if !premises.contains(&premise) {
            premises.push(premise);
        }
    }
    Ok(terminal_psi::TerminalCallableTermination::Terminates { premises })
}
/// The contract view refinement compares, for a required or supplied header.
pub(crate) fn view(header: &CallableHeader) -> CallableContractView<'_> {
    CallableContractView {
        parameter_order: &header.parameter_order,
        scalar_parameters: &header.scalar_parameters,
        structural_parameters: &header.structural_parameters,
        result: &header.result,
        proof: &header.proof,
        evidence_owner: None,
        crash_policy: header.crash_policy,
    }
}

/// The scalar names a required header's refinement goals are stated over:
/// its scalar formals, its erased scalar formals and its scalar result.
pub(crate) fn declarations(
    required: &CallableHeader,
) -> Vec<(
    semantic_vocabulary::ValueId,
    semantic_vocabulary::ScalarType,
)> {
    required
        .scalar_parameters
        .iter()
        .chain(&required.proof.erased_scalar_formals)
        .chain(required.result.scalar_ref())
        .map(|formal| (formal.id, formal.scalar_type))
        .collect()
}

pub(crate) fn check_envelope(
    services: &crate::ceilings::ServiceIndex<'_>,
    site: impl Into<RefusalSite>,
    envelope: &StaticCallableEnvelope,
    signature: Option<&Signature>,
) -> Checked<()> {
    let site = site.into();
    if let StaticServiceCeiling::Closed(row) = &envelope.service_reach {
        crate::ceilings::service_row(services, site, row, true)?;
    }
    if envelope
        .invocations
        .windows(2)
        .any(|pair| pair[0] >= pair[1])
    {
        return Err(fault(
            site,
            "static invocation ceiling is repeated or unordered",
        ));
    }
    // Invocation ordinals name relevant runtime formals. The static signature
    // also keeps erased source formals; consume its runtime projection once.
    let mut formals = signature.map(|signature| {
        signature
            .parameters
            .iter()
            .enumerate()
            .filter(move |(position, _)| !signature.is_erased(*position))
    });
    let mut next_runtime = 0;
    for invocation in &envelope.invocations {
        match invocation {
            terminal_psi::TerminalCallableInvocation::Service(service)
                if services.get(*service).is_none() =>
            {
                return Err(fault(
                    site,
                    "static invocation ceiling names no declared service",
                ));
            }
            terminal_psi::TerminalCallableInvocation::Parameter(position) => {
                if let Some(signature) = signature {
                    let position = usize::try_from(*position).map_err(|_| {
                        fault(
                            site,
                            "static invocation ordinal exceeds its formal namespace",
                        )
                    })?;
                    let (source, value_type) = loop {
                        let formal = formals.as_mut().and_then(Iterator::next)
                            .ok_or_else(|| fault(site, "static invocation ceiling escapes its runtime formal namespace"))?;
                        let requested = next_runtime == position;
                        next_runtime += 1;
                        if requested {
                            break formal;
                        }
                    };
                    if !(signature.is_place(source)
                        || matches!(
                            value_type,
                            ValueType::Scalar(semantic_vocabulary::ScalarType::Callable(_))
                        ))
                    {
                        return Err(fault(
                            site,
                            "static invocation ceiling names no callable or inbound formal",
                        ));
                    }
                }
            }
            terminal_psi::TerminalCallableInvocation::Service(_)
            | terminal_psi::TerminalCallableInvocation::ProjectedParameter { .. } => {}
        }
    }
    if let terminal_psi::TerminalCallableTermination::Terminates { premises } =
        &envelope.termination
    {
        for (premise_index, premise) in premises.iter().enumerate() {
            if premises[..premise_index].iter().any(|prior| {
                prior.parameter == premise.parameter
                    && prior.domain == premise.domain
                    && prior.path == premise.path
            }) {
                return Err(fault(
                    site,
                    "static termination premises contain duplicates",
                ));
            }
            if !services
                .module
                .types
                .structural_domains
                .iter()
                .any(|declaration| declaration.id == premise.domain)
            {
                return Err(fault(
                    site,
                    "static termination premise names no declared domain",
                ));
            }
            if let Some(signature) = signature {
                let requested = usize::try_from(premise.parameter).map_err(|_| {
                    fault(
                        site,
                        "static termination premise ordinal exceeds its formal namespace",
                    )
                })?;
                let Some((source, _)) = signature
                    .parameters
                    .iter()
                    .enumerate()
                    .filter(|(position, _)| !signature.is_erased(*position))
                    .nth(requested)
                else {
                    return Err(fault(
                        site,
                        "static termination premise escapes its runtime formal namespace",
                    ));
                };
                if !signature.is_place(source) {
                    return Err(fault(
                        site,
                        "static termination premise names a non-structural formal",
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Rejoin a prepared bodyless machine to the complete source contract that
/// introduced it. Applied headers sharing a symbol still have distinct IDs.
pub(crate) fn requirement_declarations(
    elaboration: &Elaboration,
) -> Checked<IdTable<MachineId, Option<&StaticRequirementSchema>>> {
    let module = &elaboration.module;
    let services = crate::ceilings::ServiceIndex::new(module);
    let mut declarations = elaboration.requirement_ceilings.map(|_, _| None);
    for schema in &elaboration.static_schemas {
        for declaration in &schema.requirements {
            let Some(instance) = &declaration.instance else {
                continue;
            };
            let id = instance.machine;
            let target = declarations.get_mut(id).ok_or_else(|| {
                fault(
                    id,
                    "abstract declaration has no exact requirement coordinate",
                )
            })?;
            if target.replace(declaration).is_some() {
                return Err(fault(
                    id,
                    "abstract requirement repeats its source declaration",
                ));
            }
            let machine = module
                .machine(id)
                .ok_or_else(|| fault(id, "abstract declaration names no exact machine"))?;
            let header = &instance.header;
            if !module
                .identities
                .text(instance.member)
                .is_some_and(|text| !text.is_empty())
            {
                return Err(fault(
                    id,
                    "abstract requirement lost its exact member identity",
                ));
            }
            let signature = declaration.signature.as_ref().ok_or_else(|| {
                fault(id, "abstract requirement instance has no source signature")
            })?;
            check_envelope(&services, id, &declaration.envelope, Some(signature))?;
            let differs = [
                (
                    "abstract requirement has a different source declaration",
                    schema.declaration != declaration.declaration
                        || elaboration.machines.get(id) != Some(&declaration.declaration),
                ),
                (
                    "abstract requirement has a different source header coordinate",
                    header.proof.id != machine.contract.id,
                ),
                (
                    "abstract requirement has a different source parameter order",
                    header.parameter_order != machine.parameter_order,
                ),
                (
                    "abstract requirement has different source scalar formals",
                    header.scalar_parameters != machine.parameters,
                ),
                (
                    "abstract requirement has different source structural formals",
                    header.structural_parameters != machine.structural_parameters,
                ),
                (
                    "abstract requirement has a different source result",
                    header.result != machine.result,
                ),
                (
                    "abstract requirement has different source erased formals",
                    header.proof.erased_scalar_formals != machine.erased_scalar_formals,
                ),
                (
                    "abstract requirement has different source entry predicates",
                    header.proof.requires != machine.requires,
                ),
                (
                    "abstract requirement has different source result predicates",
                    !header
                        .proof
                        .ensures
                        .iter()
                        .map(|row| &row.proposition)
                        .eq(machine.ensures.iter().map(|row| &row.proposition)),
                ),
                (
                    "abstract requirement has different source input memberships",
                    header.proof.membership_requires != machine.contract.membership_requires,
                ),
                (
                    "abstract requirement has different source result memberships",
                    header.proof.membership_ensures != machine.contract.membership_ensures,
                ),
                (
                    "abstract requirement has different source crash routes",
                    header.proof.declared_crash_routes != machine.declared_crash_routes,
                ),
                (
                    "abstract requirement has a different source service ceiling",
                    header.proof.declared_service_reach != machine.declared_service_reach,
                ),
                (
                    "abstract requirement has a different source entry ceiling",
                    header.proof.declared_synchronous_entries
                        != machine.declared_synchronous_entries,
                ),
                (
                    "abstract requirement has a different source suspension bound",
                    header.proof.declared_suspension != machine.declared_suspension,
                ),
                (
                    "abstract requirement has a different source blocking bound",
                    header.proof.declared_blocking != machine.declared_blocking,
                ),
                (
                    "abstract requirement has a different source progress guarantee",
                    header.proof.termination != machine.termination,
                ),
            ];
            if let Some((reason, _)) = differs.into_iter().find(|(_, different)| *different) {
                return Err(fault(id, reason));
            }
        }
    }
    Ok(declarations)
}

fn schema_context(
    module: &terminal_psi::TerminalModule,
    site: impl Into<RefusalSite>,
    signature: &Signature,
    abstract_types: u32,
) -> Checked<PropositionContext> {
    let site = site.into();
    if signature.erased.windows(2).any(|pair| pair[0] >= pair[1])
        || signature
            .erased
            .iter()
            .any(|position| *position >= signature.parameters.len())
        || signature
            .borrowed
            .windows(2)
            .any(|pair| pair[0].position >= pair[1].position)
        || signature
            .borrowed
            .iter()
            .any(|borrowed| borrowed.position >= signature.parameters.len())
    {
        return Err(fault(
            site,
            "static signature has an invalid formal mode namespace",
        ));
    }
    let values = signature.formal_values();
    let mut scalars = Vec::new();
    let mut places = Vec::new();
    for (position, value_type) in signature.parameters.iter().enumerate() {
        if let ValueType::Rigid(rigid) = value_type {
            if rigid.0 >= abstract_types {
                return Err(fault(site, "abstract schema input has no declared type"));
            }
            if signature.borrowed(position).is_none() {
                // An opaque logical input occupies a formal value ID, but
                // supplies neither an observable scalar nor borrowed storage.
                // Any predicate trying to observe it must still fail scope
                // validation; closed applications check their actual loans.
                continue;
            }
        }
        if signature.is_place(position) {
            if signature
                .borrowed(position)
                .is_some_and(|borrowed| !borrowed.proof_scalars.is_empty())
            {
                return Err(fault(
                    site,
                    "runtime borrowed formal cannot carry erased proof scalars",
                ));
            }
            let place = u64::try_from(places.len())
                .ok()
                .and_then(|zero_based| zero_based.checked_add(1))
                .and_then(PlaceId::new)
                .ok_or_else(|| {
                    fault(site, "static place namespace exceeds its coordinate width")
                })?;
            let position = u32::try_from(position)
                .map_err(|_| fault(site, "static formal ordinal exceeds u32"))?;
            places.push((place, StructuralPlaceKind::Parameter { position }));
        } else if let Some(borrowed) = signature.borrowed(position) {
            // A shared erased reference denotes proof scalars of its referent
            // instead of a structural storage place.
            if borrowed.access != language_core::ReferenceAccess::Shared {
                return Err(fault(
                    site,
                    "erased reference formal must be a shared borrow",
                ));
            }
            if !borrowed.proof_scalars.is_empty() {
                let first = values[position].ok_or_else(|| {
                    fault(
                        site,
                        "static erased reference formal lost its exact value identity",
                    )
                })?;
                for (offset, &scalar) in borrowed.proof_scalars.iter().enumerate() {
                    module
                        .execution
                        .callables
                        .validate_scalar_type(scalar)
                        .map_err(|detail| fault(site, detail))?;
                    let id = u64::try_from(offset)
                        .ok()
                        .and_then(|offset| first.get().checked_add(offset))
                        .and_then(ValueId::new)
                        .ok_or_else(|| {
                            fault(
                                site,
                                "static erased reference namespace exceeds its coordinate width",
                            )
                        })?;
                    scalars.push((id, scalar));
                }
            }
        } else if signature.is_erased(position) && matches!(value_type, ValueType::Record(_)) {
            // An erased by-value record is a proof formal with no place or scalar IDs.
        } else {
            // Predicates name the stored carrier. The complete signature keeps
            // the arithmetic policy which controls operations over that value.
            let scalar = value_type
                .scalar()
                .ok_or_else(|| fault(site, "static value formal has no exact scalar type"))?;
            module
                .execution
                .callables
                .validate_scalar_type(scalar)
                .map_err(|detail| fault(site, detail))?;
            scalars.push((
                values[position].ok_or_else(|| {
                    fault(site, "static scalar formal lost its exact value identity")
                })?,
                scalar,
            ));
        }
        if let ValueType::Record(record) = value_type
            && module
                .types
                .structural_types
                .iter()
                .all(|declared| declared.id != *record)
        {
            return Err(fault(
                site,
                "static signature names an undeclared structural carrier",
            ));
        }
    }
    match signature.result {
        Some(ValueType::Scalar(scalar)) => {
            module
                .execution
                .callables
                .validate_scalar_type(scalar)
                .map_err(|detail| fault(site, detail))?;
            let relevant = signature
                .parameters
                .iter()
                .enumerate()
                .filter(|(position, value)| {
                    value.is_value()
                        && !signature.is_erased(*position)
                        && !signature.is_place(*position)
                })
                .count();
            let result = u64::try_from(relevant)
                .ok()
                .and_then(|zero_based| zero_based.checked_add(1))
                .and_then(ValueId::new)
                .ok_or_else(|| {
                    fault(site, "static result namespace exceeds its coordinate width")
                })?;
            scalars.push((result, scalar));
        }
        Some(ValueType::Record(record)) => {
            if module
                .types
                .structural_types
                .iter()
                .all(|declared| declared.id != record)
            {
                return Err(fault(site, "static result carrier is undeclared"));
            }
            let result = u64::try_from(places.len())
                .ok()
                .and_then(|zero_based| zero_based.checked_add(1))
                .and_then(PlaceId::new)
                .ok_or_else(|| {
                    fault(
                        site,
                        "static result place namespace exceeds its coordinate width",
                    )
                })?;
            places.push((result, StructuralPlaceKind::Result));
        }
        // An abstract result is opaque exactly like an abstract input above:
        // it supplies no observable scalar, so a predicate naming `result`
        // still fails scope validation below and the schema is refused.
        Some(ValueType::Rigid(rigid)) if rigid.0 >= abstract_types => {
            return Err(fault(site, "abstract schema result has no declared type"));
        }
        Some(ValueType::Rigid(_)) => {}
        None => {}
    }
    PropositionContext::from_value_types_and_places(scalars, places).map_err(|_| {
        fault(
            site,
            "static declaration has conflicting formal/result identities",
        )
    })
}

fn check_service_limit(
    site: RefusalSite,
    required: &StaticServiceCeiling,
    concrete: &[ServiceId],
    open: bool,
) -> Checked<()> {
    check_named_service_limit(site, required, concrete, open, |_| None)
}

fn check_named_service_limit<'name>(
    site: RefusalSite,
    required: &StaticServiceCeiling,
    concrete: &[ServiceId],
    open: bool,
    names: impl FnOnce(ServiceId) -> Option<(&'name str, &'name str)>,
) -> Checked<()> {
    if let StaticServiceCeiling::Closed(ceiling) = required {
        if open {
            return Err(Refusal::at(
                RefusalReason::Conflict,
                site,
                "an open callback dependency cannot establish the static requirement's finite service ceiling",
            ));
        }
        if let Some(&service) = concrete
            .iter()
            .find(|service| ceiling.binary_search(service).is_err())
        {
            let mut detail =
                "implementation exceeds the static requirement's authored service ceiling"
                    .to_owned();
            if let Some((implementation, contributor)) = names(service) {
                detail.push_str(&format!(
                    ", its call of `{implementation}` contributes `{contributor}`"
                ));
            }
            return Err(Refusal::at(RefusalReason::Conflict, site, detail));
        }
    }
    Ok(())
}

/// The check form retains a generic body's fixed crash routes. A callback
/// with an open crash requirement can add routes when it is selected. Never
/// use that body's fixed rows alone to prove a closed receiving requirement.
fn check_deferred_callback_crashes(
    elaboration: &Elaboration,
    site: RefusalSite,
    application: &terminal_psi::static_reach::StaticReachArgument,
    required: &CallableHeader,
) -> Checked<()> {
    if required.crash_policy == CallableCrashPolicy::Open {
        return Ok(());
    }
    let mut covered_causes = SmallKeySet::default();
    for route in &required.proof.crash_routes {
        if route
            .alternatives
            .contains(&terminal_psi::CrashRouteGuard::Truth)
        {
            covered_causes.insert(route.cause);
        }
    }
    let mut pending = vec![application];
    while let Some(application) = pending.pop() {
        let arguments_lookup = ReachArgumentLookup::new(&application.arguments);
        let parameters = &elaboration.static_reach_parameters;
        let first = parameters.partition_point(|row| row.owner < application.selected);
        for parameter in parameters[first..]
            .iter()
            .take_while(|row| row.owner == application.selected)
        {
            let requirement = elaboration
                .module
                .machine(parameter.requirement)
                .ok_or_else(|| {
                    fault(
                        site,
                        "generic callback lost its originating crash requirement",
                    )
                })?;
            if requirement.contract.declared_crash_routes.is_some() {
                // Its authored routes already contribute through the body. Its
                // own refinement question checks the nested selection.
                continue;
            }
            let actual = arguments_lookup.find(parameter.parameter, parameter.requirement);
            let Some(actual) = actual else {
                return Err(Refusal::at(
                    RefusalReason::ForeignIdentity,
                    site,
                    "an open crash dependency has no supplied callback application",
                ));
            };
            let selected = elaboration
                .module
                .machine(actual.selected)
                .ok_or_else(|| fault(site, "nested callback lost its selected crash contract"))?;
            if matches!(
                elaboration
                    .static_conformances
                    .get(actual.conformance as usize)
                    .map(|question| question.implementation),
                Some(StaticImplementation::Parameter(_))
            ) && selected.contract.declared_crash_routes.is_none()
            {
                return Err(Refusal::at(
                    RefusalReason::Conflict,
                    site,
                    "a forwarded open crash dependency cannot establish a finite crash requirement",
                ));
            }
            if selected
                .contract
                .crash_routes
                .iter()
                .any(|route| !covered_causes.contains(route.cause))
            {
                return Err(Refusal::at(
                    RefusalReason::Conflict,
                    site,
                    "the nested callback's crash routes need coverage at its invocation",
                ));
            }
            if selected.declaration.is_none() {
                pending.push(actual);
            }
        }
    }
    Ok(())
}

/// An executable body supplies its published contract. A generic checking
/// body supplies a contract only for its selected application, after the
/// call's own arguments have been substituted into its reach dependencies.
fn machine_operations<'a>(
    elaboration: &'a Elaboration,
    site: RefusalSite,
    body: &terminal_psi::TerminalMachine,
    argument: Option<&terminal_psi::static_reach::StaticReachArgument>,
    question: &terminal_check_tables::contracts::StaticConformanceQuestion,
) -> Checked<CallableOperationalView<'a>> {
    let limit = &question.envelope.service_reach;
    let check_reach = |services: &[ServiceId], open| {
        check_named_service_limit(site, limit, services, open, |service| {
            Some((
                &elaboration.names.get(body.id)?.machine,
                elaboration.service_display_name(service)?,
            ))
        })
    };
    if body.declaration.is_some() {
        let runtime = elaboration
            .module
            .execution
            .callables
            .machine_envelope(body.id)
            .ok_or_else(|| {
                fault(
                    site,
                    "static implementation lost its published operational contract",
                )
            })?;
        check_reach(&runtime.service_reach, false)?;
        return Ok(CallableOperationalView::from(runtime));
    }
    let generic = elaboration
        .generic_callable_declarations
        .binary_search_by_key(&body.id, |declaration| declaration.machine)
        .ok()
        .map(|index| &elaboration.generic_callable_declarations[index])
        .ok_or_else(|| fault(site, "static conformance names no genuine checked body"))?;
    if question.provider.is_some() {
        return Err(fault(
            site,
            "a generic checking body is not an executable provider",
        ));
    }
    let argument = argument
        .filter(|argument| argument.selected == body.id)
        .ok_or_else(|| fault(site, "generic callback lost its selecting application"))?;
    check_deferred_callback_crashes(elaboration, site, argument, &question.required)?;
    let summary = |machine| {
        elaboration
            .static_reach_summaries
            .binary_search_by_key(&machine, |row| row.machine)
            .ok()
            .map(|index| &elaboration.static_reach_summaries[index].term)
    };
    let reach =
        terminal_semantics::static_reach::substitute(&generic.reach, &argument.arguments, summary)
            .map_err(|reason| fault(site, reason))?;
    check_reach(&reach.concrete, !reach.parameters.is_empty())?;
    Ok(operational(&generic.envelope))
}

const STATIC_CONTRACT_INLINE_THRESHOLD: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

fn static_key_hash<K: std::hash::Hash>(key: &K) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(key) as usize
}

struct SmallKeySet<K> {
    items: Vec<K>,
    slots: Vec<u32>, // Empty while `items.len() <= STATIC_CONTRACT_INLINE_THRESHOLD`; power-of-two open-addressed table above it.
}

impl<K> Default for SmallKeySet<K> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<K: Copy + Eq + std::hash::Hash> SmallKeySet<K> {
    fn from_slice(slice: &[K]) -> Self {
        let mut set = Self {
            items: slice.to_vec(),
            slots: Vec::new(),
        };
        if set.items.len() > STATIC_CONTRACT_INLINE_THRESHOLD {
            let capacity = set
                .items
                .len()
                .saturating_mul(2)
                .max(STATIC_CONTRACT_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            set.rebuild_slots(capacity);
        }
        set
    }

    fn place_slot(slots: &mut [u32], key: K, entry_index: usize) {
        let entry_slot = u32::try_from(entry_index).expect("small key set exceeded u32 limit");
        assert!(entry_slot != EMPTY_SLOT, "small key set exceeded u32 limit");
        let mask = slots.len() - 1;
        let mut slot_position = static_key_hash(&key) & mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = entry_slot;
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        for (entry_index, &item) in self.items.iter().enumerate() {
            Self::place_slot(&mut slots, item, entry_index);
        }
        self.slots = slots;
    }

    fn contains(&self, key: K) -> bool {
        if self.slots.is_empty() {
            return self.items.contains(&key);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = static_key_hash(&key) & mask;
        loop {
            let entry_slot = self.slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return false;
            }
            if self.items[entry_slot as usize] == key {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, key: K) -> bool {
        if self.contains(key) {
            return false;
        }
        let entry_index = self.items.len();
        self.items.push(key);
        let item_count = self.items.len();
        if item_count <= STATIC_CONTRACT_INLINE_THRESHOLD {
            return true;
        }
        if self.slots.is_empty() {
            let capacity = item_count
                .saturating_mul(2)
                .max(STATIC_CONTRACT_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_slots(capacity);
        } else if item_count.saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            let capacity = self.slots.len().saturating_mul(2);
            self.rebuild_slots(capacity);
        } else {
            Self::place_slot(&mut self.slots, key, entry_index);
        }
        true
    }
}

struct ReachArgumentLookup<'a> {
    arguments: &'a [terminal_psi::static_reach::StaticReachArgument],
    slots: Vec<u32>, // Empty for linear scan <= 16 entries; first-match open-addressed index above it.
}

impl<'a> ReachArgumentLookup<'a> {
    fn new(arguments: &'a [terminal_psi::static_reach::StaticReachArgument]) -> Self {
        if arguments.len() <= STATIC_CONTRACT_INLINE_THRESHOLD {
            return Self {
                arguments,
                slots: Vec::new(),
            };
        }
        let capacity = arguments
            .len()
            .saturating_mul(2)
            .max(STATIC_CONTRACT_INLINE_THRESHOLD * 2)
            .next_power_of_two();
        let mask = capacity - 1;
        let mut slots: Vec<u32> = vec![EMPTY_SLOT; capacity];
        for (argument_index, argument) in arguments.iter().enumerate() {
            let argument_slot =
                u32::try_from(argument_index).expect("reach argument lookup exceeded u32 limit");
            assert!(
                argument_slot != EMPTY_SLOT,
                "reach argument lookup exceeded u32 limit"
            );
            let key = (argument.parameter, argument.requirement);
            let mut slot_position = static_key_hash(&key) & mask;
            loop {
                let existing_slot = slots[slot_position];
                if existing_slot == EMPTY_SLOT {
                    slots[slot_position] = argument_slot;
                    break;
                }
                let existing = &arguments[existing_slot as usize];
                if existing.parameter == argument.parameter
                    && existing.requirement == argument.requirement
                {
                    break;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        Self { arguments, slots }
    }

    fn find(
        &self,
        parameter: u32,
        requirement: MachineId,
    ) -> Option<&'a terminal_psi::static_reach::StaticReachArgument> {
        if self.slots.is_empty() {
            return self
                .arguments
                .iter()
                .find(|actual| actual.parameter == parameter && actual.requirement == requirement);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = static_key_hash(&(parameter, requirement)) & mask;
        loop {
            let argument_slot = self.slots[slot_position];
            if argument_slot == EMPTY_SLOT {
                return None;
            }
            let actual = &self.arguments[argument_slot as usize];
            if actual.parameter == parameter && actual.requirement == requirement {
                return Some(actual);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }
}

struct BinderRenamingLookup<'a> {
    entries: &'a [((u32, u32), (u32, u32))],
    slots: Vec<u32>, // Empty for linear scan <= 16 entries; first-match open-addressed index above it.
}

impl<'a> BinderRenamingLookup<'a> {
    fn new(entries: &'a [((u32, u32), (u32, u32))]) -> Self {
        if entries.len() <= STATIC_CONTRACT_INLINE_THRESHOLD {
            return Self {
                entries,
                slots: Vec::new(),
            };
        }
        let capacity = entries
            .len()
            .saturating_mul(2)
            .max(STATIC_CONTRACT_INLINE_THRESHOLD * 2)
            .next_power_of_two();
        let mask = capacity - 1;
        let mut slots: Vec<u32> = vec![EMPTY_SLOT; capacity];
        for (entry_index, &(from, _)) in entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("binder renaming lookup exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "binder renaming lookup exceeded u32 limit"
            );
            let mut slot_position = static_key_hash(&from) & mask;
            loop {
                let existing_slot = slots[slot_position];
                if existing_slot == EMPTY_SLOT {
                    slots[slot_position] = entry_slot;
                    break;
                }
                if entries[existing_slot as usize].0 == from {
                    break;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        Self { entries, slots }
    }

    fn find(&self, from: (u32, u32)) -> Option<(u32, u32)> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .find(|(candidate, _)| *candidate == from)
                .map(|(_, to)| *to);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = static_key_hash(&from) & mask;
        loop {
            let entry_slot = self.slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let (candidate, to) = self.entries[entry_slot as usize];
            if candidate == from {
                return Some(to);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }
}

struct ForwardedBinderLookup<'a> {
    selections_by_conformance: Vec<
        Option<(
            &'a terminal_psi::static_reach::StaticReachApplication,
            &'a terminal_psi::static_reach::StaticReachArgument,
        )>,
    >, // Indexed by `argument.conformance` ordinal into `elaboration.static_conformances`.
    forwarded_by_call: Vec<(
        (MachineId, semantic_vocabulary::InvocationSite),
        (u32, u32),
        (u32, u32),
    )>, // Sorted by `(caller, site)` for binary-search slice lookup.
}

impl<'a> ForwardedBinderLookup<'a> {
    fn new(elaboration: &'a Elaboration) -> Self {
        let mut selections_by_conformance = vec![None; elaboration.static_conformances.len()];
        let mut pending = elaboration
            .static_reach_applications
            .iter()
            .flat_map(|call| call.arguments.iter().map(move |argument| (call, argument)))
            .collect::<Vec<_>>();
        while let Some((call, argument)) = pending.pop() {
            if let Some(slot) = selections_by_conformance.get_mut(argument.conformance as usize) {
                slot.get_or_insert((call, argument));
            }
            pending.extend(argument.arguments.iter().map(|nested| (call, nested)));
        }
        let mut forwarded_by_call: Vec<_> = elaboration
            .forwarded_binders()
            .into_iter()
            .map(|(caller, site, from, to)| ((caller, site), from, to))
            .collect();
        forwarded_by_call.sort_by_key(|(call_key, ..)| *call_key);
        Self {
            selections_by_conformance,
            forwarded_by_call,
        }
    }

    fn forwarded_for_call(
        &self,
        caller: MachineId,
        site: semantic_vocabulary::InvocationSite,
    ) -> &[(
        (MachineId, semantic_vocabulary::InvocationSite),
        (u32, u32),
        (u32, u32),
    )] {
        let key = (caller, site);
        let start = self
            .forwarded_by_call
            .partition_point(|(call_key, ..)| *call_key < key);
        let end = self.forwarded_by_call[start..]
            .partition_point(|(call_key, ..)| *call_key == key)
            + start;
        &self.forwarded_by_call[start..end]
    }
}

pub(crate) fn admit(elaboration: &Elaboration) -> Checked<()> {
    if elaboration.static_schemas.is_empty() && elaboration.static_conformances.is_empty() {
        return Ok(());
    }
    let module = &elaboration.module;
    let services = crate::ceilings::ServiceIndex::new(module);
    let mut bound = SmallKeySet::default();
    let generic_binders = SmallKeySet::from_slice(&elaboration.generic_binders);
    let mut requirement_machines = arena::IdSet::new();
    for &machine in &elaboration.requirements {
        requirement_machines.insert(machine);
    }
    let mut schema_requirements = SmallKeySet::default();
    for schema in &elaboration.static_schemas {
        for requirement in &schema.requirements {
            schema_requirements.insert((schema.declaration, requirement.declaration));
        }
    }
    let mut instances = arena::IdSet::new();
    for schema in &elaboration.static_schemas {
        let site = RefusalSite::Declaration(schema.declaration);
        for binding in &schema.bindings {
            if !binding.parameter.is_valid()
                || !binding.owner.is_valid()
                || binding.application.is_empty()
                || bound.contains(binding.parameter)
                || !generic_binders.contains(binding.parameter)
            {
                return Err(fault(
                    site,
                    "static record has an invalid, repeated or unquantified binder account",
                ));
            }
            bound.insert(binding.parameter);
            let mut members = SmallKeySet::default();
            for member in &binding.members {
                if member.application.is_empty()
                    || !member.signature.is_valid()
                    || members.contains(member.requirement)
                    || !schema_requirements.contains((member.declaring_trait, member.requirement))
                {
                    return Err(fault(
                        site,
                        "static record member escapes its complete originating schema",
                    ));
                }
                members.insert(member.requirement);
                let mut seen = Vec::new();
                for instance in &member.instances {
                    // One generic body applied at two types reads the member
                    // once at each, so the instance's own header is part of
                    // what makes it distinct.
                    let header = elaboration.module.machine(instance.machine).map(|machine| {
                        (
                            machine
                                .contract
                                .parameters
                                .iter()
                                .map(|parameter| parameter.scalar_type)
                                .collect::<Vec<_>>(),
                            machine
                                .contract
                                .structural_parameters
                                .iter()
                                .map(|parameter| parameter.structural_type)
                                .collect::<Vec<_>>(),
                            &machine.contract.result,
                        )
                    });
                    let key = (instance.signature, &instance.arguments, header);
                    if instances.contains(instance.machine)
                        || seen.contains(&key)
                        || !instance.signature.is_valid()
                        || !requirement_machines.contains(instance.machine)
                        || elaboration.machines.get(instance.machine) != Some(&instance.signature)
                        || elaboration.value_arguments.get(instance.machine)
                            != Some(&instance.arguments)
                        || !elaboration
                            .module
                            .machine(instance.machine)
                            .is_some_and(|machine| machine.blocks.is_empty())
                    {
                        return Err(fault(
                            site,
                            "static record requirement instance changes its binder, arguments or logical callable",
                        ));
                    }
                    instances.insert(instance.machine);
                    seen.push(key);
                }
            }
        }
        for requirement in &schema.requirements {
            let site = RefusalSite::Declaration(requirement.declaration);
            // A template requirement's open signature is checked once in its
            // own generic check form; here it contributes only its envelope.
            let Some(signature) = &requirement.signature else {
                check_envelope(&services, site, &requirement.envelope, None)?;
                continue;
            };
            let context = schema_context(module, site, signature, requirement.abstract_types)?;
            for proposition in signature.requires.iter().chain(&signature.ensures) {
                context.validate(proposition).map_err(|_| {
                    fault(
                        site,
                        "static declaration predicate escapes its exact typed formal/result scope",
                    )
                })?;
            }
            if let terminal_check_tables::contracts::CrashCeiling::Authored(routes) =
                &signature.crashes
            {
                for guard in routes.iter().flat_map(|route| &route.alternatives) {
                    if let terminal_psi::CrashRouteGuard::Predicate(predicate) = guard {
                        context.validate(predicate.proposition()).map_err(|_| {
                            fault(site, "static crash guard escapes its invocation scope")
                        })?;
                    }
                }
            }
            check_envelope(&services, site, &requirement.envelope, Some(signature))?;
        }
    }
    // Retain the precise source application for generic callback questions.
    // Ordinals are shared with reach substitution; a question cannot acquire
    // two different tuples just because both select the same machine.
    let mut selections = vec![None; elaboration.static_conformances.len()];
    if !elaboration.generic_callable_declarations.is_empty() {
        let mut pending = elaboration
            .static_reach_applications
            .iter()
            .flat_map(|call| &call.arguments)
            .collect::<Vec<_>>();
        while let Some(argument) = pending.pop() {
            let slot = selections
                .get_mut(argument.conformance as usize)
                .ok_or_else(|| {
                    fault(
                        argument.selected,
                        "static callback lost its refinement question",
                    )
                })?;
            if slot
                .replace(argument)
                .is_some_and(|previous| previous != argument)
            {
                return Err(fault(
                    argument.selected,
                    "static callback refinement has conflicting applications",
                ));
            }
            pending.extend(&argument.arguments);
        }
    }
    let forwarded = elaboration
        .static_conformances
        .iter()
        .any(|question| {
            matches!(
                question.implementation,
                StaticImplementation::Parameter(_) | StaticImplementation::Requirement(_)
            )
        })
        .then(|| requirement_declarations(elaboration))
        .transpose()?;
    let forwarded_binder_lookup = elaboration
        .static_conformances
        .iter()
        .any(|question| matches!(question.implementation, StaticImplementation::Parameter(_)))
        .then(|| ForwardedBinderLookup::new(elaboration));
    for (index, question) in elaboration.static_conformances.iter().enumerate() {
        let site = RefusalSite::Declaration(question.declaration);
        if question.application.is_empty() {
            return Err(fault(
                site,
                "static conformance lost its exact applied declaration identity",
            ));
        }
        check_envelope(&services, site, &question.envelope, None)?;
        let (supplied, operations) = match question.implementation {
            StaticImplementation::Machine(id) => {
                let body = module
                    .machine(id)
                    .filter(|body| !body.blocks.is_empty())
                    .ok_or_else(|| {
                        fault(site, "static conformance names no genuine checked body")
                    })?;
                (
                    CallableContractView {
                        parameter_order: &body.parameter_order,
                        scalar_parameters: &body.parameters,
                        structural_parameters: &body.structural_parameters,
                        result: &body.result,
                        proof: &body.contract,
                        evidence_owner: Some(terminal_psi::EvidenceCallableOwner::Machine(id)),
                        crash_policy: CallableCrashPolicy::Closed,
                    },
                    machine_operations(elaboration, site, body, selections[index], question)?,
                )
            }
            StaticImplementation::Parameter(parameter) => {
                if question.provider.is_some()
                    || elaboration
                        .static_reach_parameters
                        .binary_search(&parameter)
                        .is_err()
                {
                    return Err(fault(
                        site,
                        "forwarded callback has no originating parameter",
                    ));
                }
                let source = forwarded
                    .as_ref()
                    .and_then(|rows| rows.get(parameter.requirement))
                    .and_then(|row| *row)
                    .ok_or_else(|| fault(site, "forwarded callback lost its source requirement"))?;
                let instance = source.instance.as_ref().ok_or_else(|| {
                    fault(site, "forwarded callback lost its applied source header")
                })?;
                match &source.envelope.service_reach {
                    StaticServiceCeiling::Open => {
                        check_service_limit(site, &question.envelope.service_reach, &[], true)?
                    }
                    StaticServiceCeiling::Closed(services) => check_service_limit(
                        site,
                        &question.envelope.service_reach,
                        services,
                        false,
                    )?,
                }
                (view(&instance.header), operational(&source.envelope))
            }
            StaticImplementation::Requirement(requirement) => {
                if question.provider.is_some() {
                    return Err(fault(
                        site,
                        "method callback conformance cannot register a provider candidate",
                    ));
                }
                let source = forwarded
                    .as_ref()
                    .and_then(|rows| rows.get(requirement))
                    .and_then(|row| *row)
                    .ok_or_else(|| {
                        fault(
                            site,
                            "method callback conformance lost its supplying public requirement",
                        )
                    })?;
                let instance = source.instance.as_ref().ok_or_else(|| {
                    fault(
                        site,
                        "method callback conformance lost its applied source header",
                    )
                })?;
                match &source.envelope.service_reach {
                    StaticServiceCeiling::Open => {
                        check_service_limit(site, &question.envelope.service_reach, &[], true)?
                    }
                    StaticServiceCeiling::Closed(services) => check_service_limit(
                        site,
                        &question.envelope.service_reach,
                        services,
                        false,
                    )?,
                }
                (view(&instance.header), operational(&source.envelope))
            }
            StaticImplementation::Native { source, candidate } => {
                let candidate = elaboration
                    .external_provider_candidates
                    .get(candidate)
                    .filter(|candidate| {
                        candidate.source == source
                            && module
                                .interfaces
                                .external_providers
                                .contains(&candidate.conformance)
                    })
                    .ok_or_else(|| {
                        fault(
                            site,
                            "static conformance lost its checked native declaration",
                        )
                    })?;
                let envelope = &candidate.supplied_envelope;
                check_service_limit(
                    site,
                    &question.envelope.service_reach,
                    &envelope.service_reach,
                    false,
                )?;
                (
                    view(&candidate.supplied),
                    CallableOperationalView::from(envelope),
                )
            }
        };
        let header = captured::checking_header(elaboration, question, supplied)?;
        let header = forwarded_binder_header(
            elaboration,
            forwarded_binder_lookup.as_ref(),
            question,
            index,
            header,
        );
        // A requirement's progress premises are its contract's
        // `termination_premises` (termination.md, "Opaque progress
        // profiles"); a selection may need only premises it publishes.
        let required_termination = required_progress(&question.envelope.termination, &header)
            .map_err(|detail| fault(site, detail))?;
        callable_operational_refines(
            CallableOperationalView {
                termination: &required_termination,
                ..operational(&question.envelope)
            },
            operations,
        )
        .map_err(|detail| Refusal::at(RefusalReason::Conflict, site, detail))?;
        let required = view(&header);
        let context =
            contract_refinement_context(required).map_err(|detail| fault(site, detail))?;
        let declarations = declarations(&header);
        let goals = contract_refinement_goals(module, required, supplied)
            .map_err(|detail| fault(site, detail))?;
        for (position, goal) in goals.iter().enumerate() {
            let obligation = u64::try_from(position)
                .ok()
                .and_then(|zero_based| zero_based.checked_add(1))
                .and_then(ObligationId::new)
                .ok_or_else(|| {
                    fault(
                        site,
                        "static refinement obligation namespace exceeds its coordinate width",
                    )
                })?;
            crate::derive_contract_obligation(
                site,
                &context,
                obligation,
                &goal.proposition,
                &declarations,
                &mut Default::default(),
            )
            .map_err(|mut refused| {
                if let StaticImplementation::Machine(id) = question.implementation
                    && let Some(names) = elaboration.names.get(id)
                {
                    let bound = match goal.kind {
                        CallableRefinementGoalKind::Input => "input precondition",
                        CallableRefinementGoalKind::NormalOutput => "normal return guarantee",
                        CallableRefinementGoalKind::GuardedOutput { .. } => {
                            "conditional return guarantee"
                        }
                        CallableRefinementGoalKind::Crash { .. } => "crash guarantee",
                    };
                    if matches!(goal.kind, CallableRefinementGoalKind::Input)
                        && let Some((_, method)) = names.machine.rsplit_once("::")
                        && let Some(clause) = names.requires.get(position)
                    {
                        let rendered = names.authored(clause);
                        refused.detail = format!(
                            "cannot prove the {bound} of `{method}`: cannot prove that requirement `{method}` implies `{rendered}` required by implementation `{}` ({})",
                            names.machine, refused.detail
                        )
                        .into_boxed_str();
                    } else {
                        refused.detail = format!(
                            "cannot prove the {bound} of `{}`: {}",
                            names.machine, refused.detail
                        )
                        .into_boxed_str();
                    }
                    refused.source_span = names.declared;
                }
                refused
            })?;
        }
    }
    Ok(())
}

/// A generic body that forwards its own record binder to a callee's binder
/// supplies the callee's requirement with the forwarded binder's members.
/// The callee's requirement row names its own binder's operations, so read it
/// with that binder renamed to the forwarded one before comparing: a law the
/// callee requires of its binder is then the same law over the caller's.
fn forwarded_binder_header<'a>(
    elaboration: &Elaboration,
    lookup: Option<&ForwardedBinderLookup<'_>>,
    question: &terminal_check_tables::contracts::StaticConformanceQuestion,
    index: usize,
    header: std::borrow::Cow<'a, CallableHeader>,
) -> std::borrow::Cow<'a, CallableHeader> {
    let StaticImplementation::Parameter(parameter) = question.implementation else {
        return header;
    };
    let Some(lookup) = lookup else {
        return header;
    };
    // The call that supplies this question names the callee's requirement row.
    let Some((call, argument)) = lookup
        .selections_by_conformance
        .get(index)
        .copied()
        .flatten()
    else {
        return header;
    };
    let Some(own) = elaboration.binder_renaming(argument.requirement, parameter.requirement) else {
        return header;
    };
    // The row also names the callee's other binders, which the same call
    // forwards from the caller's.
    let mut renamed = vec![own];
    let mut seen_from = SmallKeySet::default();
    seen_from.insert(own.0);
    for &(_, from, to) in lookup.forwarded_for_call(call.caller, call.site) {
        if seen_from.insert(from) {
            renamed.push((from, to));
        }
    }
    let renaming_lookup = BinderRenamingLookup::new(&renamed);
    let mut header = header.into_owned();
    let proof = &mut header.proof;
    for proposition in proof
        .requires
        .iter_mut()
        .chain(&mut proof.source_checked_requires)
        .chain(
            proof
                .ensures
                .iter_mut()
                .map(|clause| &mut clause.proposition),
        )
        .chain(
            proof
                .outcome_specific_ensures
                .iter_mut()
                .map(|ensure| &mut ensure.proposition),
        )
    {
        rename_binders_with_lookup(proposition, &renaming_lookup);
    }
    std::borrow::Cow::Owned(header)
}

/// A generic call that forwards the caller's own record binders to the
/// callee's states the callee's clauses over the forwarded binders. Record,
/// per call site, each callee binder renamed to the caller binder it receives,
/// so a call's `requires` and `ensures` name the binders the caller's facts
/// name.
pub(crate) fn forward_binder_suppliers(elaboration: &mut Elaboration) {
    forward_binder_suppliers_with_restore(elaboration, None);
}

pub(crate) fn forward_binder_suppliers_with_restore(
    elaboration: &mut Elaboration,
    mut restore: Option<&mut Vec<(MachineId, usize)>>,
) {
    let forwarded = elaboration.forwarded_binders();
    if forwarded.len() <= STATIC_CONTRACT_INLINE_THRESHOLD {
        for (caller, site, from, to) in forwarded {
            if let Some(tables) = elaboration.tables.machines.get_mut(caller)
                && !tables.forwarded_suppliers.contains(&(site, from, to))
            {
                if let Some(log) = restore.as_deref_mut() {
                    log.push((caller, tables.forwarded_suppliers.len()));
                }
                tables.forwarded_suppliers.push((site, from, to));
            }
        }
        return;
    }
    let mut seen = SmallKeySet::default();
    for (caller, site, from, to) in forwarded {
        if !seen.insert((caller, site, from, to)) {
            continue;
        }
        if let Some(tables) = elaboration.tables.machines.get_mut(caller) {
            if let Some(log) = restore.as_deref_mut() {
                log.push((caller, tables.forwarded_suppliers.len()));
            }
            tables.forwarded_suppliers.push((site, from, to));
        }
    }
}

/// `proposition` with every callee binder that `site` forwards renamed to
/// the caller binder it receives.
pub(crate) fn forwarded_at_site(
    tables: &terminal_check_tables::MachineTables,
    site: semantic_vocabulary::InvocationSite,
    proposition: &semantic_vocabulary::Proposition,
) -> semantic_vocabulary::Proposition {
    let mut renamed = proposition.clone();
    let at_site: Vec<_> = tables
        .forwarded_suppliers
        .iter()
        .filter(|(at, ..)| *at == site)
        .map(|(_, from, to)| (*from, *to))
        .collect();
    if !at_site.is_empty() {
        rename_binders(&mut renamed, &at_site);
    }
    renamed
}

/// Rename each abstract supplier `from` to its `to`, at once, in every
/// Identity of `proposition`. A clause names a binder's operations only
/// through Identity applications.
fn rename_binders(
    proposition: &mut semantic_vocabulary::Proposition,
    renamed: &[((u32, u32), (u32, u32))],
) {
    let lookup = BinderRenamingLookup::new(renamed);
    rename_binders_with_lookup(proposition, &lookup);
}

fn rename_binders_with_lookup(
    proposition: &mut semantic_vocabulary::Proposition,
    lookup: &BinderRenamingLookup<'_>,
) {
    use semantic_vocabulary::{ClauseDeclaration, ClauseOperand, Proposition};
    match proposition {
        Proposition::DeclarationIdentity(identity) => {
            for value in &mut identity.values {
                if let ClauseOperand::Application {
                    declaration: ClauseDeclaration::Source { supplier, .. },
                    ..
                } = &mut value.operand
                    && let Some(from) = *supplier
                    && let Some(to) = lookup.find(from)
                {
                    *supplier = Some(to);
                }
            }
        }
        Proposition::IsMere(inner) | Proposition::Boxed(inner) | Proposition::Squash(inner) => {
            rename_binders_with_lookup(inner, lookup)
        }
        Proposition::Universal { body, .. } => rename_binders_with_lookup(body, lookup),
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            for part in parts {
                rename_binders_with_lookup(part, lookup);
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            rename_binders_with_lookup(premise, lookup);
            rename_binders_with_lookup(conclusion, lookup);
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {}
    }
}

/// Form the final catalog once, after the complete compilation discharged
/// supplied-body witnesses and this owner proved its static questions.
/// Candidate retention supplies metadata and creates no invocation edge.
pub(crate) fn publish(elaboration: &mut Elaboration) -> Checked<()> {
    admit(elaboration)?;
    let module = &mut elaboration.module;
    if !module.interfaces.provider_candidates.is_empty() {
        return Err(fault(
            RefusalSite::Program,
            "static provider candidates were already published",
        ));
    }
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let mut candidates = std::mem::take(&mut elaboration.provider_candidate_intents);
    for question in &elaboration.static_conformances {
        let Some(source) = &question.provider else {
            continue;
        };
        let StaticImplementation::Machine(id) = question.implementation else {
            return Err(fault(
                RefusalSite::Declaration(question.declaration),
                "static provider candidate is not an executable declaration",
            ));
        };
        let body = module
            .machine(id)
            .ok_or_else(|| fault(id, "static provider body disappeared after admission"))?;
        let boundary = module.boundary_machine(source.boundary).ok_or_else(|| {
            fault(
                id,
                "static provider requirement disappeared after admission",
            )
        })?;
        let required_content =
            terminal_psi::BoundaryContentGuarantee::from_contract(&question.required.proof)
                .map_err(|reason| fault(id, reason))?;
        let conservation = boundary
            .content_guarantees
            .iter()
            .filter(|row| matches!(row, terminal_psi::BoundaryContentGuarantee::Conservation(_)));
        let required_scalar_ensures: Vec<&semantic_vocabulary::Proposition> = question
            .required
            .proof
            .ensures
            .iter()
            .map(|clause| &clause.proposition)
            .filter(|row| {
                !matches!(
                    row,
                    semantic_vocabulary::Proposition::ContentConservation(_)
                )
            })
            .collect();
        let scalar_ensures_match = boundary
            .scalar_ensures
            .iter()
            .all(|clause| required_scalar_ensures.contains(&clause))
            && required_scalar_ensures
                .iter()
                .all(|clause| boundary.scalar_ensures.contains(clause));
        if conservation.ne(&required_content)
            || boundary.parameter_order != question.required.parameter_order
            || boundary.scalar_parameters
                != question
                    .required
                    .scalar_parameters
                    .iter()
                    .map(|formal| formal.scalar_type)
                    .collect::<Vec<_>>()
            || boundary.structural_parameters != question.required.structural_parameters
            || boundary.scalar_requires != question.required.proof.requires
            || !scalar_ensures_match
            || boundary.membership_requires != question.required.proof.membership_requires
            || boundary.membership_ensures != question.required.proof.membership_ensures
            || boundary.crash_routes != question.required.proof.crash_routes
            || question.required.crash_policy != CallableCrashPolicy::Closed
            || !match (&boundary.result, &question.required.result) {
                (
                    terminal_psi::BoundaryMachineResult::Unit,
                    terminal_psi::TerminalMachineResult::Unit,
                ) => true,
                (
                    terminal_psi::BoundaryMachineResult::Scalar(expected),
                    terminal_psi::TerminalMachineResult::Scalar(actual),
                ) => *expected == actual.value_type(),
                (
                    terminal_psi::BoundaryMachineResult::Structural(expected),
                    terminal_psi::TerminalMachineResult::Structural(actual),
                ) => {
                    expected.structural_type == actual.structural_type
                        && expected.multiplicity == actual.multiplicity
                        && expected.qualifications == actual.qualifications
                        && expected.projected_qualifications == actual.projected_qualifications
                        && actual.reference_sources.is_empty()
                }
                _ => false,
            }
        {
            return Err(fault(
                id,
                "static provider publication changes its proved required header",
            ));
        }
        let declared = body
            .declaration
            .as_ref()
            .ok_or_else(|| fault(id, "static provider body lost its checked declaration"))?;
        if !identities
            .text(source.declaration.identity())
            .is_some_and(|identity| !identity.is_empty())
            || source.source_requirement.is_empty()
            || source.source_candidate.is_empty()
            || source.provider_identity.is_empty()
            || question.application.is_empty()
        {
            return Err(fault(
                id,
                "static provider lost an exact source or application identity",
            ));
        }
        let declaration = source.declaration.identity();
        let application = if boundary.kind == terminal_psi::BoundaryRequirementKind::Trait {
            identities.intern(&question.application)
        } else {
            terminal_psi::TerminalIdentityIndex::ABSENT
        };
        candidates.push(terminal_psi::ProviderCandidateConformance {
            boundary: source.boundary,
            requirement_identity: boundary.identity,
            source_requirement_identity: identities.intern(&source.source_requirement),
            declaration_application: application,
            receiving_application: application,
            receiving_region_arguments: Vec::new(),
            provider_identity: identities.intern(&source.provider_identity),
            provider_declaration: terminal_psi::NominalDeclarationIdentity::new(declaration),
            candidate_identity: declared.callable,
            source_candidate_identity: identities.intern(&source.source_candidate),
            source_candidate_package_identity: source.package,
            candidate: id,
            signature: terminal_psi::ProviderSignature {
                parameters: boundary
                    .structural_parameters
                    .iter()
                    .map(|parameter| terminal_psi::ProviderSignatureParameter {
                        position: parameter.position,
                        structural_type: parameter.structural_type,
                        multiplicity: parameter.multiplicity,
                        access: parameter.access,
                        qualifications: parameter.qualifications.to_vec(),
                        projected_qualifications: parameter.projected_qualifications.to_vec(),
                    })
                    .collect(),
            },
            refinement: terminal_psi::ProviderRefinement {
                positional_parameters: (0..boundary.structural_parameters.len())
                    .map(|index| {
                        let index = u32::try_from(index).map_err(|_| {
                            fault(id, "provider structural arity exceeds its coordinate width")
                        })?;
                        Ok(terminal_psi::ProviderParameterRefinement {
                            boundary_index: index,
                            candidate_index: index,
                        })
                    })
                    .collect::<Checked<Vec<_>>>()?,
                required_domains: boundary.requires.clone(),
                realized_service_ceiling: body.published_service_ceiling.clone(),
            },
        });
    }
    order_provider_candidates(&identities, &mut candidates)?;
    module.identities = identities.build();
    module.interfaces.provider_candidates = candidates;
    for candidate in &module.interfaces.provider_candidates {
        terminal_semantics::provider_candidates::conservation::verify(module, candidate)
            .map_err(|reason| fault(candidate.candidate, reason))?;
    }
    for export in &module.interfaces.provider_exports {
        export
            .check_members(module)
            .map_err(|reason| fault(RefusalSite::Program, reason))?;
    }
    external_completion_providers(module)
}

/// A proved provider candidate stands for its boundary requirement. One that
/// stands for a requirement ending the process must end it with the
/// arguments it received (`external_completions`). A provider that
/// passes another status breaks the language; a body that ends through a
/// form the judgment does not follow is only not served.
fn external_completion_providers(module: &terminal_psi::TerminalModule) -> Checked<()> {
    use terminal_semantics::external_completions::{ExternalRealizationFault, validate};
    let Err(error) = validate(module) else {
        return Ok(());
    };
    let (reason, concerns, detail) = match error.fault {
        ExternalRealizationFault::ChangedArguments { edge } => (
            RefusalReason::Violation,
            Construct::Edge(edge),
            "this machine provides a requirement that ends the process, and this call does not \
             pass on the arguments the machine received, unchanged and in order: a provider \
             cannot change what its caller asked for",
        ),
        ExternalRealizationFault::OtherKind { edge } => (
            RefusalReason::Violation,
            Construct::Edge(edge),
            "this machine provides a requirement that ends the process, and this call ends it \
             in a different way than the requirement declares",
        ),
        ExternalRealizationFault::Returns { block } => (
            RefusalReason::Violation,
            Construct::Block(block),
            "this machine provides a requirement that ends the process, and one of its paths \
             returns to the caller",
        ),
        ExternalRealizationFault::Unfollowed { block } => (
            RefusalReason::Unsupported,
            Construct::Block(block),
            "provider of a requirement that ends the process, whose body does not call the \
             ending requirement directly with scalar arguments",
        ),
    };
    Err(crate::refusal(reason, error.machine, concerns, detail))
}

fn order_provider_candidates(
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    candidates: &mut [terminal_psi::ProviderCandidateConformance],
) -> Checked<()> {
    // Portable order names the identities, not their insertion coordinates.
    // Borrow the strings so sorting neither copies them nor builds a second
    // identity index. Validate first; a missing identity is never an empty key.
    let key = |row: &terminal_psi::ProviderCandidateConformance| {
        Some((
            row.boundary,
            identities
                .text(row.provider_identity)
                .filter(|text| !text.is_empty())?,
            identities
                .text(row.provider_declaration.identity())
                .filter(|text| !text.is_empty())?,
            identities
                .text(row.candidate_identity)
                .filter(|text| !text.is_empty())?,
            row.candidate,
        ))
    };
    for candidate in candidates.iter() {
        if key(candidate).is_none() {
            return Err(fault(
                candidate.candidate,
                "static provider lost its canonical conformance identity",
            ));
        }
    }
    candidates.sort_unstable_by_key(&key);
    if let Some(pair) = candidates
        .windows(2)
        .find(|pair| key(&pair[0]) == key(&pair[1]))
    {
        return Err(fault(
            pair[0].candidate,
            "static provider publication repeats an exact candidate",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod provider_order_tests {
    #[test]
    fn service_ceiling_names_the_contributing_implementation() {
        use super::{RefusalSite, ServiceId, StaticServiceCeiling, check_named_service_limit};
        let console = ServiceId::new(1).unwrap();
        let disk = ServiceId::new(2).unwrap();
        let limit = StaticServiceCeiling::Closed(vec![console]);
        let check = |service| {
            check_named_service_limit(RefusalSite::Program, &limit, &[service], false, |excess| {
                assert_eq!(excess, disk);
                Some(("Device::log", "Disk"))
            })
        };
        check(console).unwrap();
        assert!(
            check(disk)
                .unwrap_err()
                .detail
                .contains("its call of `Device::log` contributes `Disk`")
        );
    }

    use super::order_provider_candidates;
    use terminal_psi::{
        NominalDeclarationIdentity, ProviderCandidateConformance, ProviderRefinement,
        ProviderSignature, TerminalIdentityIndex, TerminalIdentityTable,
    };

    fn candidate(
        provider: TerminalIdentityIndex,
        declaration: TerminalIdentityIndex,
        callable: TerminalIdentityIndex,
    ) -> ProviderCandidateConformance {
        ProviderCandidateConformance {
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            requirement_identity: callable,
            source_requirement_identity: callable,
            declaration_application: declaration,
            receiving_application: declaration,
            receiving_region_arguments: Vec::new(),
            provider_identity: provider,
            provider_declaration: NominalDeclarationIdentity::new(declaration),
            candidate_identity: callable,
            source_candidate_identity: callable,
            source_candidate_package_identity: None,
            candidate: semantic_vocabulary::MachineId::new(1).unwrap(),
            signature: ProviderSignature::empty(),
            refinement: ProviderRefinement::empty(),
        }
    }

    #[test]
    fn provider_order_uses_text_at_each_identity_coordinate() {
        let mut identities = TerminalIdentityTable::default().into_builder();
        let z = identities.intern("z");
        let a = identities.intern("a");
        let rows = [
            candidate(a, z, a),
            candidate(z, a, a),
            candidate(a, a, z),
            candidate(a, a, a),
        ];
        let expected = [
            rows[3].clone(),
            rows[2].clone(),
            rows[0].clone(),
            rows[1].clone(),
        ];
        let mut rows = rows;
        order_provider_candidates(&identities, &mut rows).unwrap();
        assert_eq!(rows, expected);
        rows.reverse();
        order_provider_candidates(&identities, &mut rows).unwrap();
        assert_eq!(rows, expected);
    }

    #[test]
    fn duplicate_provider_keys_refuse_even_when_other_metadata_differs() {
        let mut identities = TerminalIdentityTable::default().into_builder();
        let identity = identities.intern("provider");
        let first = candidate(identity, identity, identity);
        for change_metadata in [false, true] {
            let mut second = first.clone();
            if change_metadata {
                second.source_requirement_identity = identities.intern("different source");
            }
            let refusal =
                order_provider_candidates(&identities, &mut [first.clone(), second]).unwrap_err();
            assert_eq!(
                refusal.detail.as_ref(),
                "static provider publication repeats an exact candidate"
            );
        }
    }

    #[test]
    fn missing_or_empty_provider_key_identities_refuse_before_sorting() {
        let mut identities = TerminalIdentityTable::default().into_builder();
        let identity = identities.intern("provider");
        for absent in [TerminalIdentityIndex(0), TerminalIdentityIndex(u32::MAX)] {
            for row in [
                candidate(absent, identity, identity),
                candidate(identity, absent, identity),
                candidate(identity, identity, absent),
            ] {
                let refusal = order_provider_candidates(&identities, &mut [row]).unwrap_err();
                assert_eq!(
                    refusal.detail.as_ref(),
                    "static provider lost its canonical conformance identity"
                );
            }
        }
    }

    #[test]
    fn check_envelope_retains_unsupported_on_static_progress_premises_and_refuses_malformed_rows() {
        use super::{StaticCallableEnvelope, StaticServiceCeiling, check_envelope};
        use terminal_check_tables::{RefusalReason, RefusalSite};

        let module = terminal_psi::TerminalModule::declarations();
        let clean = StaticCallableEnvelope {
            service_reach: StaticServiceCeiling::Open,
            invocations: Vec::new(),
            suspends: false,
            blocks: false,
            termination: terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        check_envelope(
            &crate::ceilings::ServiceIndex::new(&module),
            RefusalSite::Program,
            &clean,
            None,
        )
        .unwrap();

        // Static progress premises with an unknown domain fail closed.
        let with_unknown_domain = StaticCallableEnvelope {
            termination: terminal_psi::TerminalCallableTermination::Terminates {
                premises: vec![terminal_psi::TerminalCallableTerminationPremise {
                    parameter: 0,
                    path: Vec::new(),
                    domain: semantic_vocabulary::StructuralDomainId::new(1).unwrap(),
                }],
            },
            ..clean.clone()
        };
        let refused = check_envelope(
            &crate::ceilings::ServiceIndex::new(&module),
            RefusalSite::Program,
            &with_unknown_domain,
            None,
        )
        .unwrap_err();
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refused.detail.as_ref(),
            "static termination premise names no declared domain"
        );

        // Once the domain is declared, a well-formed premise is admitted while duplicates reject.
        let mut module_with_domain = module.clone();
        module_with_domain.types.structural_domains.push(
            terminal_psi::StructuralDomainDeclaration {
                id: semantic_vocabulary::StructuralDomainId::new(1).unwrap(),
                semantic_domain: semantic_vocabulary::DomainSemanticId::new(1).unwrap(),
                identity: Default::default(),
                carrier: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                subject_identity: Default::default(),
                required_memberships: None,
                complete_predicate_theory: false,
                predicate: None,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
            },
        );
        check_envelope(
            &crate::ceilings::ServiceIndex::new(&module_with_domain),
            RefusalSite::Program,
            &with_unknown_domain,
            None,
        )
        .unwrap();
        let duplicate_premise = StaticCallableEnvelope {
            termination: terminal_psi::TerminalCallableTermination::Terminates {
                premises: vec![
                    terminal_psi::TerminalCallableTerminationPremise {
                        parameter: 0,
                        path: Vec::new(),
                        domain: semantic_vocabulary::StructuralDomainId::new(1).unwrap(),
                    },
                    terminal_psi::TerminalCallableTerminationPremise {
                        parameter: 0,
                        path: Vec::new(),
                        domain: semantic_vocabulary::StructuralDomainId::new(1).unwrap(),
                    },
                ],
            },
            ..clean.clone()
        };
        let refused = check_envelope(
            &crate::ceilings::ServiceIndex::new(&module_with_domain),
            RefusalSite::Program,
            &duplicate_premise,
            None,
        )
        .unwrap_err();
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refused.detail.as_ref(),
            "static termination premises contain duplicates"
        );

        // Malformed duplicate invocation entries report ForeignIdentity.
        let duplicate = StaticCallableEnvelope {
            invocations: vec![
                terminal_psi::TerminalCallableInvocation::Parameter(0),
                terminal_psi::TerminalCallableInvocation::Parameter(0),
            ],
            ..clean
        };
        let refused = check_envelope(
            &crate::ceilings::ServiceIndex::new(&module),
            RefusalSite::Program,
            &duplicate,
            None,
        )
        .unwrap_err();
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn schema_context_admits_erased_shared_reference_proof_scalars_and_refuses_malformed_modes() {
        use super::schema_context;
        use language_core::ReferenceAccess;
        use semantic_vocabulary::{
            IntegerSign, IntegerType, IntegerValue, PlaceId, Proposition, ScalarTerm, ScalarType,
            StructuralFieldId, StructuralTypeId, ValueId,
        };
        use terminal_check_tables::contracts::{
            CrashCeiling, StaticBorrowed, StaticSignature, StaticValueType,
        };
        use terminal_check_tables::{RefusalReason, RefusalSite};
        use terminal_psi::{
            StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape, TerminalModule,
        };

        let mut module = TerminalModule::declarations();
        let record_id = StructuralTypeId::new(1).unwrap();
        let mut identities = module.identities.into_builder();
        let record_identity = identities.intern("Witness");
        module.identities = identities.build();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: record_id,
                identity: record_identity,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });

        let i32_int = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let i32_ty = ScalarType::Integer(i32_int);
        let u64_ty = ScalarType::Integer(u64_int);
        let base_signature = StaticSignature {
            parameters: vec![
                StaticValueType::Scalar(i32_ty),    // 0: runtime scalar -> ValueId(1)
                StaticValueType::Scalar(i32_ty),    // 1: erased @i32 -> ValueId(3)
                StaticValueType::Record(record_id), // 2: erased @Witness(i32, u64) -> ValueId(4), ValueId(5)
                StaticValueType::Record(record_id), // 3: erased by-value Witness -> no ValueId/PlaceId
                StaticValueType::Record(record_id), // 4: runtime @Witness -> PlaceId(1)
            ],
            erased: vec![1, 2, 3],
            borrowed: vec![
                StaticBorrowed {
                    proof_scalars: vec![i32_ty],
                    position: 1,
                    access: ReferenceAccess::Shared,
                },
                StaticBorrowed {
                    proof_scalars: vec![i32_ty, u64_ty],
                    position: 2,
                    access: ReferenceAccess::Shared,
                },
                StaticBorrowed {
                    proof_scalars: Vec::new(),
                    position: 4,
                    access: ReferenceAccess::Shared,
                },
            ],
            result: Some(StaticValueType::Scalar(i32_ty)), // result -> ValueId(2)
            requires: Vec::new(),
            ensures: Vec::new(),
            crashes: CrashCeiling::DeclaredNone,
        };

        assert!(!base_signature.is_place(0));
        assert!(!base_signature.is_place(1));
        assert!(!base_signature.is_place(2));
        assert!(!base_signature.is_place(3));
        assert!(base_signature.is_place(4));

        let context = schema_context(&module, RefusalSite::Program, &base_signature, 0)
            .expect("erased shared references and erased records must form a valid schema context");
        let eq_const = |id: u64, int: IntegerType, signed: bool| {
            let constant = if signed {
                ScalarTerm::integer(int, IntegerValue::Signed(7)).unwrap()
            } else {
                ScalarTerm::integer(int, IntegerValue::Unsigned(7)).unwrap()
            };
            Proposition::Equal(
                ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(int)),
                constant,
            )
        };
        for (id, int, signed) in [
            (1, i32_int, true),
            (2, i32_int, true),
            (3, i32_int, true),
            (4, i32_int, true),
            (5, u64_int, false),
        ] {
            context
                .validate(&eq_const(id, int, signed))
                .expect("in-scope runtime, result, and erased-reference ValueIds must validate");
        }
        assert!(
            context.validate(&eq_const(6, i32_int, true)).is_err(),
            "ValueId past the erased-reference scalars must fail scope validation"
        );
        let place_prop = |place: u64| {
            Proposition::Equal(
                ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: PlaceId::new(place).unwrap(),
                    path: vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                        StructuralFieldId::new(1).unwrap(),
                    )],
                    width: semantic_vocabulary::BooleanWidth::BYTE,
                },
                ScalarTerm::Boolean(true),
            )
        };
        context
            .validate(&place_prop(1))
            .expect("runtime borrowed formal occupies PlaceId(1)");
        assert!(
            context.validate(&place_prop(2)).is_err(),
            "erased references must not allocate structural places"
        );

        // Negative twin: mutable erased reference is rejected as ForeignIdentity.
        let mut mutable_erased = base_signature.clone();
        mutable_erased.borrowed[0].access = ReferenceAccess::Mutable;
        let refused =
            schema_context(&module, RefusalSite::Program, &mutable_erased, 0).unwrap_err();
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refused.detail.as_ref(),
            "erased reference formal must be a shared borrow"
        );

        // Negative twin: runtime borrowed formal carrying erased proof_scalars is rejected.
        let mut runtime_proof_scalars = base_signature.clone();
        runtime_proof_scalars.borrowed[2].proof_scalars = vec![i32_ty];
        let refused =
            schema_context(&module, RefusalSite::Program, &runtime_proof_scalars, 0).unwrap_err();
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refused.detail.as_ref(),
            "runtime borrowed formal cannot carry erased proof scalars"
        );

        // Negative twin: borrowed position past parameters.len() is rejected.
        let mut out_of_bounds_borrowed = base_signature;
        out_of_bounds_borrowed.borrowed[2].position = 99;
        let refused =
            schema_context(&module, RefusalSite::Program, &out_of_bounds_borrowed, 0).unwrap_err();
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refused.detail.as_ref(),
            "static signature has an invalid formal mode namespace"
        );
    }

    #[test]
    fn small_key_set_promotes_past_inline_threshold_and_deduplicates() {
        let mut set = super::SmallKeySet::default();
        for value in 0..40u64 {
            assert!(set.insert(value));
            assert!(!set.insert(value));
            assert!(set.contains(value));
        }
        assert!(!set.slots.is_empty());
        assert!(!set.contains(99));
        let from_slice = super::SmallKeySet::from_slice(&(0..40u64).collect::<Vec<_>>());
        assert!(!from_slice.slots.is_empty());
        for value in 0..40u64 {
            assert!(from_slice.contains(value));
        }
        assert!(!from_slice.contains(99));
    }

    #[test]
    fn binder_renaming_and_reach_argument_lookups_preserve_first_match() {
        let small_entries = vec![((1, 1), (10, 1)), ((2, 1), (20, 1)), ((1, 1), (99, 9))];
        let small_renaming = super::BinderRenamingLookup::new(&small_entries);
        assert!(small_renaming.slots.is_empty());
        assert_eq!(small_renaming.find((1, 1)), Some((10, 1)));
        assert_eq!(small_renaming.find((2, 1)), Some((20, 1)));
        assert_eq!(small_renaming.find((3, 1)), None);

        let mut large_entries: Vec<((u32, u32), (u32, u32))> =
            (1..=32u32).map(|k| ((k, 0), (k + 100, 1))).collect();
        large_entries.push(((5, 0), (999, 9)));
        let large_renaming = super::BinderRenamingLookup::new(&large_entries);
        assert!(!large_renaming.slots.is_empty());
        assert_eq!(large_renaming.find((5, 0)), Some((105, 1)));
        assert_eq!(large_renaming.find((32, 0)), Some((132, 1)));
        assert_eq!(large_renaming.find((40, 0)), None);

        let mut large_arguments: Vec<terminal_psi::static_reach::StaticReachArgument> = (1..=24u32)
            .map(|k| terminal_psi::static_reach::StaticReachArgument {
                parameter: k,
                requirement: semantic_vocabulary::MachineId::new(u64::from(k)).unwrap(),
                selected: semantic_vocabulary::MachineId::new(u64::from(k + 100)).unwrap(),
                conformance: k,
                arguments: Vec::new(),
            })
            .collect();
        large_arguments.push(terminal_psi::static_reach::StaticReachArgument {
            parameter: 4,
            requirement: semantic_vocabulary::MachineId::new(4).unwrap(),
            selected: semantic_vocabulary::MachineId::new(999).unwrap(),
            conformance: 999,
            arguments: Vec::new(),
        });
        let argument_lookup = super::ReachArgumentLookup::new(&large_arguments);
        assert!(!argument_lookup.slots.is_empty());
        let found = argument_lookup
            .find(4, semantic_vocabulary::MachineId::new(4).unwrap())
            .expect("first matching argument");
        assert_eq!(found.conformance, 4);
        assert!(
            argument_lookup
                .find(4, semantic_vocabulary::MachineId::new(5).unwrap())
                .is_none()
        );
    }
}
