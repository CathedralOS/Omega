// Structural validation and refinement checking for published callable
// operational envelopes (`service_reach`, `invocations`, `suspends`, `blocks`,
// and `termination` progress premises).
//
// Every callable contract, public declaration envelope, named machine envelope,
// and boundary envelope must name only declared services and well-typed formal
// parameter positions in strict canonical order (`Parameter < Service <
// ProjectedParameter`). We walk mixed scalar/structural formal namespaces with
// `FormalCursor` without allocating a flattened formal table, and resolve
// cross-package named invocation paths (`InvocationPathSegment`) to/from local
// `DescriptorPathSegment`s so numeric field/case IDs never leak across package
// boundaries. `callable_envelope_refines` and `callable_operational_refines`
// verify that a selected machine uses only permissions granted by its required
// callable contract.

// This module validates envelope well-formedness and static contract
// refinement. It does not solve which descriptors can flow to a `CallMachine`
// site (see `callable_values`) or derive service reach from machine bodies
// (see `static_reach`).

use semantic_vocabulary::{InvocationPathSegment as NamedStep, ScalarType, ServiceId};
use terminal_psi::{
    BoundaryParameterKind, StructuralFieldType, StructuralParameterDeclaration,
    StructuralTypeShape, TerminalCallableEnvelope, TerminalCallableInvocation,
    TerminalCallableTermination, TerminalCallableTerminationPremise, TerminalModule,
    ValueDeclaration,
};

use crate::descriptor_lifetimes::DescriptorPathSegment;

fn structural_types_are_dense(types: &[terminal_psi::StructuralTypeDeclaration]) -> bool {
    types
        .iter()
        .enumerate()
        .all(|(index, decl)| decl.id.get() == (index as u64) + 1)
}

fn lookup_structural_type(
    types: &[terminal_psi::StructuralTypeDeclaration],
    dense: bool,
    id: Option<semantic_vocabulary::StructuralTypeId>,
) -> Option<&terminal_psi::StructuralTypeDeclaration> {
    let id = id?;
    if dense {
        let index = usize::try_from(id.get().checked_sub(1)?).ok()?;
        return types.get(index);
    }
    crate::exactly_one::exactly_one(types.iter(), |decl| decl.id == id)
}

/// Resolve an exported invocation path in the receiving signature. Numeric
/// field and case IDs are local to a program and cannot identify a supplier's
/// callback once the description has crossed a package boundary.
pub fn projected_callable(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[NamedStep],
) -> Option<(
    semantic_vocabulary::CallableContractId,
    Vec<DescriptorPathSegment>,
)> {
    let dense = path.len() >= 2 && structural_types_are_dense(&module.types.structural_types);
    let mut resolved = Vec::with_capacity(path.len());
    let contract =
        projected_callable_contract(module, root, path, dense, |step| resolved.push(step))?;
    Some((contract, resolved))
}

// Envelope validation only needs the contract. Emit steps as we walk so
// only callers that keep the descriptor path need storage for it.
fn projected_callable_contract(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[NamedStep],
    dense_types: bool,
    mut record_step: impl FnMut(DescriptorPathSegment),
) -> Option<semantic_vocabulary::CallableContractId> {
    if path.is_empty() {
        return None;
    }
    let types = &module.types.structural_types;
    let mut current = Some(root);
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    let mut leaf_scalar: Option<ScalarType> = None;
    for part in path {
        if leaf_scalar.is_some() {
            return None;
        }
        let owner = lookup_structural_type(types, dense_types, current)?;
        match part {
            NamedStep::Field(name) => {
                let identity = module.identities.index_of(name)?;
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => owner.shape.direct_fields()?,
                };
                let field = crate::exactly_one::exactly_one(fields.iter(), |field| {
                    field.identity == identity && !field.relevance.is_erased()
                })?;
                record_step(DescriptorPathSegment::Field(field.id));
                match field.field_type {
                    StructuralFieldType::Structural(id) => current = Some(id),
                    StructuralFieldType::Scalar(scalar) => {
                        current = None;
                        leaf_scalar = Some(scalar);
                    }
                    _ => return None,
                }
            }
            NamedStep::Case(name) if case_fields.is_none() => {
                let identity = module.identities.index_of(name)?;
                let case =
                    terminal_psi::structural_case_by_identity(owner.shape.sum_cases()?, identity)?;
                case_fields = Some(case.fields.as_slice());
                record_step(DescriptorPathSegment::Case(case.id));
            }
            NamedStep::FixedIndex(index) if case_fields.is_none() => {
                let StructuralTypeShape::FixedArray { element, length } = owner.shape else {
                    return None;
                };
                if *index >= length.literal()? {
                    return None;
                }
                current = Some(element);
                record_step(DescriptorPathSegment::FixedIndex(*index));
            }
            NamedStep::Referent if case_fields.is_none() => {
                let StructuralTypeShape::Reference { referent, .. } = owner.shape else {
                    return None;
                };
                current = Some(referent);
                record_step(DescriptorPathSegment::Referent);
            }
            NamedStep::Element if case_fields.is_none() => {
                let element = match owner.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                current = Some(element);
                record_step(DescriptorPathSegment::AnyElement);
            }
            _ => return None,
        }
    }
    if case_fields.is_some() {
        return None;
    }
    let scalar = leaf_scalar.or_else(|| {
        let owner = lookup_structural_type(types, dense_types, current)?;
        match owner.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
            _ => None,
        }
    })?;
    let ScalarType::Callable(contract) = scalar else {
        return None;
    };
    Some(contract)
}

pub fn named_invocation_path(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<Vec<NamedStep>> {
    let types = &module.types.structural_types;
    let dense_types = path.len() >= 2 && structural_types_are_dense(types);
    let mut current = Some(root);
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    let mut named = Vec::with_capacity(path.len());
    for part in path {
        let owner = lookup_structural_type(types, dense_types, current)?;
        match part {
            DescriptorPathSegment::Field(id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => owner.shape.direct_fields()?,
                };
                let field = crate::exactly_one::exactly_one(fields.iter(), |field| {
                    field.id == *id && !field.relevance.is_erased()
                })?;
                named.push(NamedStep::Field(
                    module.identities.text(field.identity)?.into(),
                ));
                current = match field.field_type {
                    StructuralFieldType::Structural(id) => Some(id),
                    _ => None,
                };
            }
            DescriptorPathSegment::Case(id) if case_fields.is_none() => {
                let case =
                    crate::exactly_one::exactly_one(owner.shape.sum_cases()?.iter(), |case| {
                        case.id == *id
                    })?;
                case_fields = Some(case.fields.as_slice());
                named.push(NamedStep::Case(
                    module.identities.text(case.identity)?.into(),
                ));
            }
            DescriptorPathSegment::FixedIndex(index) if case_fields.is_none() => {
                let StructuralTypeShape::FixedArray { element, length } = owner.shape else {
                    return None;
                };
                if *index >= length.literal()? {
                    return None;
                }
                current = Some(element);
                named.push(NamedStep::FixedIndex(*index));
            }
            DescriptorPathSegment::Referent if case_fields.is_none() => {
                let StructuralTypeShape::Reference { referent, .. } = owner.shape else {
                    return None;
                };
                current = Some(referent);
                named.push(NamedStep::Referent);
            }
            DescriptorPathSegment::RuntimeIndex { .. } | DescriptorPathSegment::AnyElement
                if case_fields.is_none() =>
            {
                let element = match owner.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                current = Some(element);
                named.push(NamedStep::Element);
            }
            _ => return None,
        }
    }
    case_fields.is_none().then_some(named)
}

fn validate_envelope(
    module: &TerminalModule,
    dense_types: bool,
    envelope: &TerminalCallableEnvelope,
    order: &[BoundaryParameterKind],
    scalar_types: impl ExactSizeIterator<Item = ScalarType>,
    structures: &[StructuralParameterDeclaration],
) -> Result<(), &'static str> {
    validate_bounds(
        module,
        dense_types,
        Some(&envelope.service_reach),
        CallableOperationalView::from(envelope),
        order,
        scalar_types,
        structures,
    )
}

// The two formal tables follow signature order. Keep the structural count
// strictly before the current position so repeated projections share a lane.
// A new invocation kind or an unordered premise can move back in the signature.
#[derive(Default)]
struct FormalCursor {
    position: usize,         // Last sought signature position in `order`.
    structural_count: usize, // Count of `Structural` formals strictly before `position`.
}

impl FormalCursor {
    fn seek(
        &mut self,
        order: &[BoundaryParameterKind],
        position: usize,
    ) -> Option<(BoundaryParameterKind, usize)> {
        let kind = *order.get(position)?;
        if position < self.position {
            *self = Self::default();
        }
        self.structural_count += order[self.position..position]
            .iter()
            .filter(|kind| **kind == BoundaryParameterKind::Structural)
            .count();
        self.position = position;
        let lane = match kind {
            BoundaryParameterKind::Scalar => position - self.structural_count,
            BoundaryParameterKind::Structural => self.structural_count,
        };
        Some((kind, lane))
    }
}

fn validate_bounds(
    module: &TerminalModule,
    dense_types: bool,
    service_reach: Option<&[ServiceId]>,
    envelope: CallableOperationalView<'_>,
    order: &[BoundaryParameterKind],
    mut scalar_types: impl ExactSizeIterator<Item = ScalarType>,
    structures: &[StructuralParameterDeclaration],
) -> Result<(), &'static str> {
    let mut scalar_count = 0usize;
    let mut structural_count = 0usize;
    for kind in order {
        match kind {
            BoundaryParameterKind::Scalar => scalar_count += 1,
            BoundaryParameterKind::Structural => structural_count += 1,
        }
    }
    if scalar_count != scalar_types.len() || structural_count != structures.len() {
        return Err("callable envelope has no complete ordered formal namespace");
    }
    if service_reach.is_some_and(|row| {
        row.windows(2).any(|pair| pair[0] >= pair[1])
            || row.iter().any(|service| module.service(*service).is_none())
    }) || envelope
        .invocations
        .windows(2)
        .any(|pair| pair[0] >= pair[1])
    {
        return Err("callable envelope has a repeated, unordered or unknown authority");
    }
    // Parameter invocations are strictly increasing. Skip unrequested scalar
    // arguments without materializing the scalar types of the entire signature.
    let mut formals = FormalCursor::default();
    let mut next_scalar = 0;
    for invocation in envelope.invocations {
        match invocation {
            TerminalCallableInvocation::Service(service) if module.service(*service).is_none() => {
                return Err("callable invocation ceiling names an unknown service");
            }
            TerminalCallableInvocation::Parameter(position) => {
                let position = usize::try_from(*position)
                    .map_err(|_| "callable invocation position does not fit its namespace")?;
                let (kind, lane) = formals
                    .seek(order, position)
                    .ok_or("callable invocation ceiling escapes its formal namespace")?;
                if kind == BoundaryParameterKind::Scalar {
                    if !matches!(
                        scalar_types.nth(lane - next_scalar),
                        Some(ScalarType::Callable(_))
                    ) {
                        return Err(
                            "callable invocation ceiling names a non-callable scalar formal",
                        );
                    }
                    next_scalar = lane + 1;
                }
            }
            TerminalCallableInvocation::ProjectedParameter { parameter, path } => {
                let Some((BoundaryParameterKind::Structural, lane)) =
                    formals.seek(order, *parameter as usize)
                else {
                    return Err("projected invocation does not name a structural parameter");
                };
                let root = structures[lane].structural_type;
                if projected_callable_contract(module, root, path, dense_types, |_| {}).is_none() {
                    return Err("projected invocation does not name a callable field");
                }
            }
            TerminalCallableInvocation::Service(_) => {}
        }
    }
    if let TerminalCallableTermination::Terminates { premises } = envelope.termination {
        let types = &module.types.structural_types;
        let declarations =
            crate::structural::primitive_place::declarations_with_lookup(types.iter(), |id| {
                lookup_structural_type(types, dense_types, Some(id))
            });
        for (ordinal, premise) in premises.iter().enumerate() {
            if contains_premise(&premises[..ordinal], premise) {
                return Err("callable termination ceiling repeats a premise");
            }
            let position = usize::try_from(premise.parameter)
                .map_err(|_| "callable progress position does not fit its namespace")?;
            let Some((BoundaryParameterKind::Structural, structural)) =
                formals.seek(order, position)
            else {
                return Err("callable progress premise names no structural formal");
            };
            let formal = structures
                .get(structural)
                .ok_or("callable progress premise lost its exact formal")?;
            let domain = module
                .structural_domain(premise.domain)
                .ok_or("callable progress premise names an unknown domain")?;
            if crate::qualification_path_carrier(
                declarations.clone(),
                formal.structural_type,
                &premise.path,
            ) != Some(domain.carrier)
            {
                return Err("callable progress premise has a different projected carrier");
            }
        }
    }
    Ok(())
}

pub fn validate_callable_operational_refinements(
    module: &TerminalModule,
) -> Result<(), &'static str> {
    validate_callable_envelope_catalog(module)?;
    check_callable_descriptor_refinements(module).map_err(|(_, _, reason)| reason)
}

// Validation establishes Parameter < Service < ProjectedParameter. Skip
// the parameter prefix and stop at the first projected invocation.
fn published_services_match(
    invocations: &[TerminalCallableInvocation],
    published: &[ServiceId],
) -> bool {
    let start = invocations
        .partition_point(|entry| matches!(entry, TerminalCallableInvocation::Parameter(_)));
    invocations[start..]
        .iter()
        .map_while(|entry| match entry {
            TerminalCallableInvocation::Service(service) => Some(*service),
            _ => None,
        })
        .eq(published.iter().copied())
}

/// Validate the structural integrity of every published callable envelope and
/// descriptor link in `module`, without judging whether each selected machine
/// fits its destination contract's operational ceilings.
pub fn validate_callable_envelope_catalog(module: &TerminalModule) -> Result<(), &'static str> {
    let dense_types = structural_types_are_dense(&module.types.structural_types);
    for contract in &module.execution.callables.contracts {
        validate_envelope(
            module,
            dense_types,
            &contract.envelope,
            &contract.parameter_order,
            contract
                .scalar_parameters
                .iter()
                .map(|formal| formal.scalar_type),
            &contract.structural_parameters,
        )?;
    }
    if module
        .execution
        .callables
        .declaration_envelopes
        .windows(2)
        .any(|pair| pair[0].contract >= pair[1].contract)
    {
        return Err("declaration envelopes are repeated or unordered");
    }
    for contract in &module.execution.declaration_contracts {
        if module
            .execution
            .callables
            .declaration_envelope(contract.id)
            .is_none()
        {
            return Err("public declaration has no exact complete operational envelope");
        }
    }
    for row in &module.execution.callables.declaration_envelopes {
        let contract = module
            .declaration_contract(row.contract)
            .ok_or("declaration envelope has no exact public contract")?;
        let declaration = contract
            .declaration
            .as_ref()
            .ok_or("declaration envelope has no exact checked declaration")?;
        validate_envelope(
            module,
            dense_types,
            &row.envelope,
            &contract.parameter_order,
            contract.parameters.iter().map(|formal| formal.scalar_type),
            &contract.structural_parameters,
        )?;
        if !published_services_match(
            &row.envelope.invocations,
            &contract.published_synchronous_entries,
        ) || row.envelope.service_reach != contract.published_service_ceiling
            || row.envelope.suspends != contract.published_may_suspend
            || row.envelope.blocks != contract.published_may_block
            || row.envelope.suspends != declaration.published_may_suspend
            || row.envelope.blocks != declaration.published_may_block
        {
            return Err("declaration envelope differs from its checked publication");
        }
    }
    for row in module
        .execution
        .callables
        .machine_envelopes
        .iter()
        .flatten()
    {
        let machine = module
            .machine(row.machine)
            .filter(|machine| machine.declaration.is_some())
            .ok_or("named callable envelope has no exact checked declaration")?;
        validate_envelope(
            module,
            dense_types,
            &row.envelope,
            &machine.parameter_order,
            machine.parameters.iter().map(|formal| formal.scalar_type),
            &machine.structural_parameters,
        )?;
        let declaration = machine
            .declaration
            .as_ref()
            .ok_or("named callable envelope lost its checked declaration")?;
        if !published_services_match(
            &row.envelope.invocations,
            &machine.published_synchronous_entries,
        ) {
            return Err("named callable invocation envelope differs from its checked publication");
        }
        if row.envelope.service_reach != machine.published_service_ceiling
            || row.envelope.suspends != declaration.published_may_suspend
            || row.envelope.blocks != declaration.published_may_block
        {
            return Err("named callable operational envelope differs from its checked publication");
        }
    }
    for row in module
        .execution
        .callables
        .boundary_envelopes
        .iter()
        .flatten()
    {
        let boundary = module
            .boundary_machine(row.boundary)
            .filter(|boundary| boundary.declaration.is_some())
            .ok_or("boundary callable envelope has no exact checked declaration")?;
        validate_envelope(
            module,
            dense_types,
            &row.envelope,
            &boundary.parameter_order,
            boundary.scalar_parameters.iter().copied(),
            &boundary.structural_parameters,
        )?;
    }
    for descriptor in &module.execution.callables.descriptors {
        let required = module
            .execution
            .callables
            .contract(descriptor.contract)
            .ok_or("selected machine has no callable operational contract")?;
        let machine = module
            .machine(descriptor.machine)
            .ok_or("selected callable machine is absent")?;
        let _ = module
            .execution
            .callables
            .machine_envelope(descriptor.machine)
            .ok_or("selected callable machine has no published operational envelope")?;
        if required.parameter_order != machine.parameter_order {
            return Err("selected callable operational formals have another order");
        }
    }
    Ok(())
}

/// Check that every constructed callable descriptor's selected machine fits its
/// destination callable contract's operational ceilings (service reach,
/// synchronous `invokes` entries, suspension, blocking and termination).
pub fn check_callable_descriptor_refinements(
    module: &TerminalModule,
) -> Result<
    (),
    (
        semantic_vocabulary::MachineDescriptorId,
        semantic_vocabulary::MachineId,
        &'static str,
    ),
> {
    for descriptor in &module.execution.callables.descriptors {
        let required = module
            .execution
            .callables
            .contract(descriptor.contract)
            .ok_or((
                descriptor.id,
                descriptor.machine,
                "selected machine has no callable operational contract",
            ))?;
        let selected = module
            .execution
            .callables
            .machine_envelope(descriptor.machine)
            .ok_or((
                descriptor.id,
                descriptor.machine,
                "selected callable machine has no published operational envelope",
            ))?;
        if let Err(reason) = callable_envelope_refines(&required.envelope, selected) {
            return Err((descriptor.id, descriptor.machine, reason));
        }
    }
    Ok(())
}

/// Validate a standalone published header before using its permissions.
pub fn validate_callable_envelope(
    module: &TerminalModule,
    envelope: &TerminalCallableEnvelope,
    order: &[BoundaryParameterKind],
    scalars: &[ValueDeclaration],
    structures: &[StructuralParameterDeclaration],
) -> Result<(), &'static str> {
    validate_callable_bounds(
        module,
        Some(&envelope.service_reach),
        CallableOperationalView::from(envelope),
        order,
        scalars,
        structures,
    )
}

/// Validate declared bounds without closing an explicitly open service ceiling.
pub fn validate_callable_bounds(
    module: &TerminalModule,
    service_reach: Option<&[ServiceId]>,
    envelope: CallableOperationalView<'_>,
    order: &[BoundaryParameterKind],
    scalars: &[ValueDeclaration],
    structures: &[StructuralParameterDeclaration],
) -> Result<(), &'static str> {
    let has_premises = matches!(envelope.termination,
        TerminalCallableTermination::Terminates { premises } if !premises.is_empty());
    let dense_types = (has_premises
        || envelope
            .invocations
            .iter()
            .any(|entry| matches!(entry, TerminalCallableInvocation::ProjectedParameter { .. })))
        && structural_types_are_dense(&module.types.structural_types);
    validate_bounds(
        module,
        dense_types,
        service_reach,
        envelope,
        order,
        scalars.iter().map(|formal| formal.scalar_type),
        structures,
    )
}

// A domain mismatch rules out a premise before comparing its path.
fn contains_premise(
    premises: &[TerminalCallableTerminationPremise],
    target: &TerminalCallableTerminationPremise,
) -> bool {
    let TerminalCallableTerminationPremise {
        parameter,
        domain,
        path,
    } = target;
    premises.iter().any(|candidate| {
        candidate.parameter == *parameter && candidate.domain == *domain && candidate.path == *path
    })
}

fn all_present_in<T: Ord>(needles: &[T], haystack: &[T]) -> bool {
    if needles.is_empty() {
        return true;
    }
    if haystack.is_empty() {
        return false;
    }
    if needles.len() <= 4 && haystack.len() <= 8 {
        return needles.iter().all(|needle| haystack.contains(needle));
    }
    if haystack.is_sorted() {
        if needles.is_sorted() {
            let mut haystack_cursor = 0usize;
            for needle in needles {
                while haystack_cursor < haystack.len() && &haystack[haystack_cursor] < needle {
                    haystack_cursor += 1;
                }
                if haystack_cursor == haystack.len() || &haystack[haystack_cursor] != needle {
                    return false;
                }
            }
            return true;
        }
        return needles
            .iter()
            .all(|needle| haystack.binary_search(needle).is_ok());
    }
    needles.iter().all(|needle| haystack.contains(needle))
}

/// A supplied contract may use only permissions the required contract grants.
pub fn callable_envelope_refines(
    required: &TerminalCallableEnvelope,
    selected: &TerminalCallableEnvelope,
) -> Result<(), &'static str> {
    if !all_present_in(&selected.service_reach, &required.service_reach) {
        return Err("selected machine exceeds the callable service ceiling");
    }
    callable_operational_refines(
        CallableOperationalView::from(required),
        CallableOperationalView::from(selected),
    )
}

/// A contract's progress premises (`termination_premises`) as callable
/// envelope premises: each names its subject by formal position and a
/// referent or fixed-index path (termination.md, "Opaque progress profiles").
pub fn contract_progress_premises(
    parameter_order: &[BoundaryParameterKind],
    structural_parameters: &[StructuralParameterDeclaration],
    termination_premises: &[terminal_psi::RuntimeDomainMembership],
) -> Result<Vec<TerminalCallableTerminationPremise>, &'static str> {
    if termination_premises.is_empty() {
        return Ok(Vec::new());
    }
    let mut premises: Vec<TerminalCallableTerminationPremise> =
        Vec::with_capacity(termination_premises.len());
    for row in termination_premises {
        let terminal_psi::RuntimeDomainMembership::Structural {
            root, path, domain, ..
        } = row
        else {
            return Err("callable progress premise on a scalar subject");
        };
        let structural = structural_parameters
            .iter()
            .position(|formal| formal.place == *root)
            .ok_or("callable progress premise names no structural formal")?;
        let parameter = parameter_order
            .iter()
            .enumerate()
            .filter(|(_, kind)| **kind == BoundaryParameterKind::Structural)
            .nth(structural)
            .map(|(position, _)| position)
            .and_then(|position| u32::try_from(position).ok())
            .ok_or("callable progress premise lost its formal position")?;
        // Contract versions describe the input fact. Publication keeps only
        // the formal, domain and path. Compare those before owning any steps.
        let steps = path.iter().map(progress_path_step);
        if premises.iter().any(|premise| {
            premise.parameter == parameter
                && premise.domain == *domain
                && premise.path.len() == path.len()
                && steps
                    .clone()
                    .zip(&premise.path)
                    .all(|(step, stored)| step.as_ref() == Some(stored))
        }) {
            continue;
        }
        let mut published_path = Vec::with_capacity(path.len());
        for step in steps {
            published_path.push(step.ok_or("callable progress premise on a projected field")?);
        }
        premises.push(TerminalCallableTerminationPremise {
            parameter,
            path: published_path,
            domain: *domain,
        });
    }
    Ok(premises)
}

fn progress_path_step(
    step: &semantic_vocabulary::CanonicalStructuralPathSegment,
) -> Option<terminal_psi::StructuralPathSegment> {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Canonical;
    use terminal_psi::StructuralPathSegment;
    match step {
        Canonical::Referent => Some(StructuralPathSegment::Referent),
        Canonical::FixedIndex(index) => Some(StructuralPathSegment::FixedIndex(*index)),
        Canonical::Field(_) | Canonical::Case(_) => None,
    }
}

/// The non-service axes shared by closed callables and open static schemas.
#[derive(Clone, Copy)]
pub struct CallableOperationalView<'a> {
    pub invocations: &'a [TerminalCallableInvocation], // Canonical order: `Parameter < Service < ProjectedParameter`.
    pub suspends: bool,
    pub blocks: bool,
    pub termination: &'a TerminalCallableTermination,
}
impl<'a> From<&'a TerminalCallableEnvelope> for CallableOperationalView<'a> {
    fn from(envelope: &'a TerminalCallableEnvelope) -> Self {
        Self {
            invocations: &envelope.invocations,
            suspends: envelope.suspends,
            blocks: envelope.blocks,
            termination: &envelope.termination,
        }
    }
}
pub fn callable_operational_refines(
    required: CallableOperationalView<'_>,
    selected: CallableOperationalView<'_>,
) -> Result<(), &'static str> {
    if !all_present_in(selected.invocations, required.invocations) {
        return Err("selected machine exceeds the callable invocation ceiling");
    }
    if selected.suspends && !required.suspends {
        return Err("selected machine may suspends? outside the callable contract");
    }
    if selected.blocks && !required.blocks {
        return Err("selected machine may blocks? outside the callable contract");
    }
    if let TerminalCallableTermination::Terminates {
        premises: required_premises,
    } = required.termination
    {
        let TerminalCallableTermination::Terminates {
            premises: selected_premises,
        } = selected.termination
        else {
            return Err("selected machine has no published callable termination guarantee");
        };
        if selected_premises
            .iter()
            .any(|premise| !contains_premise(required_premises, premise))
        {
            return Err("selected machine needs an unpublished callable progress premise");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{CallableContractId, MachineId};

    #[test]
    fn progress_premises_preserve_subjects_and_deduplicate_in_publication_order() {
        use semantic_vocabulary::{
            CanonicalStructuralPathSegment as Canonical,
            ContentPlaceVersion::{Current, Entry},
            PlaceId, ScalarDomainId, ScalarTerm, StructuralCaseId, StructuralDomainId,
            StructuralFieldId, StructuralTypeId,
        };
        use terminal_psi::{
            BoundaryParameterKind::{Scalar, Structural},
            RuntimeDomainMembership, StructuralAccess, StructuralMultiplicity,
            StructuralPathSegment as Published,
        };

        let place = |number| PlaceId::new(number).unwrap();
        let parameter = |number, position| StructuralParameterDeclaration {
            place: place(number),
            position,
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
        let high = (1_u64 << 32) + 7;
        let parameters = [parameter(7, 1), parameter(high, 3)];
        let order = [Scalar, Structural, Scalar, Structural];
        let domain = |number| StructuralDomainId::new(number).unwrap();
        let membership = |root, path, version, number| RuntimeDomainMembership::Structural {
            root: place(root),
            path,
            version,
            domain: domain(number),
        };
        let publish = |rows: &[RuntimeDomainMembership]| {
            contract_progress_premises(&order, &parameters, rows)
        };
        let path = || vec![Canonical::Referent, Canonical::FixedIndex(high)];
        let rows = [
            membership(high, path(), Entry, high),
            membership(7, Vec::new(), Current, 7),
            membership(high, path(), Current, high),
            membership(7, path(), Entry, high),
            membership(high, path(), Entry, 7),
            membership(
                high,
                vec![Canonical::Referent, Canonical::FixedIndex(7)],
                Current,
                high,
            ),
        ];
        let published = |parameter, number, path| TerminalCallableTerminationPremise {
            parameter,
            domain: domain(number),
            path,
        };
        let indexed = |index| vec![Published::Referent, Published::FixedIndex(index)];
        assert_eq!(
            publish(&rows).unwrap(),
            [
                published(3, high, indexed(high)),
                published(1, 7, Vec::new()),
                published(1, high, indexed(high)),
                published(3, 7, indexed(high)),
                published(3, high, indexed(7)),
            ]
        );
        assert!(publish(&[]).unwrap().is_empty());
        assert_eq!(
            contract_progress_premises(&order[..2], &parameters, &rows),
            Err("callable progress premise lost its formal position")
        );
        assert_eq!(
            publish(&[membership(8, Vec::new(), Entry, 7)]),
            Err("callable progress premise names no structural formal")
        );
        assert_eq!(
            publish(&[RuntimeDomainMembership::Scalar {
                subject: ScalarTerm::Boolean(true),
                domain: ScalarDomainId::new(7).unwrap()
            }]),
            Err("callable progress premise on a scalar subject")
        );
        for invalid in [
            Canonical::Field(StructuralFieldId::new(7).unwrap()),
            Canonical::Case(StructuralCaseId::new(7).unwrap()),
        ] {
            let bad = membership(high, vec![Canonical::Referent, invalid], Current, high);
            assert_eq!(
                publish(&[rows[0].clone(), bad]),
                Err("callable progress premise on a projected field")
            );
        }
    }

    #[test]
    fn service_membership_uses_declarations_even_when_the_table_is_shuffled() {
        use terminal_psi::{ServiceDeclaration, TerminalIdentityIndex};

        let service = |number| ServiceId::new(number).unwrap();
        assert!(ServiceId::new(0).is_none());
        let check = |services: &[u64], reach: &[u64], target| {
            let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
            module.interfaces.services = services
                .iter()
                .map(|&number| ServiceDeclaration {
                    id: service(number),
                    identity: TerminalIdentityIndex(1),
                    parents: Vec::new(),
                })
                .collect();
            let envelope = TerminalCallableEnvelope {
                service_reach: reach.iter().copied().map(service).collect(),
                invocations: vec![TerminalCallableInvocation::Service(service(target))],
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            };
            validate_callable_envelope(&module, &envelope, &[], &[], &[])
        };
        let ordered = &[1, 2, 7, 19];
        let shuffled = &[19, 7, 1, 7];
        let reach = &[1, 7, 19];
        let authority_error =
            Err("callable envelope has a repeated, unordered or unknown authority");
        let invocation_error = Err("callable invocation ceiling names an unknown service");
        assert_eq!(check(ordered, reach, 2), Ok(()));
        assert_eq!(check(shuffled, reach, 19), Ok(()));
        assert_eq!(check(shuffled, ordered, 1), authority_error);
        assert_eq!(check(shuffled, reach, 2), invocation_error);
        assert_eq!(check(ordered, &[7, 7], 1), authority_error);
        assert_eq!(check(ordered, &[19, 7], 1), authority_error);
        assert_eq!(check(&[], &[], 1), invocation_error);
        let high = (1_u64 << 32) + 7;
        let services = [u64::MAX, high, 1];
        assert_eq!(check(&services, &[1, high, u64::MAX], high), Ok(()));
        assert_eq!(check(&services, &[7], high), authority_error);
        assert_eq!(check(&services, &[high], 7), invocation_error);
        assert_eq!(check(&[7], &[7], high), invocation_error);
        assert_eq!(check(&[7, high], &[7, high], high), Ok(()));
    }

    #[test]
    fn refinement_requires_exact_invocation_and_progress_paths() {
        use semantic_vocabulary::{StructuralDomainId, SynchronousInvocation::ProjectedParameter};
        use terminal_psi::StructuralPathSegment;

        let high = (1_u64 << 32) + 7;
        let envelope = |invocation_index, premise_index, domain| TerminalCallableEnvelope {
            service_reach: Vec::new(),
            invocations: vec![ProjectedParameter {
                parameter: 0,
                path: vec![NamedStep::Referent, NamedStep::FixedIndex(invocation_index)],
            }],
            suspends: false,
            blocks: false,
            termination: TerminalCallableTermination::Terminates {
                premises: vec![TerminalCallableTerminationPremise {
                    parameter: 0,
                    path: vec![
                        StructuralPathSegment::Referent,
                        StructuralPathSegment::FixedIndex(premise_index),
                    ],
                    domain: StructuralDomainId::new(domain).unwrap(),
                }],
            },
        };
        let required = envelope(high, high, high);
        let refine = |selected| callable_envelope_refines(&required, &selected);
        assert_eq!(refine(envelope(high, high, high)), Ok(()));
        assert_eq!(
            refine(envelope(7, high, high)),
            Err("selected machine exceeds the callable invocation ceiling")
        );
        let missing = Err("selected machine needs an unpublished callable progress premise");
        assert_eq!(refine(envelope(high, 7, high)), missing);
        assert_eq!(refine(envelope(high, high, 7)), missing);

        let mut prefix = envelope(high, high, high);
        let TerminalCallableTermination::Terminates { premises } = &mut prefix.termination else {
            unreachable!()
        };
        premises[0].path.truncate(1);
        assert_eq!(refine(prefix), missing);
    }

    #[test]
    fn service_publication_and_refinement_keep_full_width_identities() {
        use semantic_vocabulary::SynchronousInvocation::{Parameter, ProjectedParameter, Service};
        let low = ServiceId::new(7).unwrap();
        let high = ServiceId::new((1_u64 << 32) + 7).unwrap();
        let last = ServiceId::new(u64::MAX).unwrap();
        let invocations = [
            Parameter(7),
            Service(high),
            Service(last),
            ProjectedParameter {
                parameter: 7,
                path: vec![NamedStep::Referent],
            },
        ];
        assert!(published_services_match(&invocations, &[high, last]));
        assert!(published_services_match(&invocations[..1], &[]));
        assert!(published_services_match(&invocations[3..], &[]));
        assert!(!published_services_match(&invocations, &[low, last]));
        assert!(!published_services_match(&invocations, &[high]));
        assert!(!published_services_match(&invocations, &[high, last, low]));

        let envelope = |reach: &[ServiceId], target| TerminalCallableEnvelope {
            service_reach: reach.to_vec(),
            invocations: vec![Service(target)],
            suspends: false,
            blocks: false,
            termination: TerminalCallableTermination::NotGuaranteed,
        };
        let required = envelope(&[high, last], high);
        assert_eq!(
            callable_envelope_refines(&required, &envelope(&[last, high], high)),
            Ok(())
        );
        assert_eq!(
            callable_envelope_refines(&required, &envelope(&[low], high)),
            Err("selected machine exceeds the callable service ceiling")
        );
        assert_eq!(
            callable_envelope_refines(&required, &envelope(&[high], low)),
            Err("selected machine exceeds the callable invocation ceiling")
        );
    }

    #[test]
    fn validation_and_descriptor_projection_agree_on_long_invocation_paths() {
        use semantic_vocabulary::{PlaceId, StructuralTypeId};
        use terminal_psi::{
            ArrayExtent, ServiceDeclaration, StructuralAccess, StructuralMultiplicity,
            StructuralTypeDeclaration, TerminalIdentityIndex,
        };

        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let service = ServiceId::new(1).unwrap();
        module.interfaces.services.push(ServiceDeclaration {
            id: service,
            identity: TerminalIdentityIndex(1),
            parents: Vec::new(),
        });
        let contract = CallableContractId::new((1 << 32) + 7).unwrap();
        let type_id = |number| StructuralTypeId::new(number).unwrap();
        const DEPTH: usize = 33;
        for level in 0..=DEPTH {
            let number = level as u64 + 1;
            let shape = if level == DEPTH {
                StructuralTypeShape::PrimitiveScalar(ScalarType::Callable(contract))
            } else {
                StructuralTypeShape::FixedArray {
                    element: type_id(number + 1),
                    length: ArrayExtent::Literal(1),
                }
            };
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    requires: Vec::new(),
                    id: type_id(number),
                    identity: TerminalIdentityIndex(number as u32),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: true,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    quotient_carrier: None,
                    scalar_restriction: None,
                    shape,
                });
        }
        let parameters = [StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: type_id(1),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }];
        let check = |envelope: &TerminalCallableEnvelope| {
            validate_callable_envelope(
                &module,
                envelope,
                &[BoundaryParameterKind::Structural],
                &[],
                &parameters,
            )
        };
        let mut path = vec![NamedStep::FixedIndex(0); DEPTH];
        path[DEPTH - 1] = NamedStep::Element;
        let (selected, descriptor) = projected_callable(&module, type_id(1), &path).unwrap();
        assert_eq!(selected, contract);
        assert_eq!(descriptor.len(), DEPTH);
        assert_eq!(
            named_invocation_path(&module, type_id(1), &descriptor).unwrap(),
            path
        );
        let mut envelope = TerminalCallableEnvelope {
            service_reach: vec![service],
            invocations: vec![
                TerminalCallableInvocation::Parameter(0),
                TerminalCallableInvocation::Service(service),
                TerminalCallableInvocation::ProjectedParameter { parameter: 0, path },
            ],
            suspends: false,
            blocks: false,
            termination: TerminalCallableTermination::NotGuaranteed,
        };
        assert_eq!(check(&envelope), Ok(()));
        envelope.invocations.swap(0, 1);
        assert_eq!(
            check(&envelope),
            Err("callable envelope has a repeated, unordered or unknown authority")
        );
        envelope.invocations.swap(0, 1);
        let TerminalCallableInvocation::ProjectedParameter { path, .. } =
            &mut envelope.invocations[2]
        else {
            unreachable!()
        };
        path[DEPTH - 1] = NamedStep::FixedIndex(1);
        assert!(projected_callable(&module, type_id(1), path).is_none());
        assert_eq!(
            check(&envelope),
            Err("projected invocation does not name a callable field")
        );
    }

    #[test]
    fn mixed_formals_keep_their_lanes_across_invocations_and_premises() {
        use BoundaryParameterKind::{Scalar, Structural};
        use semantic_vocabulary::{PlaceId, StructuralTypeId};
        use terminal_psi::{StructuralAccess, StructuralMultiplicity};
        let module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let order = [Scalar, Structural, Scalar, Structural, Scalar, Scalar];
        let callable = ScalarType::Callable(CallableContractId::new(1).unwrap());
        let scalars = [
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            callable,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            callable,
        ];
        let structure = |number, position| StructuralParameterDeclaration {
            place: PlaceId::new(number).unwrap(),
            position,
            structural_type: StructuralTypeId::new(number).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
        let structures = [structure(1, 1), structure(2, 3)];
        let check = |positions: &[u32], order: &[BoundaryParameterKind]| {
            let envelope = TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: positions
                    .iter()
                    .copied()
                    .map(TerminalCallableInvocation::Parameter)
                    .collect(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            };
            validate_envelope(
                &module,
                false,
                &envelope,
                order,
                scalars.iter().copied(),
                &structures,
            )
        };
        assert_eq!(check(&[1, 2, 3, 5], &order), Ok(()));
        assert_eq!(
            check(&[2, 4], &order),
            Err("callable invocation ceiling names a non-callable scalar formal")
        );
        assert_eq!(
            check(&[2, 2], &order),
            Err("callable envelope has a repeated, unordered or unknown authority")
        );
        assert_eq!(
            check(&[], &order[..5]),
            Err("callable envelope has no complete ordered formal namespace")
        );

        // A projected group can restart at an earlier formal. Premise order
        // is unrestricted, including several paths on one formal.
        let mut cursor = FormalCursor::default();
        for (position, expected) in [(5, 3), (1, 0), (1, 0), (3, 1), (3, 1), (1, 0), (2, 1)] {
            assert_eq!(
                cursor.seek(&order, position),
                Some((order[position], expected))
            );
        }
        assert_eq!(cursor.seek(&order, order.len()), None);
    }

    #[test]
    fn boundary_formal_types_retain_callable_invocation_positions() {
        let module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let types = [
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ScalarType::Callable(CallableContractId::new(1).unwrap()),
        ];
        let order = [BoundaryParameterKind::Scalar; 2];
        let mut envelope = TerminalCallableEnvelope {
            service_reach: Vec::new(),
            invocations: vec![TerminalCallableInvocation::Parameter(1)],
            suspends: false,
            blocks: false,
            termination: TerminalCallableTermination::NotGuaranteed,
        };
        let check = |envelope: &TerminalCallableEnvelope| {
            validate_envelope(&module, false, envelope, &order, types.iter().copied(), &[])
        };
        check(&envelope).expect("the second actual formal is callable");
        envelope.invocations[0] = TerminalCallableInvocation::Parameter(0);
        assert_eq!(
            check(&envelope),
            Err("callable invocation ceiling names a non-callable scalar formal")
        );
        envelope.invocations[0] = TerminalCallableInvocation::Parameter(2);
        assert_eq!(
            check(&envelope),
            Err("callable invocation ceiling escapes its formal namespace")
        );
    }
}
