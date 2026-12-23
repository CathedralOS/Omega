// Body lookup, boundary binding checks, and occurrence/actual validation for `CallableValueView`.

use super::*;

impl<'p> CallableValueView<'p> {
    /// Read the same program through bindings that `checked_overlay` already
    /// accepted.
    pub(crate) fn with_bindings(self, bindings: &'p [CallableBoundaryImplementation]) -> Self {
        Self { bindings, ..self }
    }

    pub(crate) fn with_index_orders(self, dense_bodies: bool, graph_order: GraphOrder) -> Self {
        Self {
            dense_bodies,
            graph_order,
            ..self
        }
    }

    pub fn body(&self, machine: MachineId) -> CallableValueResult<&'p CallableValueBody> {
        if self.dense_bodies
            && let Some(slot) = machine
                .get()
                .checked_sub(1)
                .and_then(|raw| usize::try_from(raw).ok())
            && let Some((id, body)) = self.bodies.get(slot)
            && *id == machine
        {
            return Ok(body);
        }
        self.bodies
            .binary_search_by_key(&machine, |(id, _)| *id)
            .ok()
            .map(|position| &self.bodies[position].1)
            .ok_or("callable provenance has no exact machine body")
    }

    /// Sort the bindings and refuse a boundary bound twice or a body the
    /// program does not have.
    pub(super) fn checked_bindings(
        &self,
        implementations: &[CallableBoundaryImplementation],
    ) -> CallableValueResult<Vec<CallableBoundaryImplementation>> {
        let mut bindings = implementations.to_vec();
        if bindings.len() > 1 {
            if !bindings.is_sorted_by_key(|binding| binding.boundary) {
                bindings.sort_unstable_by_key(|binding| binding.boundary);
            }
            if bindings
                .windows(2)
                .any(|pair| pair[0].boundary == pair[1].boundary)
            {
                return Err("callable boundary application has competing selected bodies");
            }
        }
        for binding in &bindings {
            self.body(binding.machine)?;
        }
        Ok(bindings)
    }

    /// The bindings `with_boundary_implementations` would apply, checked the
    /// same way but without rewriting any body.
    pub(super) fn checked_overlay(
        &self,
        implementations: &[CallableBoundaryImplementation],
    ) -> CallableValueResult<Vec<CallableBoundaryImplementation>> {
        if implementations.is_empty() {
            return Ok(Vec::new());
        }
        let bindings = self.checked_bindings(implementations)?;
        let Some((first_binding, last_binding)) = bindings.first().zip(bindings.last()) else {
            return Ok(bindings);
        };
        let (min_boundary, max_boundary) = (first_binding.boundary, last_binding.boundary);
        let check_body = |(_, body): &(MachineId, CallableValueBody)| {
            for invocation in body
                .invocations
                .iter()
                .filter_map(|row| row.value.as_ref().ok())
            {
                if invocation
                    .boundary
                    .is_some_and(|boundary| boundary >= min_boundary && boundary <= max_boundary)
                {
                    bound_machine(&bindings, invocation)?;
                }
            }
            Ok(())
        };
        if self.bodies.len() >= 256 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            self.bodies.par_iter().try_for_each(check_body)?;
        } else {
            for row in self.bodies {
                check_body(row)?;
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
        crate::references::reference_views::structural_actual_matches_indexed(
            self.structural_types,
            self.type_index,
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
        if *self.bound(body.invocation(invocation.site)?)? != *invocation {
            return Err("callable invocation no longer matches its exact source occurrence");
        }
        self.validate_occurrence_fields(caller, body, invocation)
    }

    pub(super) fn validate_occurrence_fields(
        &self,
        caller: MachineId,
        body: &CallableValueBody,
        invocation: &CallableInvocation,
    ) -> CallableValueResult<()> {
        if invocation.operation != invocation.site.operation()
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

    pub(super) fn input_actual(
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
            if ordinal > 0 {
                let flow = self.flow(caller)?;
                let mut analysis = match self.type_index {
                    Some(index) => DescriptorAnalysis::with_reference_slots_indexed(
                        self.structural_types,
                        index,
                        self.graph,
                    ),
                    None => {
                        DescriptorAnalysis::with_reference_slots(self.structural_types, self.graph)
                    }
                };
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
                let left = analysis
                    .location(caller, invocation.position, location)
                    .or_else(|| direct(location).then(|| location.clone()));
                for action in &actions[..ordinal] {
                    let action_root_type = *flow
                        .place_types
                        .get(&action.place())
                        .ok_or("earlier cleanup has no exact storage declaration")?;
                    let prior = match self.type_index {
                        Some(index) => index.descriptor_location(
                            action.place(),
                            action_root_type,
                            action.path(),
                            None,
                        ),
                        None => crate::descriptor_lifetimes::descriptor_location(
                            self.structural_types,
                            action.place(),
                            action_root_type,
                            action.path(),
                            None,
                        ),
                    }
                    .ok_or("earlier cleanup has no exact storage projection")?;
                    let right = analysis
                        .location(caller, invocation.position, &prior)
                        .or_else(|| direct(&prior).then(|| prior.clone()));
                    if match (&left, right) {
                        (Some(left), Some(right)) => left.overlaps(&right),
                        // Fail closed when either projection cannot be resolved to a concrete location.
                        _ => true,
                    } {
                        // An earlier `InvokeOwned` cleanup may have mutated the callable's storage
                        // without retiring it, so we widen the provenance to the contract ceiling.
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
        let caller_body = self.body(caller)?;
        let package = &caller_body.package_sites;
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
            if caller_body.scalar_type(*actual) != Some(*expected) {
                return Err("callable invocation scalar actual has the wrong selected formal type");
            }
        }
        Ok(())
    }

    pub(super) fn callable_storage_contract(
        types: &[StructuralTypeDeclaration],
        type_index: Option<&crate::descriptor_lifetimes::StructuralTypeIndex<'_>>,
        root: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<CallableContractId> {
        let lookup_type = |id: StructuralTypeId| match type_index {
            Some(index) => index.unique(id),
            None => crate::exactly_one::exactly_one(types.iter(), |decl| decl.id == id),
        };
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
            let owner = lookup_type(current?)?;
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
            let owner = lookup_type(current?)?;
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

    pub(super) fn validate_query(&self, query: &CallableValueQuery) -> CallableValueResult<()> {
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
                    Self::callable_storage_contract(
                        self.structural_types,
                        self.type_index,
                        root,
                        &location.path,
                    )
                    .map(ScalarType::Callable)
                } else {
                    let path = match self.type_index {
                        Some(index) => index.descriptor_path(root, &location.path),
                        None => crate::descriptor_lifetimes::descriptor_path(
                            self.structural_types,
                            root,
                            &location.path,
                        ),
                    }
                    .ok_or("callable storage query has an invalid projection")?;
                    match self.type_index {
                        Some(index) => crate::runtime_structural_field(index, root, &path),
                        None => crate::runtime_structural_field(
                            self.structural_types.iter(),
                            root,
                            &path,
                        ),
                    }
                    .and_then(|field| match field.field_type {
                        terminal_psi::StructuralFieldType::Scalar(scalar) => Some(scalar),
                        _ => None,
                    })
                    .or_else(|| {
                        let declaration = match self.type_index {
                            Some(index) => crate::runtime_structural_path_tip(index, root, &path)?,
                            None => crate::runtime_structural_path_tip(
                                self.structural_types.iter(),
                                root,
                                &path,
                            )?,
                        };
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

    pub(super) fn flow(&self, machine: MachineId) -> CallableValueResult<&'p DescriptorMachine> {
        match self.graph_order {
            GraphOrder::Dense => {
                let slot = machine
                    .get()
                    .checked_sub(1)
                    .and_then(|raw| usize::try_from(raw).ok())
                    .ok_or("callable provenance flow is absent")?;
                let row = self
                    .graph
                    .get(slot)
                    .filter(|row| row.id == machine)
                    .ok_or("callable provenance flow is absent")?;
                Ok(row)
            }
            GraphOrder::Sorted => self
                .graph
                .binary_search_by_key(&machine, |row| row.id)
                .ok()
                .map(|slot| &self.graph[slot])
                .ok_or("callable provenance flow is absent"),
            GraphOrder::Unchecked => {
                let mut rows = self.graph.iter().filter(|row| row.id == machine);
                let row = rows.next().ok_or("callable provenance flow is absent")?;
                if rows.next().is_some() {
                    return Err("callable provenance flow is ambiguous");
                }
                Ok(row)
            }
        }
    }
}
