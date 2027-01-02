// Subject classification, ungoverned boundary/query checks, and machine permission checks.

use super::*;

impl<'m, 'g> Permissions<'_, 'm, 'g> {
    pub(super) fn subject(
        &mut self,
        original: Subject,
        operation: AccessOperation,
        include_contents: bool,
        requirements: Vec<PolicyRequirement>,
    ) -> Judged<()> {
        // Original displayed qualifications apply to every possible
        // backing. Further owners add independent restrictions; neither
        // alternative intersection nor a bare formal can erase them.
        self.rules(&original, &original, operation, requirements)?;
        if original.active_principal && original.public_input.is_none() {
            let whole_target = match &original.source {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) if Self::is_inline_only_projection(projection) => Some((*source, false)),
                DescriptorSourceOrigin::IncomingContents { query, projection }
                    if Self::is_inline_only_contents_steps(&query.steps)
                        && Self::is_inline_only_projection(projection) =>
                {
                    Some((query.root, true))
                }
                _ => None,
            };
            if let Some((source, is_incoming)) = whole_target
                && self.whole_param_is_unrestricted(
                    original.machine,
                    source,
                    is_incoming,
                    operation.reads_and_writes().1,
                )
            {
                let mut local_requirements = Vec::new();
                self.backing_requirements(&original, include_contents, &mut local_requirements)?;
                if local_requirements.is_empty() {
                    return Ok(());
                }
            }
        }
        let unrestricted = std::rc::Rc::clone(&self.unrestricted);
        let mut walk = CallerWalk::new(
            &unrestricted,
            Check::Access(operation, include_contents),
            original.clone(),
        );
        while let Some(subject) = walk.next().map_err(|machine| {
            failure(
                machine,
                "the returned storage has a recursive owner without an established lender",
            )
        })? {
            if operation.reads_and_writes().1
                && self.local_native_slice(subject.machine, &subject.source)
            {
                return Err(failure(
                    subject.machine,
                    "shared native storage cannot be modified",
                ));
            }
            let retained = matches!(subject.source, DescriptorSourceOrigin::OwnerBacking(_));
            walk.enter(&subject, retained);
            if matches!(
                subject.source,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
            ) {
                continue;
            }
            let mut requirements = Vec::new();
            let mut checked_root = None;
            if let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                machine,
                place,
            }) = &subject.source
            {
                if operation.reads_and_writes().1 {
                    return Err(failure(
                        subject.machine,
                        "immutable byte literal storage cannot be modified",
                    ));
                }
                if !matches!(
                    self.descriptor(*machine)?.place_definition(*place),
                    Some(DescriptorDefinition::Literal)
                ) {
                    return Err(failure(
                        subject.machine,
                        "the backing has no unique byte literal declaration",
                    ));
                }
                let contract = terminal_payload_contract(self.machine(*machine)?, *place)
                    .ok_or_else(|| {
                        failure(
                            subject.machine,
                            "the byte literal has no declared access contract",
                        )
                    })?;
                self.policy_requirements(
                    *machine,
                    &[],
                    &contract.qualifications,
                    contract.projected_qualifications.iter(),
                    include_contents,
                    &mut requirements,
                )?;
            } else if let DescriptorSourceOrigin::Provider(provider) = &subject.source
                && let Some(view_access) = self.borrowed_provider_access(provider.boundary)
                && let Some(boundary) = self.module.boundary_machine(provider.boundary)
            {
                if view_access == terminal_psi::StructuralAccess::SharedBorrow
                    && operation.reads_and_writes().1
                {
                    return Err(failure(
                        subject.machine,
                        "immutable borrowed provider storage cannot be modified",
                    ));
                }
                if let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result {
                    self.policy_requirements(
                        subject.machine,
                        &[],
                        &result.qualifications,
                        result.projected_qualifications.iter(),
                        include_contents,
                        &mut requirements,
                    )?;
                    self.scalar_policy_requirements(
                        result.structural_type,
                        &[],
                        include_contents,
                        &mut requirements,
                    );
                }
            } else if !retained {
                checked_root = Some(self.backing_requirements(
                    &subject,
                    include_contents,
                    &mut requirements,
                )?);
            }
            if let Some(input) = &subject.public_input {
                let formal = input
                    .contract
                    .formals(self.module)
                    .and_then(|formals| formals.get(input.ordinal))
                    .ok_or_else(|| {
                        failure(subject.machine, "the selected access has no public input")
                    })?;
                self.policy_requirements(
                    subject.machine,
                    &input.selected,
                    &formal.qualifications,
                    formal
                        .projected_qualifications
                        .iter()
                        .chain(&formal.additional_input_qualifications),
                    include_contents,
                    &mut requirements,
                )?;
            }
            let has_requirements = !requirements.is_empty();
            self.rules(&original, &subject, operation, requirements)?;
            // If this node is an inline sub-projection of a bare parameter whose
            // whole value (and all its caller backings) is already proven
            // unrestricted, skip caller expansion for this entire subtree.
            if !has_requirements
                && !retained
                && subject.active_principal
                && subject.public_input.is_none()
            {
                let whole_target = match &subject.source {
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        projection,
                    }) if Self::is_inline_only_projection(projection) => Some((*source, false)),
                    DescriptorSourceOrigin::IncomingContents { query, projection }
                        if Self::is_inline_only_contents_steps(&query.steps)
                            && Self::is_inline_only_projection(projection) =>
                    {
                        Some((query.root, true))
                    }
                    _ => None,
                };
                if let Some((source, is_incoming)) = whole_target
                    && self.whole_param_is_unrestricted(
                        subject.machine,
                        source,
                        is_incoming,
                        operation.reads_and_writes().1,
                    )
                {
                    walk.follow(false, SubjectCallers::default());
                    continue;
                }
            }
            let callers = self.callers_with_root(&subject, checked_root)?;
            // Every possible owner must reach the preparation that supplied
            // the bytes. Its own address cannot settle the backing policy.
            if retained && callers.subjects.is_empty() && !callers.has_empty_actuals {
                return Err(failure(
                    subject.machine,
                    "the compiler cannot trace this worker's released storage to its preparation",
                ));
            }
            walk.follow(has_requirements, callers);
        }
        Ok(())
    }

    // Check operands against the requirement even when no target selects
    // a provider for the enclosing implementation. Each admitted view
    // still needs a traceable loan of inline data at the call. Mutable
    // byte views and nested loans stay on the public effect path.
    pub(super) fn provider_operand_call(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> bool {
        let Some(header) = self.module.boundary_machine(boundary) else {
            return false;
        };
        let Some(declaration) = &header.declaration else {
            return false;
        };
        let types = self.analysis.type_index();
        // A result stored entirely inline cannot return a loan of an
        // operand. The caller still checks result domains and scalar policy
        // in ungoverned_boundary_call.
        let plain_result = |result: &terminal_psi::BoundaryStructuralResultDeclaration| {
            let disposable = match result.multiplicity {
                terminal_psi::StructuralMultiplicity::Unrestricted => true,
                terminal_psi::StructuralMultiplicity::Affine => types
                    .find(result.structural_type)
                    .is_some_and(|declaration| {
                        declaration.no_code_affine_cleanup
                            && declaration.descriptor_cleanup
                            && !declaration.owns_linear_claim
                            && declaration.nominal_cleanup.is_none()
                    }),
                terminal_psi::StructuralMultiplicity::Linear => false,
            };
            disposable && boundary_accesses::inline_data(types, result.structural_type)
        };
        let requires_installation = match &header.result {
            terminal_psi::BoundaryMachineResult::Structural(result) if plain_result(result) => true,
            terminal_psi::BoundaryMachineResult::Structural(_) => return false,
            terminal_psi::BoundaryMachineResult::Unit
            | terminal_psi::BoundaryMachineResult::Scalar(_) => {
                declaration.source.published_may_block
            }
        };
        if header.service_reach_is_installation_bound || declaration.source.published_may_suspend {
            return false;
        }
        let Some(bodies) =
            crate::descriptor_results::boundary_calls::checked_provider_bodies(self.module, header)
        else {
            return false;
        };
        if requires_installation && bodies.is_empty() {
            return false;
        }
        // The only synchronous calls we can account for here are the
        // closed validator and work calls of a checked installer. Still
        // prove every actual operand and backing below and at the caller.
        if !header.published_synchronous_entries.is_empty()
            && (bodies.is_empty()
                || bodies
                    .iter()
                    .any(|&body| !installation_entries::checked(self.module, header, body)))
        {
            return false;
        }
        header.structural_parameters.iter().all(|formal| {
            if formal.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted {
                return false;
            }
            if formal.access == terminal_psi::StructuralAccess::SharedBorrow
                && types
                    .find(formal.structural_type)
                    .is_some_and(|ty| match ty.shape {
                        StructuralTypeShape::ByteSequence(carrier) => {
                            carrier.is_shared_readable_view()
                        }
                        StructuralTypeShape::ElementView {
                            element,
                            access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                        } => boundary_accesses::inline_data(types, element),
                        _ => false,
                    })
            {
                // Only a checked provider can use this path. The caller must
                // still prove reads of the view and its backing storage.
                return !bodies.is_empty();
            }
            if formal.access == terminal_psi::StructuralAccess::MutableBorrow
                && types.find(formal.structural_type).is_some_and(|ty| {
                    matches!(ty.shape, StructuralTypeShape::ElementView { .. })
                        || (!bodies.is_empty()
                            && matches!(
                                ty.shape,
                                StructuralTypeShape::ByteSequence(
                                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                                        access: None
                                            | Some(terminal_psi::StructuralAccess::MutableBorrow),
                                    }
                                )
                            ))
                })
            {
                // ungoverned_boundary_call checks the element type and
                // follows the slice to all of its possible backings.
                return true;
            }
            crate::borrowed_result_leaves(types, formal.structural_type, formal.multiplicity, 0)
                .is_ok_and(|leaves| leaves.is_empty())
        })
    }

    pub(super) fn accesses_through_public_calls(
        &mut self,
        machine: MachineId,
        check_reads: bool,
        only_memory_rules: bool,
    ) -> Judged<Option<Vec<(DescriptorPosition, usize)>>> {
        let descriptor = self.descriptor(machine)?;
        let body = self.machine(machine)?;
        let scalars = std::cell::OnceCell::new();
        let scalar_type = |id| {
            scalars
                .get_or_init(|| crate::normal_completion::ReturnSources::new(body).ok())
                .as_ref()?
                .scalar_type(id)
        };
        let mut sites = Vec::new();
        let mut argument_accesses = Vec::new();
        for (position, call) in descriptor.known_invocations() {
            if call.callee().is_some()
                || descriptor
                    .activation_access(*position, call.owner)
                    .is_some()
            {
                continue;
            }
            let operation = self
                .block(machine, position.0)?
                .operations
                .get(position.1 as usize);
            // A selected body can account for its own writes, but it cannot
            // bound the effects of another service on a mutable operand.
            if let Some(operation) = operation
                && call.owner == terminal_psi::InvocationOwner::Operation(operation.id)
                && let OperationKind::BoundaryCall {
                    boundary,
                    structural_arguments,
                    ..
                } = &operation.kind
                && structural_arguments.iter().any(|argument| {
                    argument.access == terminal_psi::StructuralAccess::MutableBorrow
                })
                && !matches!(
                    self.module.boundary_machine(*boundary),
                    Some(header)
                        if header
                            .reach_beyond_owning_supply()
                            .all(|service| self.module.is_core_operand_bounded_service(service))
                )
            {
                // A direct native call or a provider requirement can still
                // have entirely unrestricted operands.
                // Prove this from the caller's actual storage, independently
                // of any authority the implementation holds.
                if !(self.direct_calling_signature(*boundary)
                    || self.provider_operand_call(*boundary))
                    || !self.ungoverned_boundary_call(
                        machine,
                        *position,
                        operation,
                        call,
                        scalar_type,
                        false,
                    )?
                {
                    return Ok(None);
                }
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(call_operation) = operation
                && call.owner == terminal_psi::InvocationOwner::Operation(call_operation.id)
                && let OperationKind::BoundaryCall { boundary, .. } = &call_operation.kind
                && boundary_accesses::routed_bodies(&self.routed_providers, *boundary).is_some()
            {
                // This exact installation's body is itself checked on the public
                // argument lineage. Its private write frame never becomes the
                // caller's published frame.
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(call_operation) = operation
                && call.owner == terminal_psi::InvocationOwner::Operation(call_operation.id)
                && let OperationKind::BoundaryCall { boundary, .. } = &call_operation.kind
                && self
                    .module
                    .boundary_machine(*boundary)
                    .is_some_and(|header| {
                        header.declaration.as_ref().is_some_and(|declaration| {
                            declaration.execution
                                == terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                    language_core::sealed_intrinsics::ActivationOperation::Park,
                                )
                        })
                    })
            {
                // Park transfers the issued request into the suspended frame.
                // It does not inspect or mutate the request's backing. The
                // sealed route and linear transfer are checked independently.
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(call_operation) = operation
                && self.ungoverned_scalar_dynamic_call(call_operation, call, scalar_type)
            {
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(accesses) = operation.and_then(|call_operation| {
                self.compiler_owned_argument_accesses(call_operation, call)
                    .or_else(|| self.access_view_accessor_argument_accesses(call_operation, call))
            }) {
                argument_accesses.extend(accesses.into_iter().map(|actual| (*position, actual)));
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(call_operation) = operation
                && self.ungoverned_boundary_call(
                    machine,
                    *position,
                    call_operation,
                    call,
                    scalar_type,
                    true,
                )?
            {
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(call_operation) = operation
                && self.ungoverned_scalar_dynamic_call(call_operation, call, scalar_type)
            {
                sites.push((*position, call.owner));
                continue;
            }
            if let Some(accesses) = operation.and_then(|call_operation| {
                self.closed_argument_accesses(call_operation, call, scalar_type)
                    .or_else(|| {
                        self.closed_dynamic_call_byte_slice_accesses(
                            call_operation,
                            call,
                            scalar_type,
                        )
                    })
                    .or_else(|| {
                        self.non_unsafe_boundary_accesses(call_operation, call, scalar_type)
                    })
            }) {
                argument_accesses.extend(accesses.into_iter().map(|actual| (*position, actual)));
                sites.push((*position, call.owner));
                continue;
            }
            // A closed argument frame is checked by memory_query against all
            // policies on the actual backing. An empty write ceiling alone
            // cannot account for observations or required boundary reach.
            if !only_memory_rules {
                return Ok(None);
            }
            let original = self.original_call(machine, *position, call.owner).ok();
            let public = original
                .as_ref()
                .and_then(|call| call.required_contract)
                .and_then(|id| self.module.declaration_contract(id));
            // The public write ceiling belongs to the requirement. A selected
            // implementation's private frame cannot close an unpublished ceiling.
            let closed_empty_write_frame = !check_reads
                && (public.is_some_and(|header| header.published_writes.as_deref() == Some(&[]))
                    || original
                        .as_ref()
                        .is_some_and(|call| self.read_only_bodyless_call(call)));
            if !closed_empty_write_frame {
                return Ok(None);
            }
            sites.push((*position, call.owner));
        }
        sites.sort_unstable();
        sites.dedup();
        for (position, actual) in argument_accesses {
            if check_reads || !only_memory_rules || actual.operation != AccessOperation::Read {
                self.memory_query(
                    machine,
                    position,
                    actual.operation,
                    actual.query,
                    actual.bytes,
                )?;
            }
        }
        self.analysis
            .direct_accesses_outside_checked_calls(machine, &sites)
            .map_err(|detail| failure(machine, detail))
    }

    /// A boundary call whose arguments and result carry no governed memory
    /// access rules (and cannot alias governed storage through raw addresses or
    /// nested borrows) cannot violate any caller's access policy, even when the
    /// caller also owns separate governed storage such as a `Run::Live`.
    pub(super) fn ungoverned_boundary_call(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
        scalar_type: impl Fn(ValueId) -> Option<semantic_vocabulary::ScalarType>,
        allow_boundary_authority: bool,
    ) -> Judged<bool> {
        let OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return Ok(false);
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id) {
            return Ok(false);
        }
        let Some(header) = self.module.boundary_machine(*boundary) else {
            return Ok(false);
        };
        if header.declaration.is_none()
            || header.attachment.is_some()
            || (!allow_boundary_authority && header.service_reach_is_installation_bound)
            || arguments.len() != header.scalar_parameters.len()
            || !arguments
                .iter()
                .zip(&header.scalar_parameters)
                .all(|(actual, declared)| {
                    boundary_accesses::non_address_scalar(*declared)
                        && scalar_type(*actual) == Some(*declared)
                })
            || header.structural_parameters.len() != structural_arguments.len()
            || structural_arguments.len() != call.argument_contents.len()
            || (!header.reference_outputs.is_empty()
                && !matches!(
                    &call.target,
                    crate::descriptor_results::DescriptorInvocationTarget::Provider {
                        effects,
                        ..
                    } if self.reference_outputs_bounded_by_inputs(header, effects)
                ))
            || !header.program_local_root_introductions.is_empty()
            || !header.membership_requires.is_empty()
            || !header.scalar_domain_requirements.is_empty()
            || !header.content_guarantees.is_empty()
            // A root requirement repeated on a shared formal is proved
            // against that exact operand below. Other governed requirements
            // still need an independently checked frame.
            || header.requires.iter().any(|requirement| {
                has_operation_rules(self.module, requirement.domain)
                    && !(requirement.path.is_empty()
                        && header.structural_parameters.iter().any(|formal| {
                            formal.position == requirement.argument_index
                                && self.permits_shared_read(formal, requirement.domain)
                        }))
            })
        {
            return Ok(false);
        }
        let types = self.analysis.type_index();
        match &header.result {
            terminal_psi::BoundaryMachineResult::Unit => {}
            terminal_psi::BoundaryMachineResult::Scalar(value) => {
                if !boundary_accesses::non_address_scalar(value.scalar_type) {
                    return Ok(false);
                }
            }
            terminal_psi::BoundaryMachineResult::Structural(result) => {
                let mut governed = result
                    .qualifications
                    .iter()
                    .copied()
                    .chain(result.projected_qualifications.iter().map(|row| row.domain))
                    .filter(|id| has_operation_rules(self.module, *id))
                    .peekable();
                if governed.peek().is_some() {
                    if !allow_boundary_authority
                        || !crate::borrowed_result_leaves(
                            types,
                            result.structural_type,
                            result.multiplicity,
                            0,
                        )
                        .is_ok_and(|leaves| leaves.is_empty())
                    {
                        return Ok(false);
                    }
                    // A checked provider may forward a qualification established
                    // by its issuer. With no storage inputs and no returned loan,
                    // its body can prove the transfer without caller storage.
                    if governed.any(|id| !self.boundary_authorizes_issuance(header, id))
                        && (!structural_arguments.is_empty()
                            || crate::descriptor_results::boundary_calls::selected_checked_provider_bodies(
                                self.module, header,
                            )
                            .is_none())
                    {
                        return Ok(false);
                    }
                }
                if self.governed_scalars.contains(result.structural_type) {
                    return Ok(false);
                }
            }
        }
        for ((formal, actual), query) in header
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .zip(&call.argument_contents)
        {
            let mut allowed_domains = Vec::new();
            for id in formal.qualifications.iter().copied().chain(
                formal
                    .projected_qualifications
                    .iter()
                    .chain(&formal.additional_input_qualifications)
                    .map(|row| row.domain),
            ) {
                if has_operation_rules(self.module, id) {
                    if !self.permits_shared_read(formal, id)
                        && (!allow_boundary_authority
                            || !self.boundary_authorizes_access(header, id, formal.access))
                    {
                        return Ok(false);
                    }
                    if !allowed_domains.contains(&id) {
                        allowed_domains.push(id);
                    }
                }
            }
            if formal.access != actual.access
                || self.governed_scalars.contains(formal.structural_type)
            {
                return Ok(false);
            }
            // A mutable slice transfers one loan. Check every possible
            // backing for writes before discharging that loan.
            let types = self.analysis.type_index();
            if allowed_domains.is_empty()
                && let Some(elements) = boundary_accesses::inline_view_elements(
                    types,
                    formal,
                    query.as_ref(),
                    terminal_psi::StructuralAccess::MutableBorrow,
                )
            {
                if !self.query_is_ungoverned(machine, position, &elements, true)? {
                    if !allow_boundary_authority {
                        self.memory_query(
                            machine,
                            position,
                            AccessOperation::CompoundMutation,
                            elements,
                            None,
                        )?;
                    }
                    return Ok(false);
                }
                continue;
            }
            // A shared slice of shared readable byte views (such as `@[@[u8]]`)
            // or inline data lends read-only access to the outer slice backing
            // and to each element's backing. Account for both so reader-restricted
            // arrays or nested governed byte views still fail closed.
            if allowed_domains.is_empty()
                && formal.access == terminal_psi::StructuralAccess::SharedBorrow
                && formal.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
                && let Some(outer_query) = query.as_ref()
                && let Some(view_declaration) = types.find(formal.structural_type)
                && let terminal_psi::StructuralTypeShape::ElementView {
                    element,
                    access: view_access,
                } = view_declaration.shape
                && matches!(
                    view_access,
                    None | Some(terminal_psi::StructuralAccess::SharedBorrow)
                )
                && !self.governed_scalars.contains(element)
                && crate::shared_mutation_indexed(types, formal.structural_type, &[])
                    == crate::SharedMutation::None
                && crate::shared_mutation_indexed(types, element, &[])
                    == crate::SharedMutation::None
                && types.find(element).is_some_and(|element_type| {
                    matches!(
                        element_type.shape,
                        terminal_psi::StructuralTypeShape::ByteSequence(carrier)
                            if carrier.is_shared_readable_view()
                    ) || crate::borrowed_result_leaves(
                        types,
                        element,
                        terminal_psi::StructuralMultiplicity::Unrestricted,
                        0,
                    )
                    .is_ok_and(|leaves| leaves.is_empty())
                })
            {
                let mut element_query = outer_query.clone();
                element_query.steps.push(DescriptorContentsStep::Element {
                    element,
                    selector: None,
                });
                for read in [outer_query, &element_query] {
                    if !self.query_is_ungoverned(machine, position, read, false)? {
                        if !allow_boundary_authority {
                            self.memory_query(
                                machine,
                                position,
                                AccessOperation::Read,
                                read.clone(),
                                None,
                            )?;
                        }
                        return Ok(false);
                    }
                }
                continue;
            }
            // A native byte slice has one backing loan, checked below with
            // the access mode of the parameter. Keep opaque provider writes
            // on the existing public-contract path.
            let direct_bytes = allowed_domains.is_empty()
                && formal.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
                && query.is_some()
                && types.find(formal.structural_type).is_some_and(|ty| {
                    let terminal_psi::StructuralTypeShape::ByteSequence(carrier) = ty.shape else {
                        return false;
                    };
                    match formal.access {
                        terminal_psi::StructuralAccess::SharedBorrow => {
                            carrier.is_shared_readable_view()
                        }
                        terminal_psi::StructuralAccess::MutableBorrow => {
                            matches!(
                                carrier,
                                terminal_psi::ByteSequenceCarrier::BorrowedView {
                                    access: None
                                        | Some(terminal_psi::StructuralAccess::MutableBorrow)
                                }
                            ) && (self.module.boundary_calling_abi(*boundary).is_ok()
                                || self.provider_operand_call(*boundary))
                        }
                        _ => false,
                    }
                });
            // A borrowed packed record whose fields are inline data and/or
            // borrowed byte/element views (such as `SharedBytesArg` or
            // `MutableBytesArg` at a native ABI boundary) lends access to the
            // record storage and every projected view backing. Check every
            // projected query fail-closed before discharging the operand.
            if allowed_domains.is_empty()
                && self.module.boundary_calling_abi(*boundary).is_ok()
                && matches!(
                    formal.access,
                    terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow
                )
                && let Some(root_query) = query.as_ref()
                && types.find(formal.structural_type).is_some_and(|decl| {
                    matches!(
                        decl.shape,
                        terminal_psi::StructuralTypeShape::Record {
                            storage: terminal_psi::StructuralRecordStorage::Packed,
                            ..
                        }
                    )
                })
            {
                let mut record_accesses = Vec::new();
                if self.push_packed_record_borrow_accesses(
                    types,
                    formal.structural_type,
                    root_query.clone(),
                    formal.access == terminal_psi::StructuralAccess::MutableBorrow,
                    4,
                    &mut record_accesses,
                ) {
                    for projected in record_accesses {
                        let projected_may_write = projected.operation != AccessOperation::Read;
                        if !self.query_is_ungoverned(
                            machine,
                            position,
                            &projected.query,
                            projected_may_write,
                        )? {
                            if !allow_boundary_authority {
                                self.memory_query(
                                    machine,
                                    position,
                                    projected.operation,
                                    projected.query,
                                    projected.bytes,
                                )?;
                            }
                            return Ok(false);
                        }
                    }
                    continue;
                }
            }
            if !direct_bytes
                && !crate::borrowed_result_leaves(
                    types,
                    formal.structural_type,
                    formal.multiplicity,
                    0,
                )
                .is_ok_and(|leaves| leaves.is_empty())
            {
                return Ok(false);
            }
            let may_write = formal.access != terminal_psi::StructuralAccess::SharedBorrow
                || crate::shared_mutation_indexed(
                    self.analysis.type_index(),
                    formal.structural_type,
                    &[],
                ) != crate::SharedMutation::None;
            let view;
            let query = if let Some(query) = query {
                query
            } else if !may_write && allowed_domains.is_empty() {
                let Some(container) =
                    self.shared_byte_element_view(machine, actual.place, &actual.path)?
                else {
                    return Ok(false);
                };
                view = container;
                &view
            } else {
                return Ok(false);
            };
            if !self.query_is_ungoverned_outside(
                machine,
                position,
                query,
                may_write,
                &allowed_domains,
            )? {
                // Report a denied operation on the caller's storage before
                // falling back to an unresolved frame.
                if !allow_boundary_authority && direct_bytes && !may_write {
                    self.memory_query(
                        machine,
                        position,
                        AccessOperation::Read,
                        query.clone(),
                        Some(ByteSequenceAccess::Bytes),
                    )?;
                }
                if !allow_boundary_authority
                    && !direct_bytes
                    && formal.access == terminal_psi::StructuralAccess::MutableBorrow
                {
                    self.memory_query(
                        machine,
                        position,
                        AccessOperation::CompoundMutation,
                        query.clone(),
                        None,
                    )?;
                }
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A dynamic `CallMachine` whose contract takes only non-address scalars,
    /// returns only unit or a non-address scalar, carries no structural
    /// parameters or claims, and has an empty operational envelope
    /// (`reaches none`, no synchronous callback invocations, no suspension)
    /// cannot access any caller structural storage.
    pub(super) fn ungoverned_scalar_dynamic_call(
        &self,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
        scalar_type: impl Fn(ValueId) -> Option<semantic_vocabulary::ScalarType>,
    ) -> bool {
        let OperationKind::CallMachine {
            contract: call_contract,
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            ..
        } = &operation.kind
        else {
            return false;
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id)
            || !structural_arguments.is_empty()
            || !claim_transfers.is_empty()
            || !call.argument_contents.is_empty()
        {
            return false;
        }
        let Some(semantic_vocabulary::ScalarType::Callable(contract_id)) = scalar_type(*callee)
        else {
            return false;
        };
        if *call_contract != contract_id {
            return false;
        }
        let Some(contract) = self.module.execution.callables.contract(contract_id) else {
            return false;
        };
        if !contract.structural_parameters.is_empty()
            || !contract.entry_claim_paths.is_empty()
            || !contract.result_claim_paths.is_empty()
            || !contract.envelope.service_reach.is_empty()
            || !contract.envelope.invocations.is_empty()
            || contract.envelope.suspends
            || arguments.len() != contract.scalar_parameters.len()
            || !arguments
                .iter()
                .zip(&contract.scalar_parameters)
                .all(|(actual, formal)| {
                    boundary_accesses::non_address_scalar(formal.scalar_type)
                        && scalar_type(*actual) == Some(formal.scalar_type)
                })
        {
            return false;
        }
        match &contract.result {
            terminal_psi::BoundaryMachineResult::Unit => true,
            terminal_psi::BoundaryMachineResult::Scalar(value) => {
                boundary_accesses::non_address_scalar(value.scalar_type)
            }
            terminal_psi::BoundaryMachineResult::Structural(_) => false,
        }
    }

    pub(super) fn boundary_route_matches(
        header: &terminal_psi::BoundaryMachineDeclaration,
        route: &StructuralEstablishmentRoute,
    ) -> bool {
        let Some(declaration) = &header.declaration else {
            return false;
        };
        matches!(
            route,
            StructuralEstablishmentRoute::BoundaryRequirement {
                declaration: route_decl,
                requirement_identity,
            } if (*route_decl == declaration.source.state && *requirement_identity == header.identity)
                || declaration.source.specialization.as_ref().is_some_and(|spec| {
                    (*route_decl == spec.template || *route_decl == spec.template_entry)
                        && *requirement_identity == spec.template_callable
                })
        )
    }

    pub(super) fn boundary_authorizes_issuance(
        &self,
        header: &terminal_psi::BoundaryMachineDeclaration,
        domain_id: StructuralDomainId,
    ) -> bool {
        domain(self.module, domain_id)
            .and_then(|entry| entry.access_policy.as_ref())
            .is_some_and(|policy| {
                policy.issuance.as_ref().is_some_and(|routes| {
                    routes
                        .iter()
                        .any(|(_, route)| Self::boundary_route_matches(header, route))
                })
            })
    }

    // A shared operand with no interior mutation can expose any of its
    // fields to the boundary. Prove the whole read, including exposure,
    // without inferring callable authority from field permissions.
    pub(super) fn permits_shared_read(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
        domain_id: StructuralDomainId,
    ) -> bool {
        use access_vocabulary::{AccessExposure, ObservationDemand};
        formal.access == terminal_psi::StructuralAccess::SharedBorrow
            && formal.qualifications.contains(&domain_id)
            && crate::shared_mutation_indexed(
                self.analysis.type_index(),
                formal.structural_type,
                &[],
            ) == crate::SharedMutation::None
            && domain(self.module, domain_id)
                .and_then(|entry| entry.access_policy.as_ref())
                .is_some_and(|policy| {
                    policy.readers.is_empty()
                        && policy.reach.services().len() == 0
                        && policy.observations.iter().all(|(_, demand)| {
                            matches!(
                                demand,
                                Some((
                                    ObservationDemand::Stable { read: true, .. },
                                    AccessExposure::Exported
                                ))
                            )
                        })
                })
    }

    pub(super) fn boundary_authorizes_access(
        &self,
        header: &terminal_psi::BoundaryMachineDeclaration,
        domain_id: StructuralDomainId,
        access: terminal_psi::StructuralAccess,
    ) -> bool {
        let Some(policy) =
            domain(self.module, domain_id).and_then(|entry| entry.access_policy.as_ref())
        else {
            return false;
        };
        let in_writers = policy.writers.iter().any(|(_, callers)| {
            callers
                .iter()
                .any(|(_, route)| Self::boundary_route_matches(header, route))
        });
        let in_readers = policy.readers.iter().any(|(_, callers)| {
            callers
                .iter()
                .any(|(_, route)| Self::boundary_route_matches(header, route))
        });
        match access {
            terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                in_writers || (policy.writers.is_empty() && in_readers)
            }
            terminal_psi::StructuralAccess::Owned
            | terminal_psi::StructuralAccess::SharedBorrow => in_readers || in_writers,
        }
    }

    // An indexed byte is a scalar, so it has no element descriptor. A
    // shared read must still account for every backing of the containing
    // view. The index and its bounds are checked by the argument verifier.
    pub(super) fn shared_byte_element_view(
        &self,
        machine: MachineId,
        place: semantic_vocabulary::PlaceId,
        path: &[StructuralPathSegment],
    ) -> Judged<Option<DescriptorContentsQuery>> {
        let Some((StructuralPathSegment::RuntimeIndex { .. }, prefix)) = path.split_last() else {
            return Ok(None);
        };
        let Some(&root) = self.descriptor(machine)?.place_types.get(&place) else {
            return Ok(None);
        };
        let types = self.analysis.type_index();
        let view = crate::descriptor_results::contents::descriptor_contents_query_indexed(
            types, place, root, prefix, None,
        );
        Ok(view.filter(|view| {
            view.access_byte_carrier_indexed(types, root)
                .flatten()
                .is_some_and(|carrier| carrier.is_shared_readable_view())
        }))
    }

    pub(super) fn has_any_operation_rule_outside(
        &self,
        requirements: &[PolicyRequirement],
        allowed: &[StructuralDomainId],
    ) -> bool {
        requirements.iter().any(|requirement| match requirement {
            PolicyRequirement::Structural(id, _, _) => {
                has_operation_rules(self.module, *id) && !allowed.contains(id)
            }
            PolicyRequirement::Scalar(id) => scalar_has_operation_rules(self.module, *id),
        })
    }

    pub(super) fn query_is_ungoverned(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
        may_write: bool,
    ) -> Judged<bool> {
        self.query_is_ungoverned_outside(machine, position, query, may_write, &[])
    }

    // Require every backing to be a checked provider projection or a
    // shared native slice with its own local formation contract.
    pub(super) fn borrowed_view_origins(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        let root_type = *self
            .descriptor(machine)
            .ok()?
            .place_types
            .get(&query.root)?;
        let layout = query.inline_layout_indexed(self.analysis.type_index(), root_type)?;
        let prefix = if let Some(index) = query.steps.iter().position(|step| {
            matches!(
                step,
                DescriptorContentsStep::Element { .. }
                    | DescriptorContentsStep::Address(
                        crate::descriptor_lifetimes::DescriptorPathSegment::Referent
                    )
            )
        }) {
            if layout.tail_start > index + 1 {
                return None;
            }
            DescriptorContentsQuery {
                root: query.root,
                steps: query.steps[..index].to_vec(),
            }
        } else {
            // An indexed element write (e.g. `bytes[0].first = 73`) lowers through
            // a jump passing `bytes[0]` into a borrowed block-arrival parameter
            // (`Arrival { access != Owned }`). When `query` stays inline within
            // that arrival, verify the arrival root's provider backing directly.
            if !layout.is_inline()
                || !matches!(
                    self.descriptor(machine).ok()?.place_definition(query.root),
                    Some(crate::descriptor_results::DescriptorDefinition::Arrival { access })
                        if *access != terminal_psi::StructuralAccess::Owned
                )
            {
                return None;
            }
            DescriptorContentsQuery {
                root: query.root,
                steps: Vec::new(),
            }
        };
        let origins = self
            .analysis
            .symbolic_contents_origins(machine, position, &prefix)?;
        let is_borrowed_arrival_scalar = query.steps.is_empty()
            && matches!(
                self.analysis
                    .type_index()
                    .find(root_type)
                    .map(|ty| &ty.shape),
                Some(StructuralTypeShape::PrimitiveScalar(_))
            )
            && matches!(
                self.descriptor(machine).ok()?.place_definition(query.root),
                Some(crate::descriptor_results::DescriptorDefinition::Arrival { access })
                    if *access != terminal_psi::StructuralAccess::Owned
            );
        (!origins.is_empty()
            && origins.iter().all(|origin| match origin {
                DescriptorSourceOrigin::Provider(provider) => {
                    self.borrowed_provider_access(provider.boundary).is_some()
                }
                DescriptorSourceOrigin::IncomingContents { .. }
                | DescriptorSourceOrigin::Backing(
                    DescriptorCallOrigin::Argument { .. }
                    | DescriptorCallOrigin::NativeAddress { .. },
                ) if is_borrowed_arrival_scalar => true,
                _ => self.local_native_slice(machine, origin),
            }))
        .then_some(origins)
    }

    pub(super) fn query_is_ungoverned_outside(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
        may_write: bool,
        allowed_domains: &[StructuralDomainId],
    ) -> Judged<bool> {
        let mut displayed = Vec::new();
        self.requirements(machine, position, query, true, &mut displayed)?;
        if self.has_any_operation_rule_outside(&displayed, allowed_domains) {
            return Ok(false);
        }
        let Some(root_type) = self
            .descriptor(machine)?
            .place_types
            .get(&query.root)
            .copied()
        else {
            return Ok(false);
        };
        if query
            .access_byte_carrier_indexed(self.analysis.type_index(), root_type)
            .flatten()
            .is_some_and(|carrier| carrier.is_borrowed())
        {
            let Some(origins) = self
                .analysis
                .symbolic_contents_origins(machine, position, query)
            else {
                return Ok(false);
            };
            for source in origins {
                if matches!(
                    source,
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
                ) {
                    continue;
                }
                if !self.origin_is_ungoverned_outside(
                    machine,
                    position,
                    source,
                    may_write,
                    allowed_domains,
                )? {
                    return Ok(false);
                }
            }
        }
        match self.analysis.payload_targets(machine, position, query) {
            Some(targets) => {
                for target in targets {
                    let source = match target {
                        DescriptorPayloadTarget::Incoming(query) => {
                            DescriptorSourceOrigin::IncomingContents {
                                query,
                                projection: Projection::new(&[]),
                            }
                        }
                        DescriptorPayloadTarget::Storage {
                            location,
                            completed: None,
                        } => {
                            let Some(path) = self.descriptor(machine)?.location_path_indexed(
                                self.analysis.type_index(),
                                &location,
                                None,
                            ) else {
                                return Ok(false);
                            };
                            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                                source: location.root,
                                projection: Projection::new(&path),
                            })
                        }
                        DescriptorPayloadTarget::Storage {
                            completed: Some(_), ..
                        } => return Ok(false),
                    };
                    if !self.origin_is_ungoverned_outside(
                        machine,
                        position,
                        source,
                        may_write,
                        allowed_domains,
                    )? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            None => {
                // A later argument may have split the block after the
                // borrow. Recover each captured byte at its formation site,
                // before the current call could observe a different view.
                if !may_write
                    && query.steps.is_empty()
                    && self
                        .analysis
                        .type_index()
                        .find(root_type)
                        .is_some_and(|ty| {
                            matches!(
                                ty.shape,
                                terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                            )
                        })
                    && let Some(origins) = self
                        .analysis
                        .symbolic_contents_origins(machine, position, query)
                    && !origins.is_empty()
                {
                    for origin in origins {
                        let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source,
                            projection,
                        }) = origin
                        else {
                            return Ok(false);
                        };
                        let Some(at) = projection.captured_at else {
                            return Ok(false);
                        };
                        if !projection.is_captured_element()
                            || projection != Projection::new(&projection.path).at(at)
                        {
                            return Ok(false);
                        }
                        let Some(view) =
                            self.shared_byte_element_view(machine, source, &projection.path)?
                        else {
                            return Ok(false);
                        };
                        if !self.query_is_ungoverned(machine, at, &view, false)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                let Some(origins) = self.borrowed_view_origins(machine, position, query) else {
                    return Ok(false);
                };
                for source in origins {
                    if !self.origin_is_ungoverned_outside(
                        machine,
                        position,
                        source,
                        may_write,
                        allowed_domains,
                    )? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    pub(super) fn origin_is_ungoverned_outside(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        source: DescriptorSourceOrigin,
        may_write: bool,
        allowed_domains: &[StructuralDomainId],
    ) -> Judged<bool> {
        let original = Subject {
            machine,
            position,
            source,
            active_principal: true,
            public_input: None,
        };
        let unrestricted = std::rc::Rc::clone(&self.unrestricted);
        let mut walk = CallerWalk::new(&unrestricted, Check::Outside(may_write), original);
        loop {
            let subject = match walk.next() {
                Ok(Some(subject)) => subject,
                Ok(None) => break,
                Err(_) => return Ok(false),
            };
            if may_write && self.local_native_slice(subject.machine, &subject.source) {
                return Ok(false);
            }
            let retained = matches!(subject.source, DescriptorSourceOrigin::OwnerBacking(_));
            walk.enter(&subject, retained);
            if matches!(
                subject.source,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
            ) {
                continue;
            }
            let mut requirements = Vec::new();
            let mut checked_root = None;
            if let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                machine,
                place,
            }) = &subject.source
            {
                if may_write
                    || !matches!(
                        self.descriptor(*machine)?.place_definition(*place),
                        Some(DescriptorDefinition::Literal)
                    )
                {
                    return Ok(false);
                }
                let Some(contract) = terminal_payload_contract(self.machine(*machine)?, *place)
                else {
                    return Ok(false);
                };
                self.policy_requirements(
                    *machine,
                    &[],
                    &contract.qualifications,
                    contract.projected_qualifications.iter(),
                    true,
                    &mut requirements,
                )?;
            } else if let DescriptorSourceOrigin::Provider(provider) = &subject.source
                && let Some(boundary) = self.module.boundary_machine(provider.boundary)
                && let Some(access) = self.borrowed_provider_access(provider.boundary)
            {
                if access == terminal_psi::StructuralAccess::SharedBorrow && may_write {
                    return Ok(false);
                }
                if let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result {
                    self.policy_requirements(
                        subject.machine,
                        &[],
                        &result.qualifications,
                        result.projected_qualifications.iter(),
                        true,
                        &mut requirements,
                    )?;
                    self.scalar_policy_requirements(
                        result.structural_type,
                        &[],
                        true,
                        &mut requirements,
                    );
                }
            } else if !retained {
                let Ok(query) = self.query(subject.machine, &subject.source) else {
                    return Ok(false);
                };
                self.requirements(
                    subject.machine,
                    subject.position,
                    &query,
                    true,
                    &mut requirements,
                )?;
                checked_root = Some(query.root);
            }
            if let Some(input) = &subject.public_input {
                let Some(formal) = input
                    .contract
                    .formals(self.module)
                    .and_then(|formals| formals.get(input.ordinal))
                else {
                    return Ok(false);
                };
                self.policy_requirements(
                    subject.machine,
                    &input.selected,
                    &formal.qualifications,
                    formal
                        .projected_qualifications
                        .iter()
                        .chain(&formal.additional_input_qualifications),
                    true,
                    &mut requirements,
                )?;
            }
            if self.has_any_operation_rule_outside(&requirements, allowed_domains) {
                return Ok(false);
            }
            let Ok(callers) = self.callers_with_root(&subject, checked_root) else {
                return Ok(false);
            };
            if retained && callers.subjects.is_empty() && !callers.has_empty_actuals {
                return Ok(false);
            }
            walk.follow(!requirements.is_empty(), callers);
        }
        Ok(true)
    }

    pub(super) fn operation(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        input: usize,
    ) -> Judged<()> {
        let (operation, source) = self
            .analysis
            .storage_access(machine, (position, input))
            .ok_or_else(|| failure(machine, "memory access lost its original operand"))?;
        let query = match source {
            DescriptorFlowSource::Location(location) => {
                DescriptorContentsQuery::from_location(location)
            }
            DescriptorFlowSource::Contents(query) => query.clone(),
            DescriptorFlowSource::Unavailable(_) => {
                return Err(failure(
                    machine,
                    "the compiler cannot identify the memory this operation uses",
                ));
            }
        };
        let bytes = self
            .block(machine, position.0)?
            .operations
            .get(position.1 as usize)
            .and_then(|operation| ByteSequenceAccess::for_operation(&operation.kind));
        self.memory_query(machine, position, operation, query, bytes)
    }

    pub(super) fn memory_query(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        operation: AccessOperation,
        query: DescriptorContentsQuery,
        bytes: Option<ByteSequenceAccess>,
    ) -> Judged<()> {
        let block = self.block(machine, position.0)?;
        if position.1 as usize == block.operations.len()
            && operation == AccessOperation::Read
            && let Terminator::StructuralCase {
                source,
                path,
                cases,
            } = &block.terminator
            && query.root == *source
            && self
                .descriptor(machine)?
                .place_types
                .get(source)
                .and_then(|root_type| {
                    contents_membership_path(self.analysis.type_index(), *root_type, &query.steps)
                })
                .as_deref()
                == Some(path)
        {
            // Matching reads the tag and the bound scalar payloads. Passing an
            // intact structural payload along an edge preserves its own policy.
            for case in cases {
                for field in &case.payload_fields {
                    use crate::descriptor_lifetimes::DescriptorPathSegment;
                    let mut payload = query.clone();
                    payload.steps.extend([
                        DescriptorContentsStep::Address(DescriptorPathSegment::Case(case.case)),
                        DescriptorContentsStep::Address(DescriptorPathSegment::Field(*field)),
                    ]);
                    self.check_query(machine, position, operation, payload, None, true)?;
                }
            }
            return self.check_query(machine, position, operation, query, bytes, false);
        }
        self.check_query(machine, position, operation, query, bytes, true)
    }

    pub(super) fn check_query(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        operation: AccessOperation,
        query: DescriptorContentsQuery,
        bytes: Option<ByteSequenceAccess>,
        include_contents: bool,
    ) -> Judged<()> {
        let mut requirements = Vec::new();
        self.requirements(
            machine,
            position,
            &query,
            include_contents,
            &mut requirements,
        )?;
        let check_source = |checker: &mut Self, source| {
            checker.subject(
                Subject {
                    machine,
                    position,
                    source,
                    active_principal: true,
                    public_input: None,
                },
                operation,
                include_contents,
                requirements.clone(),
            )
        };
        let bytes = if bytes == Some(ByteSequenceAccess::Bytes) {
            let root = self
                .descriptor(machine)?
                .place_types
                .get(&query.root)
                .copied()
                .ok_or_else(|| failure(machine, "byte access has no declared carrier"))?;
            let bytes = query
                .access_byte_carrier_indexed(self.analysis.type_index(), root)
                .flatten()
                .ok_or_else(|| failure(machine, "byte access has no checked sequence carrier"))?;
            Some(bytes)
        } else {
            None
        };
        // The displayed view can carry a policy of its own. Accessing a byte
        // also checks the policy on the storage lent to this view.
        if bytes.is_some_and(|bytes| bytes.is_borrowed()) {
            let origins = self
                .analysis
                .symbolic_contents_origins(machine, position, &query)
                .ok_or_else(|| failure(machine, "byte access has no checked backing"))?;
            for source in origins {
                if matches!(
                    source,
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
                ) {
                    continue;
                }
                check_source(self, source)?;
            }
        }
        let targets = match self.analysis.payload_targets(machine, position, &query) {
            Some(targets) => targets,
            None => {
                // A reference returned by `lease_get` / `lease_get_mutable`
                // points into paused local storage owned by a `SuspensionLease`
                // rather than local storage of the caller. When every origin of
                // the dereferenced reference is a checked lease projection,
                // enforce the displayed payload's policy rules directly.
                let lease_projection = query
                    .steps
                    .iter()
                    .position(|step| {
                        *step
                            == DescriptorContentsStep::Address(
                                crate::descriptor_lifetimes::DescriptorPathSegment::Referent,
                            )
                    })
                    .and_then(|index| {
                        let prefix = DescriptorContentsQuery {
                            root: query.root,
                            steps: query.steps[..index].to_vec(),
                        };
                        self.analysis
                            .symbolic_contents_origins(machine, position, &prefix)
                    })
                    .is_some_and(|origins| {
                        !origins.is_empty()
                            && origins.iter().all(|origin| {
                                let DescriptorSourceOrigin::Provider(provider) = origin else {
                                    return false;
                                };
                                self.module
                                    .boundary_machine(provider.boundary)
                                    .and_then(|boundary| boundary.declaration.as_ref())
                                    .is_some_and(|decl| {
                                        matches!(
                                            decl.execution,
                                            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                                language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                                                    | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                                            ) | terminal_psi::CheckedBoundaryExecution::CoreResident(
                                                language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                                                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                                                    | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                                                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                                                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                                            ) | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                                            | terminal_psi::CheckedBoundaryExecution::CoreEach(
                                                language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                                                    | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                                                    | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                                                    | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut
                                            )
                                        )
                                    })
                            })
                    });
                if lease_projection {
                    let subject = Subject {
                        machine,
                        position,
                        source: DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source: query.root,
                            projection: Projection::new(&[]),
                        }),
                        active_principal: true,
                        public_input: None,
                    };
                    self.rules(&subject, &subject, operation, requirements)?;
                    return Ok(());
                }
                if let Some(origins) = self.borrowed_view_origins(machine, position, &query) {
                    for source in origins {
                        check_source(self, source)?;
                    }
                    return Ok(());
                }
                return Err(failure(
                    machine,
                    "memory access has no complete live backing",
                ));
            }
        };
        for target in targets {
            let source = match target {
                DescriptorPayloadTarget::Incoming(query) => {
                    DescriptorSourceOrigin::IncomingContents {
                        query,
                        projection: Projection::new(&[]),
                    }
                }
                DescriptorPayloadTarget::Storage {
                    location,
                    completed: None,
                } => {
                    let path = self
                        .descriptor(machine)?
                        .location_path_indexed(self.analysis.type_index(), &location, None)
                        .ok_or_else(|| {
                            failure(machine, "memory access storage has no typed path")
                        })?;
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source: location.root,
                        projection: Projection::new(&path),
                    })
                }
                DescriptorPayloadTarget::Storage {
                    completed: Some(_), ..
                } => {
                    return Err(failure(
                        machine,
                        "the compiler cannot check access to this earlier stored value yet",
                    ));
                }
            };
            check_source(self, source)?;
        }
        Ok(())
    }
    pub(super) fn check_machine(
        &mut self,
        identity: MachineId,
        check_reads: bool,
        only_memory_rules: bool,
        static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    ) -> Judged<()> {
        let unresolved = || failure(identity, "a helper's memory accesses are unresolved");
        let accesses = match self
            .analysis
            .storage_access_frame(identity)
            .map_err(|detail| failure(identity, detail))?
        {
            Some(frame) => frame.to_vec(),
            None => {
                let bounded =
                    self.accesses_through_public_calls(identity, check_reads, only_memory_rules)?;
                if let Some(frame) = bounded {
                    frame
                } else {
                    // A helper inherits its callers' access rules. Its local proof
                    // can only account for this standalone generic declaration.
                    if sorted_index_by_u64_id(&self.incoming, identity.get(), |row| row.0.get())
                        .is_some()
                    {
                        return Err(unresolved());
                    }
                    let sites = isolated_requirement::sites(
                        self.module,
                        self.analysis.type_index(),
                        self.machine(identity)?,
                        self.descriptor(identity)?,
                        static_parameters,
                    )
                    .ok_or_else(unresolved)?;
                    self.analysis
                        .accesses_outside_isolated_calls(identity, &sites)
                        .map_err(|detail| failure(identity, detail))?
                        .ok_or_else(unresolved)?
                }
            }
        };
        for (position, input) in accesses {
            if !check_reads
                && only_memory_rules
                && self
                    .analysis
                    .storage_access(identity, (position, input))
                    .is_some_and(|(access_operation, _)| access_operation == AccessOperation::Read)
            {
                continue;
            }
            self.operation(identity, position, input)?;
        }
        let _ = self.descriptor(identity)?;
        Ok(())
    }
}
