// Lowers block terminators into successor arrival edges, structural returns,
// terminal invocations, cleanup rosters, and normal-exit borrow handbacks.

use super::*;
use crate::descriptors::descriptor_lifetimes::{
    DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource,
};
use semantic_vocabulary::ScalarTerm;

enum ScalarArrival<'a> {
    Values(&'a [semantic_vocabulary::ValueId]), // Ordinary jump/conditional scalar arguments.
    CasePayload {
        source: PlaceId,
        path: &'a [StructuralPathSegment],
        case: semantic_vocabulary::StructuralCaseId,
        fields: &'a [semantic_vocabulary::StructuralFieldId],
    }, // `StructuralCase` branch binding payload fields directly from the dispatched sum's storage.
}

impl FlowAdapter<'_> {
    pub(super) fn adapt_term_row(
        &mut self,
        block_id: BlockId,
        operation_count: usize,
        terminator_row: &TermRow,
        slab: &WaveBodySlab,
    ) -> Option<()> {
        *self.failure_position = None;
        *self.failure_successor = None;
        *self.failure_detail = None;
        let position = (block_id, u32::try_from(operation_count).ok()?);
        *self.failure_position = Some(position);

        let tag = terminator_row.term_tag()?;
        match tag {
            TermTag::Crash | TermTag::EliminateEmpty => {
                let mut step = DescriptorFlowStep::default();
                if self.graph.normal_exits.last() == Some(&position) {
                    self.record_normal_exit_handbacks(&mut step)?;
                }
                if self.graph.flow.insert(position, step).is_some() {
                    *self.failure_detail =
                        Some("descriptor terminator repeats an existing storage-flow position");
                    return None;
                }
                Some(())
            }
            TermTag::Return | TermTag::ReturnUnit if terminator_row.aux_b == 0 => {
                let mut step = DescriptorFlowStep::default();
                self.graph.normal_exits.push(position);
                self.record_normal_exit_handbacks(&mut step)?;
                if self.graph.flow.insert(position, step).is_some() {
                    *self.failure_detail =
                        Some("descriptor terminator repeats an existing storage-flow position");
                    return None;
                }
                Some(())
            }
            TermTag::Return
            | TermTag::ReturnUnit
            | TermTag::Jump
            | TermTag::Conditional
            | TermTag::StructuralCase
            | TermTag::ReturnStructural
            | TermTag::InvokeNoNormal
            | TermTag::ExternalCompletion
            | TermTag::PrivilegeExit => {
                let terminator = terminator_row.decode_terminator(slab);
                self.adapt_terminator(block_id, operation_count, &terminator)
            }
        }
    }

    pub(super) fn adapt_terminator(
        &mut self,
        block_id: BlockId,
        operation_count: usize,
        terminator: &Terminator,
    ) -> Option<()> {
        *self.failure_position = None;
        *self.failure_successor = None;
        *self.failure_detail = None;
        let position = (block_id, u32::try_from(operation_count).ok()?);
        *self.failure_position = Some(position);

        let mut step = DescriptorFlowStep::default();
        match terminator {
            Terminator::Jump {
                edge: identity,
                target,
                arguments,
                structural_arguments,
                ..
            } => self.record_arrival_edge(
                position,
                *identity,
                *target,
                ScalarArrival::Values(arguments),
                structural_arguments,
                &mut step,
            )?,
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for successor in [when_true, when_false] {
                    self.record_arrival_edge(
                        position,
                        successor.edge,
                        successor.target,
                        ScalarArrival::Values(&successor.arguments),
                        &successor.structural_arguments,
                        &mut step,
                    )?;
                }
            }
            Terminator::StructuralCase {
                source,
                path,
                cases,
            } => {
                for case in cases {
                    self.record_arrival_edge(
                        position,
                        case.edge,
                        case.target,
                        ScalarArrival::CasePayload {
                            source: *source,
                            path,
                            case: case.case,
                            fields: &case.payload_fields,
                        },
                        &case.structural_arguments,
                        &mut step,
                    )?;
                }
            }
            Terminator::ReturnStructural { source, .. } => {
                self.adapt_return_structural(terminator, position, *source, &mut step)?;
            }
            Terminator::Crash { .. } | Terminator::EliminateEmpty { .. } => {}
            Terminator::ExternalCompletion {
                boundary,
                kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                arguments,
                structural_arguments,
                ..
            } if self.is_scalar_process_exit(*boundary, arguments, structural_arguments) => {}
            Terminator::ExternalCompletion {
                structural_arguments,
                ..
            }
            | Terminator::InvokeNoNormal {
                structural_arguments,
                ..
            } => {
                self.adapt_terminal_invocation(
                    terminator,
                    position,
                    structural_arguments,
                    &mut step,
                )?;
            }
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::PrivilegeExit { .. } => {
                self.graph.normal_exits.push(position);
            }
        }

        self.adapt_cleanup_rosters(terminator, position, &mut step)?;
        self.attach_successor_cleanup_definitions(terminator, &mut step)?;

        // The case test reads its tag. An argument on that same edge can still
        // expose the whole value, as can a terminal invocation or cleanup.
        for argument in terminator
            .successor_storage_transfers()
            .flat_map(|(_, arguments)| arguments)
            .chain(
                terminator
                    .declared_invocation()
                    .into_iter()
                    .flat_map(|(_, call)| call.structural_arguments),
            )
        {
            if argument.access != terminal_psi::StructuralAccess::Owned {
                self.local_homes.observe(argument.place, None);
            }
            let observed = self.location(argument.place, &argument.path, None);
            self.private_tags.observe(argument.place, observed.as_ref());
        }
        for (_, actions) in terminator.cleanup_rosters() {
            for action in actions {
                if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    self.local_homes.observe(cleanup.subject.place, None);
                    let observed =
                        self.location(cleanup.subject.place, &cleanup.subject.path, None);
                    self.private_tags
                        .observe(cleanup.subject.place, observed.as_ref());
                }
            }
        }

        if let Terminator::StructuralCase {
            source,
            path,
            cases,
        } = terminator
        {
            *self.failure_detail =
                Some("descriptor case terminator has no checked subject projection");
            let location = self.location(*source, path, None);
            let subject = match &location {
                Some(location) => DescriptorFlowSource::Location(location.clone()),
                None => DescriptorFlowSource::Contents(
                    super::super::contents::descriptor_contents_query_with_indexed(
                        self.zeroed_cases.types(),
                        *source,
                        *self.graph.place_types.get(source)?,
                        path,
                        None,
                        |value| self.scalar_expression(value),
                    )?,
                ),
            };
            // Matching inspects the sum's discriminant and any bound payload
            // fields (`domains.md`, "Governed subjects and operations").
            step.inputs.push((
                location,
                Some((access_vocabulary::AccessOperation::Read, subject.clone())),
            ));
            self.graph.case_successors.insert(
                position,
                cases.iter().map(|case| {
                    (
                        DescriptorCasePredicate {
                            subject: subject.clone(),
                            case: case.case,
                        },
                        true,
                    )
                }),
            );
        }

        if self.scalar_premises
            && let Terminator::Conditional { condition, .. } = terminator
            && let Some(term) = self.scalar_expression(*condition)
        {
            self.graph.payload_edge_predicates.insert(
                position,
                [
                    Some(semantic_vocabulary::Proposition::Equal(
                        ScalarTerm::Boolean(true),
                        term.clone(),
                    )),
                    Some(semantic_vocabulary::Proposition::Equal(
                        ScalarTerm::Boolean(false),
                        term,
                    )),
                ],
            );
        }

        if self.graph.normal_exits.last() == Some(&position) {
            self.record_normal_exit_handbacks(&mut step)?;
        }

        if self.graph.flow.insert(position, step).is_some() {
            *self.failure_detail =
                Some("descriptor terminator repeats an existing storage-flow position");
            return None;
        }
        Some(())
    }

    fn record_arrival_edge(
        &mut self,
        position: DescriptorPosition,
        identity: semantic_vocabulary::EdgeId,
        target: semantic_vocabulary::BlockId,
        scalar_arrival: ScalarArrival<'_>,
        arguments: &[StructuralArgument],
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        *self.failure_successor = Some((identity, target));
        let result = (|| -> Result<(), &'static str> {
            let block = self
                .unique_block_header(target)
                .ok_or("descriptor arrival has no unique target block")?;
            if arguments.len() != block.structural_parameters.len() {
                return Err("descriptor arrival structural arity differs from target parameters");
            }
            let scalar_bindings = match scalar_arrival {
                ScalarArrival::Values(arguments) => {
                    if arguments.len() != block.parameters.len() {
                        return Err(
                            "descriptor arrival scalar arity differs from target parameters",
                        );
                    }
                    if self.scalar_premises {
                        block
                            .parameters
                            .iter()
                            .zip(arguments)
                            .map(|(parameter, actual)| {
                                let value = self.scalar_expression(*actual).ok_or(
                                    "descriptor arrival scalar operand has no current typed expression",
                                )?;
                                if value.scalar_type() != parameter.scalar_type {
                                    return Err(
                                        "descriptor arrival scalar type differs from target parameter",
                                    );
                                }
                                Ok((parameter.id, value))
                            })
                            .collect::<Result<Vec<_>, _>>()?
                    } else {
                        if !block.parameters.is_empty() {
                            let value_types = self.scalar_value_types();
                            for (parameter, actual) in block.parameters.iter().zip(arguments) {
                                let actual_type = value_types.unique_type(*actual).ok_or(
                                    "descriptor arrival scalar operand has no current typed expression",
                                )?;
                                if actual_type != parameter.scalar_type {
                                    return Err(
                                        "descriptor arrival scalar type differs from target parameter",
                                    );
                                }
                            }
                        }
                        Vec::new()
                    }
                }
                ScalarArrival::CasePayload {
                    source,
                    path,
                    case,
                    fields,
                } => {
                    if fields.len() != block.parameters.len() {
                        return Err(
                            "descriptor arrival case payload arity differs from target parameters",
                        );
                    }
                    let root = *self
                        .graph
                        .place_types
                        .get(&source)
                        .ok_or("descriptor arrival case payload has no declared source type")?;
                    let captured = super::super::scalar_contracts::case_payload_scalar_types_in(
                        self.zeroed_cases.types(),
                        root,
                        path,
                        case,
                        fields,
                    )?;
                    if captured
                        .iter()
                        .zip(block.parameters)
                        .any(|(actual, parameter)| *actual != parameter.scalar_type)
                    {
                        return Err(
                            "descriptor arrival case payload type differs from target parameter",
                        );
                    }
                    Vec::new()
                }
            };
            if self.scalar_premises {
                self.graph
                    .payload_scalar_bindings
                    .insert((position, step.successors.len()), scalar_bindings);
            }
            let parameters = block
                .structural_parameters
                .iter()
                .map(|parameter| DescriptorLocation::whole(parameter.place))
                .collect::<Vec<_>>();
            let mut bindings = Vec::with_capacity(arguments.len());
            let mut definitions = Vec::new();
            for (argument, parameter) in arguments.iter().zip(block.structural_parameters) {
                if argument.access != parameter.access {
                    return Err("descriptor arrival access differs from target parameter");
                }
                let source =
                    if let Some(source) = self.location(argument.place, &argument.path, None) {
                        DescriptorFlowSource::Location(source)
                    } else {
                        DescriptorFlowSource::from_query(
                            argument.place,
                            super::super::contents::descriptor_contents_query_indexed(
                                self.zeroed_cases.types(),
                                argument.place,
                                *self.graph.place_types.get(&argument.place).ok_or(
                                    "descriptor arrival structural source has no declared type",
                                )?,
                                &argument.path,
                                None,
                            ),
                        )
                    };
                step.inputs.push((Some(source.observation()), None));
                if parameter.access == StructuralAccess::Owned
                    && (parameter.multiplicity != StructuralMultiplicity::Unrestricted
                        || self
                            .zeroed_cases
                            .types()
                            .contains_reference(parameter.structural_type))
                {
                    definitions.push(source.observation());
                }
                let mut binding = DescriptorFlowBinding::new(
                    source,
                    DescriptorLocation::whole(parameter.place),
                    argument.access,
                    parameter.access,
                )
                .ok_or("descriptor arrival has no valid source-to-parameter binding")?;
                if binding.source.exact_location().is_none() {
                    binding.captured_storage = self.graph.indexed_argument_storage(
                        self.zeroed_cases.types(),
                        position,
                        argument,
                    )?;
                }
                binding.source_access =
                    crate::storage::arrival_storage::structural_projection_authority_in(
                        self.machine,
                        self.zeroed_cases.types(),
                        argument,
                    )
                    .ok_or(
                        "descriptor arrival structural source has no exact projection authority",
                    )?;
                if binding.source.exact_location().is_none() {
                    let types = self.zeroed_cases.types();
                    let parent_type = binding.indexed_borrow_source().and_then(|parent| {
                        let root = *self.graph.place_types.get(&parent.root)?;
                        let view = types.descriptor_location_type(root, &parent.path)?;
                        types.find(view)
                    });
                    // The successor holds the indexed address and the
                    // element's loan observations. Moving them into a local
                    // header keeps its source live through uses of that header.
                    let tracked_element = matches!(
                        parent_type.map(|declaration| &declaration.shape),
                        Some(StructuralTypeShape::ElementView { element, .. })
                            if *element == parameter.structural_type
                    ) && self
                        .slot_kind
                        .has_owned_inventory_indexed(types, parameter.structural_type);
                    step.may_escape |= !tracked_element;
                }
                bindings.push(binding);
            }
            step.successors.push(DescriptorFlowEdge {
                borrowed_header_ends: Default::default(),
                edge: None,
                effects: Vec::new(),
                definitions,
                target: (target, 0),
                parameters,
                bindings,
            });
            Ok(())
        })();
        if let Err(detail) = result {
            *self.failure_detail = Some(detail);
            return None;
        }
        *self.failure_successor = None;
        Some(())
    }

    fn adapt_return_structural(
        &mut self,
        terminator: &Terminator,
        position: DescriptorPosition,
        source: PlaceId,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let mut uninhabited_exit = false;
        if let Some(returns) = &mut self.graph.returns {
            *self.failure_detail = Some("descriptor structural return source has no declared type");
            let actual = *self.graph.place_types.get(&source)?;
            *self.failure_detail =
                Some("descriptor structural return has no declared structural result");
            let expected = self.machine.result.structural()?.structural_type;
            if actual != expected {
                // Match `ReturnSources::validate_return`: an owned `ProvedEmpty`
                // value terminates control without producing a normal result of
                // `expected`, so treat it like `EliminateEmpty`.
                let uninhabited = crate::inhabitation::Inhabitation::prepare(
                    &crate::inhabitation::TerminalContracts::from_slice(
                        &self.module.types.structural_types,
                    ),
                )
                .ok()
                .zip(crate::normal_completion::ReturnSources::new(self.machine).ok())
                .and_then(|(inhabitation, sources)| {
                    sources
                        .is_uninhabited_return(terminator, &inhabitation)
                        .ok()
                })
                .unwrap_or(false);
                if !uninhabited {
                    *self.failure_detail = Some(
                        "descriptor structural return source type differs from declared result",
                    );
                    return None;
                }
                uninhabited_exit = true;
            } else {
                returns.push((position, DescriptorLocation::whole(source)));
            }
        }
        step.inputs
            .push((Some(DescriptorLocation::whole(source)), None));
        if !uninhabited_exit {
            step.may_escape = true;
            self.graph.normal_exits.push(position);
        }
        Some(())
    }

    /// A canonical `ProcessExit` completion with only non-address scalar
    /// operands ends the execution domain without returning or reaching any
    /// caller structural storage. Keep any structural operand or mismatched
    /// boundary conservative so `adapt_terminal_invocation` marks it unresolved.
    fn is_scalar_process_exit(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        arguments: &[ValueId],
        structural_arguments: &[StructuralArgument],
    ) -> bool {
        if !structural_arguments.is_empty() {
            return false;
        }
        let Some(declaration) = self.module.boundary_machine(boundary) else {
            return false;
        };
        if declaration.completion
            != terminal_psi::BoundaryCompletion::External(
                semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            )
            || !declaration.structural_parameters.is_empty()
            || declaration.attachment.is_some()
            || arguments.len() != declaration.scalar_parameters.len()
        {
            return false;
        }
        let value_types = self.scalar_value_types();
        arguments
            .iter()
            .zip(&declaration.scalar_parameters)
            .all(|(actual, declared)| {
                matches!(
                    declared,
                    semantic_vocabulary::ScalarType::Integer(integer) if !integer.is_address()
                ) && value_types.unique_type(*actual) == Some(*declared)
            })
    }

    fn adapt_terminal_invocation(
        &mut self,
        terminator: &Terminator,
        position: DescriptorPosition,
        structural_arguments: &[StructuralArgument],
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let call = if let Some(inputs) = terminator.module_invocation()
            && inputs.required_contract.is_none()
            && let Some(callee) = terminal_graph_machine(self.machines, inputs.callee)
        {
            *self.failure_detail =
                Some("descriptor terminal invocation does not match its callee header");
            let scalar_expressions = &self.scalar_expressions;
            let machine = self.machine;
            let scalar_formals = &self.scalar_formals;
            let selector = |value| {
                let expressions = scalar_expressions.get_or_init(|| {
                    super::super::payload_predicates::TerminalScalarExpressions::new(machine)
                });
                super::super::entry_selector(expressions.expression(value)?, |id| {
                    scalar_formals.binary_search(&id).is_ok()
                })
            };
            let module = self.module;
            let machine = self.machine;
            let zeroed_cases = self.zeroed_cases;
            let machine_slots = self.machine_slots;
            let address_index = &self.address_index;
            let return_sources = &self.return_sources;
            let address_origin = |actual| {
                let machine_index = address_index.get_or_init(|| {
                    crate::storage::native_borrows::MachineAddressIndex::new(machine)
                });
                let mut return_sources = return_sources.borrow_mut();
                crate::storage::native_borrows::address_origin_indexed(
                    module,
                    zeroed_cases.types(),
                    machine_slots,
                    machine_index,
                    &mut return_sources,
                    actual,
                )
            };
            Some(self.graph.direct_invocation(
                self.tracks_native_addresses,
                position,
                self.zeroed_cases.types(),
                callee,
                self.slot_kind,
                semantic_vocabulary::InvocationSite::InvokeNoNormal(terminator.edge()),
                inputs,
                None,
                address_origin,
                selector,
            )?)
        } else {
            None
        };
        if !call.as_ref().is_some_and(|call| {
            call.arguments.iter().all(Option::is_some)
                && !matches!(
                    call.target,
                    DescriptorInvocationTarget::Public {
                        invalidates_contents: true,
                        ..
                    }
                )
        }) {
            // An absent result never proves that a call writes
            // nothing. Unknown and public calls keep the same
            // conservative invalidation until their owner serves them.
            self.graph.unresolved_contents_writes.insert(position);
        }
        match call {
            Some(call) => {
                *self.failure_detail = Some(
                    "descriptor terminal invocation conflicts with an existing call at this site",
                );
                insert_invocation(&mut self.graph.calls, position, call)?;
            }
            None => {
                self.graph.calls.insert(position, None);
            }
        }
        step.inputs.reserve(structural_arguments.len());
        for argument in structural_arguments {
            if let Some(source) = self.location(argument.place, &argument.path, None) {
                step.inputs.push((Some(source), None));
            } else {
                step.inputs
                    .push((Some(DescriptorLocation::whole(argument.place)), None));
            }
        }
        step.may_escape = true;
        Some(())
    }

    fn adapt_cleanup_rosters(
        &mut self,
        terminator: &Terminator,
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        for (edge, actions) in terminator.cleanup_rosters() {
            for (action_ordinal, action) in actions.iter().enumerate() {
                if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    let callee = crate::nominal_cleanup::owned_target(
                        self.zeroed_cases
                            .types()
                            .find(cleanup.structural_type)
                            .into_iter(),
                        self.callee_machine(cleanup.cleanup_machine).into_iter(),
                        cleanup,
                    )
                    .inspect_err(|reason| *self.failure_detail = Some(*reason))
                    .ok()?;
                    *self.failure_detail =
                        Some("descriptor terminal cleanup subject has no declared root type");
                    let root = *self.graph.place_types.get(&cleanup.subject.place)?;
                    *self.failure_detail =
                        Some("descriptor terminal cleanup subject has no exact projected type");
                    if crate::runtime_structural_path_tip(
                        self.zeroed_cases.types(),
                        root,
                        &cleanup.subject.path,
                    )?
                    .id != cleanup.structural_type
                    {
                        *self.failure_detail = Some(
                            "descriptor terminal cleanup subject type differs from its declared carrier",
                        );
                        return None;
                    }
                    *self.failure_detail =
                        Some("descriptor terminal cleanup action ordinal is out of range");
                    let action_ordinal = u32::try_from(action_ordinal).ok()?;
                    *self.failure_detail =
                        Some("descriptor terminal cleanup has no exact invocation correspondence");
                    let call = machine_invocation(
                        DescriptorInvocationOwner::Cleanup {
                            edge,
                            action_ordinal,
                        },
                        self.zeroed_cases.types(),
                        self.slot_kind,
                        callee,
                        std::slice::from_ref(&cleanup.subject),
                        None,
                        std::iter::once(Some(root)),
                    )?;
                    // A known cleanup requires the same exact actual
                    // correspondence as a source call. An opaque frame
                    // cannot replace its retained executable effects.
                    if call.arguments.iter().any(Option::is_none)
                        || call.argument_contents.iter().any(Option::is_none)
                    {
                        *self.failure_detail = Some(
                            "descriptor terminal cleanup has unresolved actual backing or contents",
                        );
                        return None;
                    }
                    step.inputs.extend(
                        call.arguments
                            .iter()
                            .flatten()
                            .cloned()
                            .map(|input| (Some(input), None)),
                    );
                    *self.failure_detail = Some(
                        "descriptor terminal cleanup conflicts with an existing call at this site",
                    );
                    insert_invocation(&mut self.graph.calls, position, call)?;
                }
            }
        }
        Some(())
    }

    fn attach_successor_cleanup_definitions(
        &mut self,
        terminator: &Terminator,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        // Selected-edge disposal is a real carrier disposition.
        // Keep its definitions apart from the destination roster:
        // every binding reads the old frontier before both are killed.
        if terminator.successor_edge_iter().count() != step.successors.len() {
            *self.failure_detail =
                Some("descriptor terminator successor count differs from reconstructed arrivals");
            return None;
        }
        for ((identity, target), edge) in terminator.successor_edge_iter().zip(&mut step.successors)
        {
            *self.failure_successor = Some((identity, target));
            if edge.target != (target, 0) {
                *self.failure_detail = Some(
                    "descriptor terminator successor target differs from reconstructed arrival",
                );
                return None;
            }
            edge.edge = Some(identity);
            *self.failure_detail =
                Some("descriptor terminator successor has no exact cleanup roster");
            let (_, cleanup) = terminator
                .cleanup_rosters()
                .find(|(at, _)| *at == identity)?;
            for action in cleanup {
                *self.failure_detail =
                    Some("descriptor terminator cleanup has no exact disposal location");
                edge.definitions
                    .push(self.location(action.place(), action.path(), None)?);
            }
            if edge.definitions.len() > 1
                && !edge.definitions.windows(2).all(|pair| pair[0] < pair[1])
            {
                if !edge.definitions.is_sorted() {
                    edge.definitions.sort_unstable();
                }
                edge.definitions.dedup();
            }
            *self.failure_successor = None;
        }
        Some(())
    }

    fn record_normal_exit_handbacks(&mut self, step: &mut DescriptorFlowStep) -> Option<()> {
        for parameter in &self.machine.structural_parameters {
            if matches!(
                parameter.access,
                terminal_psi::exclusive_borrow_pair_pattern!()
            ) {
                *self.failure_detail =
                    Some("descriptor normal exit has no complete borrowed parameter slots");
                let inventory = self.slot_kind.handback_inventory(
                    self.zeroed_cases.types(),
                    parameter.place,
                    parameter.structural_type,
                    parameter.access,
                )?;
                step.inputs
                    .extend(inventory.slots.into_iter().map(|input| (Some(input), None)));
                for contents in inventory.unknown_contents {
                    if contents.kind == super::super::UnknownContentsKind::Referent {
                        return None;
                    }
                    let mut carrier = contents.location;
                    if carrier.path.pop()? != DescriptorPathSegment::UnknownContents {
                        return None;
                    }
                    // Handback owes the intact unknown value. It
                    // does not resolve or end a hidden referent.
                    step.inputs.push((Some(carrier), None));
                }
            }
        }
        Some(())
    }
}
