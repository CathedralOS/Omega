// Adapts case-dispatch successors, owned cleanup rosters, normal-exit handbacks, and control-flow edges into `DescriptorMachine`.

use super::*;
use optimization_unit::OptimizationNode;

impl<'a, F, P> UnitFlowAdapter<'a, F, P>
where
    F: for<'node> Fn(&PsiOptimizationFunction, &'node OptimizationNode) -> Option<Cow<'node, O>>,
    P: Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool,
{
    pub(super) fn record_case_successors(
        &mut self,
        position: (BlockId, u32),
        node: &OptimizationNode,
        source: PlaceId,
        path: &[StructuralPathSegment],
        cases: &[abstract_operations::AbstractStructuralCaseSuccessor],
    ) -> Option<()> {
        let subject = match self.location(source, path, None) {
            Some(location) => DescriptorFlowSource::Location(location),
            None => DescriptorFlowSource::Contents(kernel::descriptor_contents_query_with_indexed(
                self.type_index,
                source,
                *self.graph.place_types.get(&source)?,
                path,
                None,
                |value| self.scalar_expressions.expression(value),
            )?),
        };
        let predicates = node
            .successors
            .iter()
            .map(|edge| {
                let mut matching = cases
                    .iter()
                    .filter(|case| case.psi_edge == edge.psi_edge && case.target == edge.target);
                let case = matching.next()?;
                matching.next().is_none().then_some((
                    kernel::DescriptorCasePredicate {
                        subject: subject.clone(),
                        case: case.case,
                    },
                    true,
                ))
            })
            .collect::<Option<Vec<_>>>()?;
        self.graph.case_successors.insert(position, predicates);
        Some(())
    }

    pub(super) fn adapt_cleanup_rosters(
        &mut self,
        position: (BlockId, u32),
        node: &OptimizationNode,
        operation: &O,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        // Terminators with outgoing edges attach cleanup actions to each edge;
        // normal exits have no successors so their cleanups live on the operation itself.
        if node.successors.is_empty() {
            if matches!(
                operation,
                O::Return { .. } | O::ReturnUnit { .. } | O::ReturnStructural { .. }
            ) {
                for (edge, actions) in operation.cleanup_rosters() {
                    self.adapt_cleanup_roster(position, edge, actions, step)?;
                }
            }
        } else {
            for edge in &node.successors {
                self.adapt_cleanup_roster(
                    position,
                    edge.psi_edge,
                    edge.cleanup_actions.as_slice(),
                    step,
                )?;
            }
        }
        Some(())
    }

    fn adapt_cleanup_roster(
        &mut self,
        position: (BlockId, u32),
        edge: semantic_vocabulary::EdgeId,
        actions: &[terminal_psi::TerminalAffineCleanupAction],
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        if actions.is_empty() {
            return Some(());
        }
        for (action_ordinal, action) in actions.iter().enumerate() {
            let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action else {
                continue;
            };
            let declaration = self.type_index.find(cleanup.structural_type)?;
            let selection = declaration.nominal_cleanup.as_ref()?;
            if selection.declaration.identity() != declaration.identity
                || selection.cleanup_machine != Some(cleanup.cleanup_machine)
                || cleanup.subject.access != StructuralAccess::Owned
                || cleanup
                    .subject
                    .path
                    .contains(&StructuralPathSegment::Referent)
                || cleanup
                    .claim_transfers
                    .iter()
                    .any(|transfer| transfer.argument_index != 0)
            {
                return None;
            }
            if runtime_structural_path_tip(
                self.type_index,
                *self.graph.place_types.get(&cleanup.subject.place)?,
                &cleanup.subject.path,
            )?
            .id != cleanup.structural_type
            {
                return None;
            }
            let callee = self.find_function(cleanup.cleanup_machine)?;
            if !matches!(
                callee.result,
                abstract_operations::AbstractFunctionResult::Unit
            ) || !callee.parameters.is_empty()
            {
                return None;
            }
            let [formal] = callee.structural_parameters.as_ref() else {
                return None;
            };
            if formal.position != 0
                || formal.structural_type != cleanup.structural_type
                || formal.access != StructuralAccess::Owned
                || formal.multiplicity
                    != terminal_semantics::plain_affine::declared_multiplicity(
                        declaration,
                        formal.access,
                    )
            {
                return None;
            }
            let call = machine_invocation_for_signature_indexed(
                DescriptorInvocationOwner::Cleanup {
                    edge,
                    action_ordinal: u32::try_from(action_ordinal).ok()?,
                },
                self.type_index,
                self.slot_kind,
                DescriptorMachineSignature {
                    machine: callee.machine,
                    structural_parameters: &callee.structural_parameters,
                    result: callee.result.structural(),
                },
                std::slice::from_ref(&cleanup.subject),
                None,
                std::iter::once(self.graph.place_types.get(&cleanup.subject.place).copied()),
            )?;
            if call.arguments.iter().any(Option::is_none)
                || call.argument_contents.iter().any(Option::is_none)
            {
                return None;
            }
            step.inputs.extend(
                call.arguments
                    .iter()
                    .flatten()
                    .cloned()
                    .map(|input| (Some(input), None)),
            );
            kernel::insert_invocation(&mut self.graph.calls, position, call)?;
        }
        Some(())
    }

    pub(super) fn record_normal_exit_handbacks(&self, step: &mut DescriptorFlowStep) -> Option<()> {
        for parameter in self.function.structural_parameters.iter() {
            if matches!(
                parameter.access,
                terminal_psi::exclusive_borrow_pair_pattern!()
            ) {
                step.inputs.extend(
                    self.slot_kind
                        .slots_indexed(self.type_index, parameter.place, parameter.structural_type)?
                        .into_iter()
                        .map(|input| (Some(input), None)),
                );
            }
        }
        Some(())
    }

    pub(super) fn adapt_successors(
        &mut self,
        block: &optimization_unit::OptimizationBlock,
        index: usize,
        position: (BlockId, u32),
        node: &OptimizationNode,
        operation: &O,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        if node.successors.is_empty() {
            if index + 1 < block.operations().len() {
                // A fallthrough has exactly one edge. The default growth
                // policy would retain four large edge records per instruction.
                step.successors.reserve_exact(1);
                step.successors.push(DescriptorFlowEdge {
                    borrowed_header_ends: std::sync::Arc::clone(&self.empty_header_ends),
                    edge: None,
                    effects: Vec::new(),
                    definitions: Vec::new(),
                    target: (block.id, position.1 + 1),
                    parameters: Vec::new(),
                    bindings: Vec::new(),
                });
            }
            return Some(());
        }
        step.successors.reserve_exact(node.successors.len());
        for edge in &node.successors {
            let target = self.find_unique_block(edge.target)?;
            if target.structural_parameters.len() != edge.structural_bindings.len() {
                return None;
            }
            if let O::StructuralCase {
                source,
                path,
                cases,
                ..
            } = operation
            {
                let mut matching = cases
                    .iter()
                    .filter(|case| case.psi_edge == edge.psi_edge && case.target == edge.target);
                let case = matching.next()?;
                if matching.next().is_some()
                    || !edge.bindings.is_empty()
                    || case.payloads.len() != target.parameters.len()
                {
                    return None;
                }
                if !target.parameters.is_empty() {
                    let fields = target
                        .parameters
                        .iter()
                        .map(|parameter| {
                            let mut matching = case
                                .payloads
                                .iter()
                                .filter(|payload| payload.parameter == parameter.value);
                            let payload = matching.next()?;
                            (matching.next().is_none()
                                && payload.scalar_type == parameter.scalar_type)
                                .then_some(payload.field)
                        })
                        .collect::<Option<Vec<_>>>()?;
                    let captured = kernel::case_payload_scalar_types_indexed(
                        self.type_index,
                        *self.graph.place_types.get(source)?,
                        path,
                        case.case,
                        &fields,
                    )
                    .ok()?;
                    if captured
                        .iter()
                        .zip(&target.parameters)
                        .any(|(actual, parameter)| *actual != parameter.scalar_type)
                    {
                        return None;
                    }
                }
                if self.retain_scalar_reachability {
                    self.graph
                        .payload_scalar_bindings
                        .insert((position, step.successors.len()), Vec::new());
                }
            } else if self.retain_scalar_reachability {
                let scalar_bindings = target
                    .parameters
                    .iter()
                    .map(|parameter| {
                        let binding = edge.binding(parameter.value)?;
                        let value = self.scalar_expressions.expression(binding.argument)?;
                        (value.scalar_type() == parameter.scalar_type)
                            .then_some((parameter.value, value))
                    })
                    .collect::<Option<Vec<_>>>()?;
                self.graph
                    .payload_scalar_bindings
                    .insert((position, step.successors.len()), scalar_bindings);
            } else {
                for parameter in &target.parameters {
                    let binding = edge.binding(parameter.value)?;
                    if self.scalar_expressions.scalar_type(binding.argument)
                        != Some(parameter.scalar_type)
                    {
                        return None;
                    }
                }
            }
            let parameters = target
                .structural_parameters
                .iter()
                .map(|parameter| DescriptorLocation::whole(parameter.place))
                .collect::<Vec<_>>();
            let mut bindings = Vec::with_capacity(target.structural_parameters.len());
            let mut definitions = Vec::with_capacity(edge.cleanup_actions.len());
            for parameter in &target.structural_parameters {
                let mut matching = edge
                    .structural_bindings
                    .iter()
                    .filter(|binding| binding.parameter == parameter.place);
                let binding = matching.next()?;
                if matching.next().is_some() || binding.argument.access != parameter.access {
                    return None;
                }
                let source = if let Some(source) =
                    self.location(binding.argument.place, &binding.argument.path, None)
                {
                    DescriptorFlowSource::Location(source)
                } else {
                    step.may_escape = true;
                    DescriptorFlowSource::from_query(
                        binding.argument.place,
                        kernel::descriptor_contents_query_indexed(
                            self.type_index,
                            binding.argument.place,
                            *self.graph.place_types.get(&binding.argument.place)?,
                            &binding.argument.path,
                            None,
                        ),
                    )
                };
                step.inputs.push((Some(source.observation()), None));
                if parameter.access == StructuralAccess::Owned
                    && parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
                {
                    definitions.push(source.observation());
                }
                let mut flow_binding = DescriptorFlowBinding::new(
                    source,
                    DescriptorLocation::whole(parameter.place),
                    binding.argument.access,
                    parameter.access,
                )?;
                // When a structural block argument indexes at runtime, we cannot name
                // a single static cell; capture the static prefix plus the runtime
                // suffix projection anchored at this step instead.
                if flow_binding.source.exact_location().is_none()
                    && let Some(index) = binding
                        .argument
                        .path
                        .iter()
                        .position(|step| step.runtime_index().is_some())
                {
                    let descriptor = self.location(
                        binding.argument.place,
                        &binding.argument.path[..index],
                        None,
                    )?;
                    flow_binding.captured_storage = Some((
                        descriptor,
                        Projection::new(&binding.argument.path[index..]).at(position),
                    ));
                }
                bindings.push(flow_binding);
            }
            for action in &edge.cleanup_actions {
                definitions.push(self.location(action.place(), action.path(), None)?);
            }
            step.successors.push(DescriptorFlowEdge {
                borrowed_header_ends: std::sync::Arc::clone(&self.empty_header_ends),
                edge: Some(edge.psi_edge),
                effects: Vec::new(),
                definitions,
                target: (edge.target, 0),
                parameters,
                bindings,
            });
        }
        Some(())
    }
}
