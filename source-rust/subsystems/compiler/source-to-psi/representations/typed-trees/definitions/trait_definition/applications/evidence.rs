use super::AppliedTraitScope;
use crate::source_state::{
    TypedTrees,
    data::{TypeParameter, TypeParameterKind},
    machine::{GenericConformanceBound, Machine},
    signature::StateSignature,
};
use symbols::SymbolHandle;

#[derive(Clone)]
pub struct GenericBoundRequirement<'program> {
    pub signature: &'program StateSignature,
    pub application: AppliedTraitScope<'program>,
}

impl TypedTrees {
    // A valid path can visit at most one row per live symbol. A longer
    // walk must have repeated a parent, so it needs no visited set.
    fn has_lexical_inheritance_path(
        &self,
        mut current: SymbolHandle,
        declared_owner: SymbolHandle,
    ) -> bool {
        for _ in 0..self.symbols.symbols().nodes().len() {
            let Some(symbol) = self.symbols.try_get(current) else {
                return false;
            };
            if current == declared_owner {
                return true;
            }
            if symbol.parent == current {
                return false;
            }
            current = symbol.parent;
        }
        false
    }

    /// A const record retains its declared schema and original lexical binder.
    /// Naming a requirement supplies no record-construction or refinement proof.
    pub fn static_record_parameter_schema(
        &self,
        owner: SymbolHandle,
        binder: SymbolHandle,
    ) -> Result<Option<AppliedTraitScope<'_>>, String> {
        let Some(parameter_symbol) = self.symbols.try_get(binder) else {
            return Ok(None);
        };
        if parameter_symbol.kind != symbols::SymbolKind::TypeParameter {
            return Ok(None);
        }
        if !owner.is_valid() || !self.symbols.symbols().nodes().is_valid(owner) {
            return Err("static record caller has no current lexical owner".into());
        }
        let declared_owner = parameter_symbol.parent;
        if !declared_owner.is_valid() || !self.symbols.symbols().nodes().is_valid(declared_owner) {
            return Err("static record binder has no current declaration owner".into());
        }
        let declared = self.declaration_type_parameters(declared_owner);
        let mut candidates = declared
            .iter()
            .filter(|parameter| parameter.symbol == binder);
        let Some(parameter) = candidates.next() else {
            return Ok(None);
        };
        if candidates.next().is_some() {
            return Err("static record binder has repeated declaring rows".into());
        }
        let crate::source_state::data::TypeParameterKind::Const { type_reference } = parameter.kind
        else {
            return Ok(None);
        };
        let Some(schema) = self.static_record_schema(type_reference, declared_owner) else {
            return Ok(None);
        };
        if owner != declared_owner {
            let visible = self.declaration_type_parameters(owner);
            let mut occurrences = visible.iter().filter(|entry| entry.symbol == binder);
            if occurrences.next() != Some(parameter) || occurrences.next().is_some() {
                return Err("static record binder is outside its exact retained telescope".into());
            }
            if !self.has_lexical_inheritance_path(owner, declared_owner) {
                return Err("static record binder has no actual lexical inheritance path".into());
            }
        }
        Ok(Some(schema))
    }

    fn extract_frame_type_and_const_bindings(
        frame: &crate::callables::machine_instances::EnclosingInvocationFrame<'_>,
    ) -> Vec<(
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )> {
        frame
            .bindings
            .iter()
            .filter_map(|binding| match binding.value {
                crate::source_state::static_applications::StaticMachineBindingValue::Type(
                    reference,
                )
                | crate::source_state::static_applications::StaticMachineBindingValue::Const(
                    reference,
                ) => reference
                    .is_valid()
                    .then_some((binding.parameter, reference)),
                _ => None,
            })
            .collect()
    }

    fn instantiate_static_record_schema_in_frame<'program>(
        &'program self,
        frame: &crate::callables::machine_instances::EnclosingInvocationFrame<'_>,
        root: AppliedTraitScope<'program>,
        frame_bindings: &[(
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )],
        actual_for_lifetimes: Option<&AppliedTraitScope<'program>>,
    ) -> Result<AppliedTraitScope<'program>, String> {
        let inferred_lifetimes = if frame.lifetimes.is_empty()
            && let Some(actual) = actual_for_lifetimes
        {
            crate::callables::static_operand_binding::infer_owner_lifetime_bindings(
                self,
                frame.declaration,
                frame.argument_owner,
                &root,
                actual,
            )
            .ok_or_else(|| {
                "static record receiver has inconsistent owner lifetime bindings".to_owned()
            })?
        } else {
            Vec::new()
        };
        let lifetime_bindings = if frame.lifetimes.is_empty() {
            inferred_lifetimes.as_slice()
        } else {
            frame.lifetimes.as_slice()
        };
        root.under_invocation(
            self,
            frame.declaration,
            frame.argument_owner,
            frame_bindings,
            lifetime_bindings,
        )
        .ok_or_else(|| "static record receiver lost its instantiated schema".into())
    }

    /// Instantiate a const-record binder's declared schema at an enclosing
    /// specialization frame's retained static bindings and lifetimes.
    pub(crate) fn static_record_schema_in_frame<'program>(
        &'program self,
        frame: &crate::callables::machine_instances::EnclosingInvocationFrame<'_>,
        binder: SymbolHandle,
        actual_for_lifetimes: Option<&AppliedTraitScope<'program>>,
    ) -> Result<Option<AppliedTraitScope<'program>>, String> {
        let Some(root) = self.static_record_parameter_schema(frame.declaration, binder)? else {
            return Ok(None);
        };
        let frame_bindings = Self::extract_frame_type_and_const_bindings(frame);
        self.instantiate_static_record_schema_in_frame(
            frame,
            root,
            &frame_bindings,
            actual_for_lifetimes,
        )
        .map(Some)
    }

    /// The named implementations and the refined contracts a closed machine's
    /// record arguments must satisfy, including members its body never calls.
    pub fn refined_record_arguments(
        &self,
        receipt: &crate::source_state::MachineSpecialization,
    ) -> Result<Vec<(&super::super::Conformance, AppliedTraitScope<'_>)>, String> {
        // Lowering must validate the entire receipt before checking any
        // selected implementation against its bound.
        let mut selections = Vec::new();
        self.visit_refined_record_arguments(receipt, |selected, bound| {
            selections.push((selected, bound));
        })?;
        Ok(selections)
    }

    /// Visit refined record arguments in retained binding order. A later
    /// binding can fail, so discard any accumulated results on error.
    pub fn visit_refined_record_arguments<'program>(
        &'program self,
        receipt: &crate::source_state::MachineSpecialization,
        mut visit: impl FnMut(&'program super::super::Conformance, AppliedTraitScope<'program>),
    ) -> Result<(), String> {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let frame = self.invocation_frame(
            crate::callables::machine_instances::MachineInstantiation::Specialization(receipt),
        )?;
        let mut frame_bindings = None;
        for binding in frame.bindings {
            let StaticMachineBindingValue::Const(reference) = binding.value else {
                continue;
            };
            let Some(raw) =
                self.static_record_parameter_schema(frame.declaration, binding.parameter)?
            else {
                continue;
            };
            if raw.declaration.refines.is_none() {
                continue;
            }
            let actual = AppliedTraitScope::from_conformance_type_reference(
                self,
                reference,
                frame.argument_owner,
            );
            let bindings = frame_bindings
                .get_or_insert_with(|| Self::extract_frame_type_and_const_bindings(&frame));
            let bound = self.instantiate_static_record_schema_in_frame(
                &frame,
                raw,
                bindings,
                actual.as_ref(),
            )?;
            let operand = self.static_operand_from_type_reference(reference)?;
            let selected = if let Some(selected) = self.conformance_by_symbol(operand.symbol) {
                selected
            } else {
                let (target, _, _) =
                    self.resolve_static_record_target(operand.symbol, &bound, true)?;
                target
                    .implementation()
                    .and_then(|symbol| self.conformance_by_symbol(symbol))
                    .ok_or("refined argument needs a named implementation")?
            };
            visit(selected, bound);
        }
        Ok(())
    }

    pub fn static_record_bound_requirement<'program>(
        &'program self,
        owner: SymbolHandle,
        binder: SymbolHandle,
        target: SymbolHandle,
    ) -> Result<Option<GenericBoundRequirement<'program>>, String> {
        let Some(root) = self.static_record_parameter_schema(owner, binder)? else {
            return Ok(None);
        };
        if !target.is_valid() || !self.symbols.symbols().nodes().is_valid(target) {
            return Err("static record call lost its selected requirement".into());
        }
        let prepared = self.closed_requirement_application(target);
        let mut selected: Option<GenericBoundRequirement<'program>> = None;
        root.try_visit(self, &mut |scope: &AppliedTraitScope<'_>| -> Result<(), &'static str> {
            for signature in self.trait_machine_signatures(scope.declaration) {
                let matches = prepared.as_ref().map_or(signature.symbol == target, |closed| {
                    closed.template == signature.symbol
                        && self.requirement_application_matches_scope(target, scope)
                });
                if !matches { continue; }
                // A refinement prefix gives the closed instance its own
                // refined contract (`applied_callable_signature_requests`).
                let signature = if let Some(closed) = &prepared {
                    self.applied_callable_signature(scope, target).unwrap_or(closed.signature)
                } else if let Some(applied) = self.applied_callable_signature(scope, signature.symbol) {
                    applied
                } else if scope.keeps_declared_signatures(self) {
                    signature
                } else {
                    return Err("static record requirement has no prepared applied signature");
                };
                if let Some(known) = &selected {
                    if known.signature.symbol != signature.symbol
                        || !known.application.same_application(self, scope) {
                        return Err("static record call has competing complete requirement applications");
                    }
                } else {
                    selected = Some(GenericBoundRequirement { signature, application: scope.clone() });
                }
            }
            Ok(())
        }).map_err(str::to_owned)?;
        selected.map(Some).ok_or_else(|| {
            "static record call selects a requirement outside its declared schema".into()
        })
    }

    /// Authenticate copied receiver metadata before a visitor enters its source scope.
    pub fn static_record_source_receiver(
        &self,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Result<Option<(SymbolHandle, SymbolHandle)>, String> {
        Ok(self
            .static_record_source_receiver_argument(application)?
            .map(|(binder, owner, _)| (binder, owner)))
    }

    /// Authenticate copied receiver metadata and return its declaring binder,
    /// declaring owner, and the supplying static argument when retained.
    pub fn static_record_source_receiver_argument(
        &self,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Result<
        Option<(
            SymbolHandle,
            SymbolHandle,
            Option<&crate::source_state::expression::StaticMachineArgument>,
        )>,
        String,
    > {
        if !self
            .expression_table
            .static_machine_application_is_valid(application)
        {
            return Err("static record receiver has a stale source application".into());
        }
        let source = self.static_machine_application(application);
        let Some(binder) = source.source_record_receiver else {
            return Ok(None);
        };
        if !binder.is_valid()
            || !self.symbols.symbols().nodes().is_valid(binder)
            || !source.lexical_owner.is_valid()
            || !self
                .symbols
                .symbols()
                .nodes()
                .is_valid(source.lexical_owner)
        {
            return Err("static record receiver lost its current binder or caller".into());
        }
        let owner = self
            .machine_by_own_or_state_symbol(source.lexical_owner)
            .map(|machine| machine.symbol)
            .ok_or("static record receiver caller has no actual machine")?;
        let frames = self.enclosing_invocation_frames(owner)?;
        for frame in frames {
            let mut matches = frame
                .bindings
                .iter()
                .filter(|binding| binding.parameter == binder);
            let Some(binding) = matches.next() else {
                continue;
            };
            if matches.next().is_some() {
                return Err("static record receiver has repeated retained bindings".into());
            }
            let crate::source_state::static_applications::StaticMachineBindingValue::Const(
                reference,
            ) = binding.value
            else {
                return Err("static record receiver has another retained binder kind".into());
            };
            let declared = self
                .static_record_bound_requirement(
                    frame.declaration,
                    binder,
                    source.registration_operation,
                )?
                .ok_or("static record receiver has no exact declared requirement")?;
            if !self.type_reference_table.contains_type_reference(reference)
                || !self
                    .symbols
                    .symbols()
                    .nodes()
                    .is_valid(frame.argument_owner)
            {
                return Err("static record receiver has stale actual operand custody".into());
            }
            let (root, actual) = if let crate::source_state::types::TypeReferenceNode::Generic {
                base_symbol,
                ..
            } = self.type_reference_table.type_reference(reference)
                && self.conformance_by_symbol(*base_symbol).is_some()
            {
                let actual = AppliedTraitScope::from_conformance_type_reference(
                    self,
                    reference,
                    frame.argument_owner,
                )
                .ok_or("static record receiver has no exact supplying record schema")?;
                let root = self
                    .static_record_schema_in_frame(&frame, binder, Some(&actual))?
                    .ok_or("static record receiver has no exact declared schema")?;
                (root, actual)
            } else {
                let root = self
                    .static_record_schema_in_frame(&frame, binder, None)?
                    .ok_or("static record receiver has no exact declared schema")?;
                let operand = self.static_operand_from_type_reference(reference)?;
                let (_, actual, _) = self
                    .resolve_static_record_target(operand.symbol, &root, true)
                    .map_err(|_| "static record receiver has no exact supplying record schema")?;
                (root, actual)
            };
            if actual.matched_schema_scope(self, &root, true).is_none()
                || !declared.application.declaration.symbol.is_valid()
            {
                return Err("static record receiver has a different supplying schema".into());
            }
            let supplying_argument = self
                .declaration_type_parameters(frame.declaration)
                .iter()
                .position(|parameter| parameter.symbol == binder)
                .and_then(|position| {
                    self.expression_table
                        .static_machine_application_arguments(frame.application)
                        .get(position)
                });
            return Ok(Some((
                binder,
                self.symbols.get(binder).parent,
                supplying_argument,
            )));
        }
        Err("static record receiver has no exact retained supplying application".into())
    }

    pub fn evidence_requirement_declaration(
        &self,
        target: SymbolHandle,
    ) -> Result<Option<&StateSignature>, String> {
        let selected = self.symbols.get(target);
        if selected.kind != symbols::SymbolKind::State
            || !selected.parent.is_valid()
            || self.symbols.get(selected.parent).kind != symbols::SymbolKind::ConformanceParameter
        {
            return Ok(None);
        }
        let binder = selected.parent;
        let owner = self.symbols.get(binder).parent;
        let bounds = self
            .declaration_conformance_bounds(owner)
            .ok_or("evidence child lost its declaring bound owner")?;
        let mut bounds = bounds.iter().filter(|bound| bound.binder == binder);
        let bound = bounds
            .next()
            .ok_or("evidence child lost its exact authored bound")?;
        if bounds.next().is_some() {
            return Err("evidence child has multiple authored bounds".into());
        }
        let mut requirements = Vec::new();
        collect_requirement_namespace(
            self,
            bound.trait_symbol,
            &mut Vec::new(),
            &mut requirements,
        )?;
        let children = self
            .symbols
            .child_handles(binder)
            .ok_or("evidence binder lost its requirement children")?;
        let mut child_count = 0usize;
        let mut ordinal = None;
        for child in children {
            if self.symbols.get(child).kind != symbols::SymbolKind::State {
                return Err("evidence namespace disagrees with its declared requirements".into());
            }
            if child == target {
                ordinal = Some(child_count);
            }
            child_count += 1;
        }
        if child_count != requirements.len() {
            return Err("evidence namespace disagrees with its declared requirements".into());
        }
        let ordinal = ordinal.ok_or("evidence requirement is not an exact binder child")?;
        Ok(Some(requirements[ordinal]))
    }

    // Only the first occurrence of each undeclared evidence binder adds a slot.
    fn additional_machine_bounds<'program>(
        declared: arena::RootRows<'program, TypeParameter>,
        bounds: &'program [GenericConformanceBound],
    ) -> impl Iterator<Item = &'program GenericConformanceBound> {
        bounds.iter().enumerate().filter_map(move |(index, bound)| {
            if declared
                .iter()
                .any(|parameter| parameter.symbol == bound.binder)
                || bounds[..index]
                    .iter()
                    .any(|earlier| earlier.binder == bound.binder)
            {
                return None;
            }
            Some(bound)
        })
    }

    pub fn machine_callable_parameter_count(&self, machine: &Machine) -> usize {
        let declared = self.machine_type_parameters(machine);
        declared.len()
            + Self::additional_machine_bounds(declared, &machine.conformance_bounds).count()
    }

    pub fn machine_callable_parameters(&self, machine: &Machine) -> Vec<TypeParameter> {
        let declared = self.machine_type_parameters(machine);
        if machine.conformance_bounds.is_empty() {
            return declared.to_vec();
        }
        let mut parameters = Vec::with_capacity(declared.len() + machine.conformance_bounds.len());
        parameters.extend(declared.iter().cloned());
        let additional = Self::additional_machine_bounds(declared, &machine.conformance_bounds);
        parameters.extend(additional.map(|bound| TypeParameter {
            symbol: bound.binder,
            name: bound.binder_name.clone(),
            kind: TypeParameterKind::Implementation,
            ..Default::default()
        }));
        parameters
    }

    pub fn callable_conformance_bounds(
        &self,
        owner: SymbolHandle,
    ) -> Option<&[crate::source_state::machine::GenericConformanceBound]> {
        if let Some(application) = self.closed_requirement_application(owner) {
            return Some(&application.signature.conformance_bounds);
        }
        if let Some(machine) = self.machine_by_symbol(owner) {
            return Some(&machine.conformance_bounds);
        }
        if let Some((_, signature)) = self.trait_machine_signature(owner) {
            return Some(&signature.conformance_bounds);
        }
        self.retained_static_machine_contract(owner)
            .map(|contract| contract.signature().conformance_bounds.as_slice())
    }

    fn declaration_conformance_bounds(
        &self,
        owner: SymbolHandle,
    ) -> Option<&[crate::source_state::machine::GenericConformanceBound]> {
        if let Some(bounds) = self.callable_conformance_bounds(owner) {
            return Some(bounds);
        }
        if !owner.is_valid() || !self.symbols.symbols().nodes().is_valid(owner) {
            return None;
        }
        match self.symbols.get(owner).kind {
            symbols::SymbolKind::Trait => self
                .trait_definition_by_symbol(owner)
                .map(|declaration| declaration.conformance_bounds.as_slice()),
            symbols::SymbolKind::Data => self
                .unique_data_definition_by_symbol(owner)
                .map(|declaration| declaration.conformance_bounds.as_slice()),
            symbols::SymbolKind::TypeAlias => self
                .type_aliases()
                .iter()
                .find(|declaration| declaration.symbol == owner)
                .map(|declaration| declaration.conformance_bounds.as_slice()),
            _ => None,
        }
    }

    pub fn evidence_bound_requirement<'program>(
        &'program self,
        owner: SymbolHandle,
        receiver: SymbolHandle,
        target: SymbolHandle,
    ) -> Result<Option<GenericBoundRequirement<'program>>, String> {
        let Some(bounds) = self.declaration_conformance_bounds(owner) else {
            return Ok(None);
        };
        if !receiver.is_valid()
            || self.symbols.get(receiver).kind != symbols::SymbolKind::ConformanceParameter
        {
            return Ok(None);
        }
        let mut matches = bounds.iter().filter(|bound| bound.binder == receiver);
        let Some(bound) = matches.next() else {
            return Ok(None);
        };
        let failure = || {
            format!(
                "declaration `{}` conformance-evidence call has no unique exact requirement",
                self.symbols.name(owner)
            )
        };
        if matches.next().is_some() {
            return Err(format!(
                "{}: its receiver has multiple authored bounds",
                failure()
            ));
        }
        if !target.is_valid() || self.symbols.get(target).kind != symbols::SymbolKind::State {
            return Err(format!(
                "{}: its selected target is not a requirement state",
                failure()
            ));
        }
        let prepared = self.closed_requirement_application(target);
        if prepared.is_none()
            && !self
                .symbols
                .child_handles(receiver)
                .is_some_and(|mut children| children.any(|child| child == target))
        {
            return Err(format!(
                "{}: its selected target is not owned by the receiver",
                failure()
            ));
        }
        let authored_requirement = if prepared.is_none() {
            Some(
                self.evidence_requirement_declaration(target)?
                    .ok_or_else(failure)?
                    .symbol,
            )
        } else {
            None
        };
        let carrier = self
            .trait_definition_by_symbol(bound.trait_symbol)
            .ok_or_else(failure)?;
        let root = crate::source_state::trait_definition::AppliedTraitScope::new(
            self,
            carrier,
            crate::source_state::trait_definition::TraitApplicationArguments {
                lexical_owner: owner,
                enclosing_data_applications: &[],
                arguments: &bound.arguments,
                lifetimes: &bound.lifetime_arguments,
            },
        )
        .ok_or_else(|| {
            format!(
                "{}: its complete trait application cannot be represented",
                failure()
            )
        })?;
        let mut selected: Option<GenericBoundRequirement<'program>> = None;
        let visit_result = root.try_visit(self, &mut |application| {
            for signature in self.trait_machine_signatures(application.declaration) {
                let matches = if let Some(prepared) = &prepared {
                    prepared.template == signature.symbol
                        && self.requirement_application_matches_scope(target, application)
                } else {
                    Some(signature.symbol) == authored_requirement
                };
                if !matches {
                    continue;
                }
                let signature = prepared
                    .as_ref()
                    .map_or(signature, |prepared| prepared.signature);
                if let Some(known) = &selected {
                    if known.signature.symbol != signature.symbol
                        || !known.application.same_application(self, application)
                    {
                        return Err("ambiguous");
                    }
                    continue;
                }
                selected = Some(GenericBoundRequirement {
                    signature,
                    application: application.clone(),
                });
            }
            Ok(())
        });
        if visit_result.is_err() {
            return Err(format!(
                "{}: reachable declarations disagree on the requirement application",
                failure()
            ));
        }
        selected.map(Some).ok_or_else(|| {
            format!(
                "{}: its selected child has no reachable authored requirement",
                failure()
            )
        })
    }
}

fn collect_requirement_namespace<'program>(
    program: &'program TypedTrees,
    trait_symbol: SymbolHandle,
    visited: &mut Vec<SymbolHandle>,
    output: &mut Vec<&'program StateSignature>,
) -> Result<(), String> {
    if visited.contains(&trait_symbol) {
        return Ok(());
    }
    let declaration = program
        .trait_definition_by_symbol(trait_symbol)
        .ok_or("evidence namespace lost a resolved trait declaration")?;
    visited.push(trait_symbol);
    output.extend(program.trait_machine_signatures(declaration));
    for parent in declaration
        .refines
        .iter()
        .chain(program.trait_requirements(declaration))
    {
        collect_requirement_namespace(program, parent.symbol, visited, output)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn refined_record_arguments_keep_binding_order_and_reject_a_late_missing_operand() {
        use crate::source_state::{
            MachineSpecialization,
            expression::StaticMachineArgument,
            static_applications::{StaticMachineBinding, StaticMachineBindingValue},
            trait_definition::{Conformance, TraitDefinition, TraitRequirement},
            types::TypeReferenceNode,
        };
        let mut symbols = SymbolTableBuilder::default();
        let stream = symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("Stream"));
        let readable = symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("Readable"));
        let file = symbols.insert_root(SymbolKind::Conformance, SymbolNameRef::Static("File"));
        let buffer = symbols.insert_root(SymbolKind::Conformance, SymbolNameRef::Static("Buffer"));
        let template = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("compare"));
        let instance =
            symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("compare_inputs"));
        let inputs = symbols.insert_children(
            template,
            [
                (SymbolKind::TypeParameter, SymbolNameRef::Static("Original")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("Copy")),
            ],
        );
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        program.push_trait_definition(TraitDefinition {
            symbol: stream,
            ..Default::default()
        });
        program.push_trait_definition(TraitDefinition {
            symbol: readable,
            refines: Some(TraitRequirement {
                symbol: stream,
                ..Default::default()
            }),
            ..Default::default()
        });
        for symbol in [file, buffer] {
            program.push_conformance(Conformance {
                symbol,
                trait_symbol: readable,
                ..Default::default()
            });
        }
        let [schema, original, copy] = [readable, file, buffer].map(|symbol| {
            program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol,
                    name: Default::default(),
                })
        });
        let template_parameters =
            program
                .data_type_parameters
                .insert_many(
                    [inputs.start(), inputs.handle_at(1)].map(|symbol| TypeParameter {
                        symbol,
                        kind: TypeParameterKind::Const {
                            type_reference: schema,
                        },
                        ..Default::default()
                    }),
                );
        program.push_machine(Machine {
            symbol: template,
            type_parameters: template_parameters,
            ..Default::default()
        });
        program.push_machine(Machine {
            symbol: instance,
            ..Default::default()
        });
        let arguments = [file, buffer].map(|symbol| StaticMachineArgument {
            symbol,
            ..Default::default()
        });
        let binding_application = program.expression_table.retain_static_machine_application(
            template,
            Default::default(),
            &arguments,
        );
        let application = program
            .expression_table
            .static_machine_application_mut(binding_application);
        application.binding_declaration = template;
        application.lexical_owner = template;
        let receipt = MachineSpecialization {
            template,
            template_parameters,
            binding_application,
            instance,
            ..Default::default()
        };
        let mut bindings = [
            StaticMachineBinding {
                parameter: inputs.handle_at(1),
                value: StaticMachineBindingValue::Const(copy),
            },
            StaticMachineBinding {
                parameter: inputs.start(),
                value: StaticMachineBindingValue::Const(original),
            },
        ];
        program
            .expression_table
            .set_static_machine_application_bindings(binding_application, &bindings);
        let expected = [(buffer, readable, template), (file, readable, template)];
        let mut remaining = expected.into_iter();
        program
            .visit_refined_record_arguments(&receipt, |selected, bound| {
                let actual = (
                    selected.symbol,
                    bound.declaration.symbol,
                    bound.argument_owner,
                );
                assert_eq!(remaining.next(), Some(actual));
            })
            .unwrap();
        assert_eq!(remaining.next(), None);
        let collected = program.refined_record_arguments(&receipt).unwrap();
        assert!(
            collected
                .iter()
                .map(|(selected, bound)| {
                    (
                        selected.symbol,
                        bound.declaration.symbol,
                        bound.argument_owner,
                    )
                })
                .eq(expected)
        );

        bindings[1].value = StaticMachineBindingValue::Const(Default::default());
        program
            .expression_table
            .set_static_machine_application_bindings(binding_application, &bindings);
        let mut first = None;
        let failure = program
            .visit_refined_record_arguments(&receipt, |selected, _| {
                first = Some(selected.symbol);
            })
            .unwrap_err();
        assert_eq!(first, Some(buffer));
        assert_eq!(failure, "static operand has no retained type payload");
        assert_eq!(
            program.refined_record_arguments(&receipt).err(),
            Some(failure)
        );
    }

    #[test]
    fn lexical_inheritance_path_requires_live_owners_on_the_same_chain() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("prepare")),
                (SymbolKind::Machine, SymbolNameRef::Static("publish")),
            ],
        );
        let owner = declarations.start();
        let sibling = declarations.handle_at(1);
        let mut nested = owner;
        for name in ["read", "check", "convert", "write"] {
            nested = symbols
                .insert_children(nested, [(SymbolKind::Machine, SymbolNameRef::Static(name))])
                .start();
        }
        let program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let stale = SymbolHandle::from_parts(owner.arena_index(), owner.generation() + 1);
        assert!(program.has_lexical_inheritance_path(owner, owner));
        assert!(program.has_lexical_inheritance_path(owner, root));
        assert!(program.has_lexical_inheritance_path(nested, owner));
        assert!(program.has_lexical_inheritance_path(nested, root));
        assert!(!program.has_lexical_inheritance_path(nested, sibling));
        assert!(!program.has_lexical_inheritance_path(owner, nested));
        assert!(!program.has_lexical_inheritance_path(nested, stale));
        assert!(!program.has_lexical_inheritance_path(stale, stale));
        assert!(
            !program.has_lexical_inheritance_path(SymbolHandle::default(), SymbolHandle::default())
        );
    }
}
