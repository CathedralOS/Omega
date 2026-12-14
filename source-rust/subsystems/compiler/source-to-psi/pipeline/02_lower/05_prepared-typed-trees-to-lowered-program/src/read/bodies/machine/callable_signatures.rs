use super::*;

impl<'t> Program<'t> {
    /// Read the types, logical clauses and ceilings of a requirement.
    /// Boundary publication retains its suspension and blocking flags on the
    /// checked declaration, and an actual call still owes their proof. Other
    /// consumers use the same operational ceilings on their callable contract.
    pub(in crate::read) fn declared_requirement_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<(Signature, MachineNames)> {
        self.declared_record_requirement_signature(id, requirement, arguments, &[])
            .map(|row| (row.signature, row.context.names))
    }

    pub(in crate::read) fn declared_record_requirement_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
        enclosing: &[ValueBinder],
    ) -> Checked<MachineRow> {
        let values = if enclosing.is_empty() {
            RequirementValues::Bound(arguments)
        } else {
            RequirementValues::BoundWithEnclosing {
                arguments,
                enclosing,
            }
        };
        self.callable_signature(
            id,
            requirement,
            values,
            Declarer::Requirement {
                declares_no_crash_route: requirement.contract_axes.declares_no_crash_route(),
            },
        )
    }

    pub(in crate::read) fn runtime_callable_signature(
        &mut self,
        id: MachineId,
        signature: &'t StateSignature,
    ) -> Checked<(Signature, MachineNames)> {
        self.admitted_declarations.include(signature.symbol);
        self.callable_signature(
            id,
            signature,
            RequirementValues::Bound(&[]),
            Declarer::RuntimeCallable {
                declares_no_crash_route: signature.contract_axes.declares_no_crash_route(),
            },
        )
        .map(|row| (row.signature, row.context.names))
    }

    /// Boundary omission rules belong to its published interface. Its
    /// operational header is authenticated by the boundary reader.
    pub(in crate::read) fn boundary_signature(
        &mut self,
        id: MachineId,
        signature: &StateSignature,
    ) -> Checked<(Signature, MachineNames)> {
        self.callable_signature(
            id,
            signature,
            RequirementValues::Bound(&[]),
            Declarer::Boundary {
                declares_no_crash_route: signature.contract_axes.declares_no_crash_route(),
            },
        )
        .map(|row| (row.signature, row.context.names))
    }

    /// Type-check a requirement in its exact declaration or applied scope.
    /// Abstract borrowed carriers stay logical and are never physical headers.
    pub(in crate::read) fn static_requirement_signature(
        &mut self,
        id: MachineId,
        signature: &StateSignature,
        scope: crate::read::traits::RequirementTypeScope,
        is_boundary: bool,
        abstract_schema: bool,
    ) -> Checked<Signature> {
        if (!abstract_schema && !signature.type_parameters.is_empty())
            || (!signature.conformance_bounds.is_empty()
                && (!(abstract_schema
                    || self
                        .typed
                        .closed_requirement_application(signature.symbol)
                        .is_some())
                    || !crate::read::subjects::served_requirement_conformance_bounds(
                        self.typed, signature,
                    )))
            || (is_boundary && signature.is_default)
        {
            return Err(refuse_at(
                id,
                Unserved::Declaration(
                    "static requirement with unrepresented binders, defaults or callbacks",
                ),
            ));
        }
        if is_boundary {
            self.require_closed_callable(id, signature, "boundary requirement")?;
        }
        let reading_schema = std::mem::replace(&mut self.reading_schema, abstract_schema);
        let binders = if abstract_schema {
            match self.rigid_requirement_binders(id, signature) {
                Ok(binders) => binders,
                Err(error) => {
                    self.reading_schema = reading_schema;
                    return Err(error);
                }
            }
        } else {
            Vec::new()
        };
        // The schema retains these binders as its own logical formals below.
        // Reading that metadata must preserve the executable closure's scope;
        // a standalone generic check form owns its binders in generic_trait.
        let outer = std::mem::replace(&mut self.scope, scope.values);
        let source_scope = if binders.iter().any(|binder| binder.symbol.is_valid()) {
            let mut source = (*scope.source).clone();
            source.rigid_parameters.extend(
                binders
                    .iter()
                    .filter(|binder| binder.symbol.is_valid())
                    .map(|binder| binder.symbol),
            );
            std::sync::Arc::new(source)
        } else {
            scope.source
        };
        let outer_source = std::mem::replace(&mut self.source_scope, source_scope);
        let declared = if abstract_schema {
            Declarer::Schema {
                declares_no_crash_route: signature.contract_axes.declares_no_crash_route(),
                is_boundary,
            }
        } else if is_boundary {
            Declarer::Boundary {
                declares_no_crash_route: signature.contract_axes.declares_no_crash_route(),
            }
        } else {
            Declarer::Requirement {
                declares_no_crash_route: signature.contract_axes.declares_no_crash_route(),
            }
        };
        let previous_elisions = self
            .elided_lifetimes
            .get_mut(&(signature.symbol.arena_index() as usize))
            .map(|count| std::mem::replace(count, 0));
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(signature.symbol),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, signature.symbol);
        let result = self.contract(
            id,
            signature.symbol,
            signature.parameters,
            signature.return_type,
            signature.contracts,
            declared,
            &binders,
            &[],
        );
        self.lifetime_owner = owner;
        self.elision = elision;
        self.reading_schema = reading_schema;
        self.scope = outer;
        self.source_scope = outer_source;
        if let Some(count) = self
            .elided_lifetimes
            .get_mut(&(signature.symbol.arena_index() as usize))
        {
            *count = (*count).max(previous_elisions.unwrap_or(0));
        }
        let (mut lowered, _) = result?;
        self.complete_callable_signature(id, signature, &mut lowered)?;
        Ok(lowered)
    }

    /// Read a required callback header for refinement without registering an
    /// abstract call target in the executable closure.
    pub(in crate::read) fn callback_requirement_signature(
        &mut self,
        id: MachineId,
        signature: &StateSignature,
    ) -> Checked<Signature> {
        self.applied_requirement_signature(id, signature, RequirementValues::Bound(&[]))
            .map(|(signature, _)| signature)
    }

    pub(in crate::read) fn applied_requirement_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: RequirementValues<'_>,
    ) -> Checked<(Signature, MachineNames)> {
        self.callable_signature(
            id,
            requirement,
            arguments,
            Declarer::Requirement {
                declares_no_crash_route: requirement.contract_axes.declares_no_crash_route(),
            },
        )
        .map(|row| (row.signature, row.context.names))
    }

    /// Machine requirements and stored callable types share one signature
    /// reader. Their different omission and borrowing rules stay explicit.
    pub(super) fn callable_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: RequirementValues<'_>,
        declared: Declarer,
    ) -> Checked<MachineRow> {
        // These are the declaration's parameters, not a new family whenever
        // another call reads its header. Each invocation later substitutes
        // them with its own actual regions (`call_of`).
        let previous_elisions = self
            .elided_lifetimes
            .get_mut(&(requirement.symbol.arena_index() as usize))
            .map(|count| std::mem::replace(count, 0));
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(requirement.symbol),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, requirement.symbol);
        let outer_widths = std::mem::take(&mut self.open_widths);
        let outer_extents = std::mem::take(&mut self.open_extents);
        let read = self.read_callable_signature(id, requirement, arguments, declared);
        self.open_widths = outer_widths;
        self.open_extents = outer_extents;
        self.lifetime_owner = owner;
        self.elision = elision;
        if let Some(count) = self
            .elided_lifetimes
            .get_mut(&(requirement.symbol.arena_index() as usize))
        {
            *count = (*count).max(previous_elisions.unwrap_or(0));
        }
        let mut row = read?;
        self.complete_callable_signature(id, requirement, &mut row.signature)?;
        Ok(row)
    }

    // Every bodyless signature uses its own invocation row. Omission closes
    // that row to no synchronous entry; it does not request body inference.
    pub(super) fn complete_callable_signature(
        &mut self,
        id: MachineId,
        source: &StateSignature,
        signature: &mut Signature,
    ) -> Checked<()> {
        signature.reaches = self.reach_ceiling(id, source.symbol, source.service_reach_row)?;
        signature.invokes = self.entry_ceiling(
            id,
            self.typed.state_signature_invokes(source),
            span(
                |span| self.typed.state_parameters.span(span),
                source.parameters,
                id,
                "callable parameter span",
            )?,
            true,
        )?;
        signature.operational = crate::body::OperationalCeilings {
            suspension: Some(source.suspends),
            blocking: Some(source.blocks),
            must_suspend: source.suspend_modality.is_guaranteed(),
            must_block: source.block_modality.is_guaranteed(),
            must_crash: signature.operational.must_crash,
        };
        signature.termination = self.requirement_termination(source);
        self.retain_signature_view(source);
        Ok(())
    }

    pub(super) fn retain_signature_view(&mut self, signature: &StateSignature) {
        self.admitted_declarations.include(signature.symbol);
        let owner = self.signature_view_owner.unwrap_or(signature.symbol);
        if !self
            .admitted_signature_views
            .iter()
            .zip(&self.admitted_signature_view_owners)
            .any(|(retained, reader)| *reader == owner && retained == signature)
        {
            self.admitted_signature_views.push(signature.clone());
            self.admitted_signature_view_owners.push(owner);
        }
    }

    fn read_callable_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: RequirementValues<'_>,
        declared: Declarer,
    ) -> Checked<MachineRow> {
        self.served(id, requirement.symbol)?;
        let unserved = |what| Err(refuse_at(id, Unserved::Machine(what)));
        let foreign = |what| Err(crate::publication::identity(id, what));
        if let Some(closed) = self
            .typed
            .closed_requirement_application(requirement.symbol)
        {
            use crate::source_state::static_operand_binding::{Stop, type_argument_meets_bounds};
            if closed.invocation_contract_parameters.len() != closed.local_arguments.len() {
                return foreign("closed requirement lost one or more arguments");
            }
            for (parameter, actual) in closed
                .invocation_contract_parameters
                .iter()
                .zip(closed.local_arguments.iter())
            {
                if parameter.bounds == crate::source_state::data::DataProperties::default() {
                    continue;
                }
                if parameter.kind != crate::source_state::data::TypeParameterKind::Type {
                    return Err(crate::reject(
                        id,
                        self.declared_at(requirement.symbol),
                        "requirement non-type parameter cannot declare data property bounds",
                    ));
                }
                let Some(reference) = actual.static_operand() else {
                    return foreign("a bounded requirement parameter needs a static type argument");
                };
                type_argument_meets_bounds(self.typed, parameter, reference).map_err(|reason| {
                    match reason {
                        Stop::Rejected(detail) => {
                            crate::reject(id, self.declared_at(requirement.symbol), detail)
                        }
                        Stop::Unserved(reason) => crate::read::unavailable(id, reason),
                        Stop::Defect(reason) => crate::publication::identity(id, reason),
                    }
                })?;
            }
        }
        // Named lifetimes belong to this declaration just as elided inputs
        // do. The shared contract reader retains their regions; each call
        // instantiates them and signature refinement checks their relations.
        // Reading that relation supplies neither backing nor a result loan.
        if !requirement.conformance_bounds.is_empty()
            && (!(matches!(arguments, RequirementValues::Rigid)
                || self
                    .typed
                    .closed_requirement_application(requirement.symbol)
                    .is_some())
                || !crate::read::subjects::served_requirement_conformance_bounds(
                    self.typed,
                    requirement,
                ))
        {
            return Err(refuse_parameters(
                id,
                "requirement with conformance bounds",
                requirement.name.as_str(),
            ));
        }
        let formals = span(
            |span| self.typed.state_parameters.span(span),
            requirement.parameters,
            id,
            "parameter span",
        )?;
        // Keep the written types until the input slots for computed lengths
        // are known. The binder types themselves can use those lengths.
        let mut sources = Vec::new();
        let (mut enclosing, mut bound, mut inputs) = match arguments {
            RequirementValues::Bound(values)
            | RequirementValues::BoundWithEnclosing {
                arguments: values, ..
            } => {
                let binders = self.requirement_binders(id, requirement)?;
                if binders.len() != values.len()
                    || binders
                        .iter()
                        .zip(values)
                        .any(|((_, scalar_type), value)| value.scalar_type() != *scalar_type)
                {
                    return foreign("value arguments that are not the requirement's parameters");
                }
                let enclosing = match arguments {
                    RequirementValues::BoundWithEnclosing { enclosing, .. } => enclosing.to_vec(),
                    RequirementValues::Bound(_) | RequirementValues::Rigid => Vec::new(),
                };
                let inputs = if enclosing.is_empty() {
                    Vec::new()
                } else {
                    let values = self.requirement_value_sources(id, requirement)?;
                    self.const_inputs(id, formals, requirement.return_type, &values, 0)?
                        .1
                };
                (
                    enclosing,
                    binders
                        .iter()
                        .map(|(symbol, _)| *symbol)
                        .zip(values.iter().cloned())
                        .collect::<Vec<_>>(),
                    inputs,
                )
            }
            RequirementValues::Rigid => {
                sources = self.requirement_value_sources(id, requirement)?;
                let inputs = if sources.is_empty() {
                    Vec::new()
                } else {
                    self.const_inputs(id, formals, requirement.return_type, &sources, 0)?
                        .1
                };
                (Vec::new(), Vec::new(), inputs)
            }
        };
        if requirement.is_default
            && !self
                .typed
                .trait_machine_signature(requirement.symbol)
                .is_some_and(|(owner, _)| !owner.is_boundary)
        {
            return unserved("default or native-callback requirement");
        }
        if !inputs.is_empty() {
            let mut aliases = Vec::new();
            for input in &inputs {
                if let Some(argument) = self.source_scope.argument_for_parameter(input.symbol)
                    && let Ok(supplied) = argument
                        .scope
                        .supplied_type_reference(self.typed, argument.reference)
                    && let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
                        self.typed
                            .type_reference_table
                            .type_reference(supplied.reference)
                    && *symbol != input.symbol
                {
                    let mut aliased = *input;
                    aliased.symbol = *symbol;
                    aliases.push(aliased);
                }
            }
            if !aliases.is_empty() {
                inputs.extend(aliases);
                inputs.sort_unstable_by_key(|binding| {
                    (binding.symbol.arena_index(), binding.symbol.generation())
                });
            }
        }
        // A free machine owns its effects and application. Its entry owns the
        // reserved result in its clauses, just as for a machine with a body.
        let clause_owner = match self.typed.machine_by_symbol(requirement.symbol) {
            Some(machine) if machine.has_bodyless_signature() => {
                let Some([entry]) = self.typed.machine_states(machine).as_array() else {
                    return foreign("bodyless machine contract without its unique entry");
                };
                entry.symbol
            }
            _ => requirement.symbol,
        };
        if let Some(view_owner) = self.signature_view_owner
            && !self.const_scope.is_empty()
        {
            let enclosing_conformance = self
                .typed
                .enclosing_source_conformance(view_owner)
                .map(|conformance| conformance.symbol);
            for binding in &self.const_scope {
                let parent = self.typed.symbols.get(binding.symbol).parent;
                if parent != view_owner && enclosing_conformance != Some(parent) {
                    continue;
                }
                // A member's copy of the requirement's own binder (the
                // default `forward<const Count>` copied into an
                // implementation) is that binder, not another input: the
                // requirement already reads it by name.
                // A const record binder's requirement takes only the
                // enclosing values its trait application names.
                let named_by_binder = parent != view_owner
                    || self.clause_supplier.is_none_or(|receiver| {
                        self.record_parameter(receiver).is_none()
                            || self.binder_application_names(view_owner, receiver, binding.symbol)
                    });
                let mut present = sources
                    .iter()
                    .map(|&(symbol, _)| symbol)
                    .chain(enclosing.iter().map(|binder| binder.symbol));
                if named_by_binder
                    && !present.any(|symbol| {
                        symbol == binding.symbol
                            || (parent == view_owner
                                && symbol.is_valid()
                                && self.typed.symbols.name(symbol)
                                    == self.typed.symbols.name(binding.symbol)
                                && self
                                    .typed
                                    .symbols
                                    .authored_origin(self.typed.symbols.get(symbol).parent)
                                    == self.typed.symbols.authored_origin(requirement.symbol))
                    })
                    && !bound.iter().any(|(symbol, _)| *symbol == binding.symbol)
                {
                    enclosing.push(ValueBinder {
                        symbol: binding.symbol,
                        name: self.typed.symbols.name(binding.symbol).to_owned(),
                        value_type: ValueType::plain(binding.scalar_type),
                    });
                }
            }
        }
        let enclosing_inputs = enclosing.iter().map(|binder| binder.symbol).collect();
        // An enclosing `const` binder read as this form's input (a callback
        // binder `CountedCallback<Count>` in `apply<const Count: u64, ..>`)
        // sizes the form's formals (`value: @[u8; Count]`), so it needs the
        // input identity the contract allocates for it after the form's own.
        if inputs.is_empty() && !enclosing.is_empty() {
            let binders =
                sources
                    .iter()
                    .copied()
                    .map(Some)
                    .chain(enclosing.iter().map(|binder| {
                        let parameter = binder
                            .symbol
                            .is_valid()
                            .then(|| self.typed.data_type_parameter_by_symbol(binder.symbol))
                            .flatten();
                        match parameter.map(|parameter| &parameter.kind) {
                            Some(
                                crate::source_state::data::TypeParameterKind::Const {
                                    type_reference,
                                }
                                | crate::source_state::data::TypeParameterKind::Value {
                                    type_reference,
                                },
                            ) => Some((binder.symbol, *type_reference)),
                            _ => None,
                        }
                    }))
                    .collect::<Option<Vec<_>>>();
            if let Some(binders) = binders {
                inputs = self
                    .const_inputs(id, formals, requirement.return_type, &binders, 0)?
                    .1;
                if !bound.is_empty() && !self.const_scope.is_empty() {
                    let remap = self
                        .const_scope
                        .iter()
                        .filter_map(|outer| {
                            inputs
                                .iter()
                                .find(|inner| inner.symbol == outer.symbol)
                                .map(|inner| (outer.value, inner.value))
                        })
                        .collect::<Vec<_>>();
                    if !remap.is_empty() {
                        fn remap_term(
                            term: &mut semantic_vocabulary::ScalarTerm,
                            remap: &[(
                                semantic_vocabulary::ValueId,
                                semantic_vocabulary::ValueId,
                            )],
                        ) {
                            if let semantic_vocabulary::ScalarTerm::Value { id, .. } = term {
                                if let Some(&(_, mapped)) =
                                    remap.iter().find(|&&(from, _)| from == *id)
                                {
                                    *id = mapped;
                                }
                                return;
                            }
                            for operand in term.operands_mut() {
                                remap_term(operand, remap);
                            }
                        }
                        for (_, term) in &mut bound {
                            remap_term(term, &remap);
                        }
                    }
                }
            }
        }
        // A requirement read rigidly at a supplied type with an open computed
        // width or length, such as `Value = [u8; Count + Bias]`, takes one
        // input per width/length after its binders, at the positions the
        // implementation's check form reserves (`signature`), so the witness
        // forwards it.
        let mut width_definitions = Vec::new();
        let mut widths = Vec::new();
        let mut extent_count = 0;
        let mut extent_definitions = Vec::new();
        if matches!(arguments, RequirementValues::Rigid) {
            let open_widths = self.open_width_identities_in(
                formals
                    .iter()
                    .map(|formal| formal.type_reference)
                    .chain([requirement.return_type]),
            );
            let open = self.open_extent_identities_in(
                formals
                    .iter()
                    .map(|formal| formal.type_reference)
                    .chain([requirement.return_type])
                    .chain(sources.iter().map(|&(_, reference)| reference)),
            );
            if !open_widths.is_empty() || !open.is_empty() {
                let (prepared, _) = self.const_inputs(
                    id,
                    formals,
                    requirement.return_type,
                    &sources,
                    enclosing.len() + open_widths.len() + open.len(),
                )?;
                if !open_widths.is_empty() {
                    width_definitions = self.bind_open_widths(
                        id,
                        requirement.symbol,
                        open_widths,
                        &prepared,
                        open.len(),
                        &mut widths,
                        Some(&inputs),
                    )?;
                }
                if !open.is_empty() {
                    extent_count = open.len();
                    extent_definitions = self.bind_open_extents(
                        id,
                        requirement.symbol,
                        open,
                        &prepared,
                        Some(&inputs),
                    )?;
                }
            }
        }
        let outer = std::mem::replace(&mut self.const_scope, inputs);
        let mut rigid = if sources.is_empty() {
            enclosing
        } else {
            let mut binders =
                Vec::with_capacity(sources.len() + enclosing.len() + widths.len() + extent_count);
            for (symbol, reference) in sources {
                match self.static_value_binder(id, symbol, reference) {
                    Ok(binder) => binders.push(binder),
                    Err(error) => {
                        self.const_scope = outer;
                        return Err(error);
                    }
                }
            }
            binders.extend(enclosing);
            binders
        };
        rigid.extend(widths);
        rigid.extend((0..extent_count).map(open_extent_binder));
        let outer_source = if rigid.is_empty() {
            None
        } else {
            let mut source = (*self.source_scope).clone();
            source.rigid_parameters.extend(
                rigid
                    .iter()
                    .filter(|binder| binder.symbol.is_valid())
                    .map(|binder| binder.symbol),
            );
            Some(std::mem::replace(
                &mut self.source_scope,
                std::sync::Arc::new(source),
            ))
        };
        let read = self.contract(
            id,
            clause_owner,
            requirement.parameters,
            requirement.return_type,
            requirement.contracts,
            declared,
            &rigid,
            &bound,
        );
        if let Some(outer_source) = outer_source {
            self.source_scope = outer_source;
        }
        self.const_scope = outer;
        let (mut signature, mut names) = read?;
        names.requires.extend(
            std::iter::repeat_with(crate::ClauseText::default)
                .take(width_definitions.len() + extent_definitions.len()),
        );
        signature.requires.extend(width_definitions);
        signature.requires.extend(extent_definitions);
        names.machine = requirement.name.as_str().to_owned();
        names.declared = self
            .typed
            .symbols
            .symbol_provenance_source_span(requirement.symbol);
        Ok(MachineRow {
            signature,
            context: MachineContext {
                names,
                enclosing_inputs,
                ..Default::default()
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{DataProperties, TypeParameter, TypeParameterKind};
    use crate::source_state::machine::Machine;
    use crate::source_state::name::Identifier;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarTerm, ScalarType};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn callable_signature_reader_classifies_positive_violation_foreign_and_unsupported() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Machine, SymbolNameRef::Static("clean_req")),
                (SymbolKind::Parameter, SymbolNameRef::Static("x")),
                (
                    SymbolKind::Machine,
                    SymbolNameRef::Static("bounded_val_req"),
                ),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("N")),
                (SymbolKind::Machine, SymbolNameRef::Static("bodyless_empty")),
                (SymbolKind::Machine, SymbolNameRef::Static("default_req")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let clean_sym = handles[handles.len() - 6];
        let x_sym = handles[handles.len() - 5];
        let bounded_val_sym = handles[handles.len() - 4];
        let const_n_sym = handles[handles.len() - 3];
        let bodyless_empty_sym = handles[handles.len() - 2];
        let default_req_sym = handles[handles.len() - 1];

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u64_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(64)))
            .expect("u64 builtin");
        let u64_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u64_sym,
            name: Identifier::generated("u64"),
        });

        let mut clean_req = StateSignature {
            symbol: clean_sym,
            name: Identifier::generated("clean_req"),
            return_type: u64_ref,
            ..Default::default()
        };
        typed.push_state_signature_parameter(
            &mut clean_req,
            StateParameter {
                symbol: x_sym,
                name: Identifier::generated("x"),
                type_reference: u64_ref,
                ..Default::default()
            },
        );

        let bounded_const_params = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: const_n_sym,
            name: Identifier::generated("N"),
            kind: TypeParameterKind::Const {
                type_reference: u64_ref,
            },
            bounds: DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            },
        }]);
        let bounded_val_req = StateSignature {
            symbol: bounded_val_sym,
            name: Identifier::generated("bounded_val_req"),
            type_parameters: bounded_const_params,
            return_type: u64_ref,
            ..Default::default()
        };

        // Insert a bodyless machine with zero states (violating Stage 01's 1-state invariant).
        typed.push_machine(Machine {
            symbol: bodyless_empty_sym,
            name: Identifier::generated("bodyless_empty"),
            supply_mode: source_declarations::MachineSupplyMode::Boundary,
            body_is_present: false,
            ..Default::default()
        });
        let bodyless_empty_sig = StateSignature {
            symbol: bodyless_empty_sym,
            name: Identifier::generated("bodyless_empty"),
            return_type: u64_ref,
            ..Default::default()
        };

        let default_req = StateSignature {
            symbol: default_req_sym,
            name: Identifier::generated("default_req"),
            is_default: true,
            return_type: u64_ref,
            ..Default::default()
        };

        let id = MachineId::new(1).expect("nonzero machine id");
        let mut program = Program::new(&typed, false);

        // Positive: clean requirement with u64 formal and u64 return lowers cleanly.
        let (lowered, names) = program
            .declared_requirement_signature(id, &clean_req, &[])
            .expect("clean requirement must lower");
        let u64_integer = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type");
        let u64_type = ValueType::plain(ScalarType::Integer(u64_integer));
        assert_eq!(lowered.parameters, vec![u64_type]);
        assert_eq!(lowered.result, Some(u64_type));
        assert_eq!(names.machine, "clean_req");

        // Violation: value/const parameter carrying data property bounds.
        let violation = program
            .declared_requirement_signature(id, &bounded_val_req, &[])
            .expect_err("bounded const requirement parameter must reject");
        assert_eq!(violation.reason, RefusalReason::Violation);
        assert!(
            violation
                .detail
                .contains("requirement value parameter cannot declare data property bounds")
        );

        // ForeignIdentity: mismatched bound value arguments supplied for requirement.
        let stray_arg = ScalarTerm::Value {
            id: ValueId::new(1).expect("nonzero value id"),
            scalar_type: ScalarType::Integer(u64_integer),
        };
        let bad_args = program
            .declared_requirement_signature(id, &clean_req, &[stray_arg])
            .expect_err("extra value arguments must refuse as ForeignIdentity");
        assert_eq!(bad_args.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            bad_args.detail,
            "value arguments that are not the requirement's parameters"
        );

        // ForeignIdentity: bodyless machine contract without its unique entry state.
        let no_entry = program
            .declared_requirement_signature(id, &bodyless_empty_sig, &[])
            .expect_err("bodyless machine without entry state must refuse as ForeignIdentity");
        assert_eq!(no_entry.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            no_entry.detail,
            "bodyless machine contract without its unique entry"
        );

        // Unsupported: default requirement outside a non-boundary trait.
        let default_refusal = program
            .declared_requirement_signature(id, &default_req, &[])
            .expect_err("default requirement outside non-boundary trait stays Unsupported");
        assert_eq!(default_refusal.reason, RefusalReason::Unsupported);
        assert!(
            default_refusal
                .detail
                .contains("default or native-callback requirement")
        );

        // Unsupported: static_requirement_signature rejects boundary default requirement.
        let empty_scope = crate::read::traits::RequirementTypeScope {
            values: Default::default(),
            source: std::sync::Arc::new(Default::default()),
        };
        let boundary_default = program
            .static_requirement_signature(id, &default_req, empty_scope, true, true)
            .expect_err("boundary default requirement stays Unsupported");
        assert_eq!(boundary_default.reason, RefusalReason::Unsupported);
        assert!(
            boundary_default
                .detail
                .contains("static requirement with unrepresented binders, defaults or callbacks")
        );
    }
}
