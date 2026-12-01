use super::*;

impl<'t> Program<'t> {
    pub(super) fn prepare_const_scope(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
        extra_scalar_binders: usize,
    ) -> Checked<PreparedFormalValues> {
        use crate::source_state::data::TypeParameterKind;

        let typed = self.typed;
        let formals = span(
            |span| typed.state_parameters.span(span),
            state.parameters,
            id,
            "parameter span",
        )?;
        let mut parameters = self.generic_parameters(id, machine)?;
        if self.mathematical && self.in_named_law(machine) {
            parameters.retain(|parameter| !self.mathematical_binder(parameter));
        }
        for parameter in &parameters {
            self.prepare_record_parameter(id, machine.symbol, parameter)?;
        }
        let binders = parameters
            .iter()
            .filter_map(|parameter| match parameter.kind {
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
                    if self.record_parameter(parameter.symbol).is_some() =>
                {
                    None
                }
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    Some((parameter.symbol, type_reference))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        // A value of mathematical data (`C: Ctx` of a theorem over a family
        // indexed by data) is no input of the machine: only the family's
        // clauses name it (`families::index_place`).
        let mut binders = binders;
        binders.retain(|(_, type_reference)| !self.names_mathematical_data(id, *type_reference));
        let mut symbols = binders
            .iter()
            .map(|(symbol, _)| *symbol)
            .collect::<Vec<_>>();
        symbols.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        if symbols.iter().any(|symbol| !symbol.is_valid())
            || symbols.windows(2).any(|pair| pair[0] == pair[1])
        {
            return Err(refuse_at(
                id,
                Unserved::Parameter("invalid or duplicate const binder"),
            ));
        }
        let (prepared, inputs) = self.const_inputs(
            id,
            formals,
            state.return_type,
            &binders,
            extra_scalar_binders,
        )?;
        self.const_scope = inputs;
        // These exact constants already have checking inputs. Retaining their
        // source binders lets nominal record headers keep symbolic extents;
        // it does not choose a size or grant executable layout.
        let mut source = (*self.source_scope).clone();
        source
            .rigid_parameters
            .extend(self.const_scope.iter().map(|binding| binding.symbol));
        self.source_scope = std::sync::Arc::new(source);
        Ok(prepared)
    }

    /// The const inputs of a bodyless requirement read rigidly: its `const`
    /// binders, as scalar formals after the authored ones, in the order
    /// `contract` gives the rigid binders. generics.md, "An extent index
    /// specifies logical shape": `[u8; Count]` under `const Count: u64` is a
    /// static extent, so a formal of that type names this input.
    pub(super) fn requirement_const_inputs(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<crate::read::ConstBinding>> {
        use crate::source_state::data::TypeParameterKind;

        let typed = self.typed;
        let formals = span(
            |span| typed.state_parameters.span(span),
            requirement.parameters,
            id,
            "parameter span",
        )?;
        let binders = self
            .requirement_parameters(id, requirement)?
            .iter()
            .filter_map(|parameter| match parameter.kind {
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    Some((parameter.symbol, type_reference))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        if binders.is_empty() {
            return Ok(Vec::new());
        }
        Ok(self
            .const_inputs(id, formals, requirement.return_type, &binders, 0)?
            .1)
    }

    /// The input values a signature with these formals, `const` binders and
    /// result will have, and the binders' inputs sorted by symbol. Shape
    /// preparation emits no storage, regions or types; `contract` must
    /// reproduce this exact allocation.
    pub(super) fn const_inputs(
        &mut self,
        id: MachineId,
        formals: arena::RootRows<'_, StateParameter>,
        return_type: crate::source_state::types::TypeReferenceHandle,
        binders: &[(
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )],
        extra_scalar_binders: usize,
    ) -> Checked<(PreparedFormalValues, Vec<crate::read::ConstBinding>)> {
        use crate::body::FormalValueShape;

        let typed = self.typed;
        let mut scope = self.scope.clone();
        scope.sort_unstable_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
        let mut shapes = Vec::with_capacity(formals.len() + binders.len() + extra_scalar_binders);
        for formal in formals {
            let (shape_type, borrowed) = match formal.type_reference.is_valid().then(|| {
                typed
                    .type_reference_table
                    .type_reference(formal.type_reference)
            }) {
                Some(TypeReferenceNode::Reference { referee, .. }) => (*referee, true),
                _ => (formal.type_reference, false),
            };
            let erased = formal.relevance == language_core::BindingRelevance::Erased;
            // Erased evidence of indexed data is a witness of its own
            // (`families::evidence_witness`), as `formal` reads it.
            let declared = if erased
                && !borrowed
                && !self.mathematical
                && self.names_indexed_data(formal.type_reference)
            {
                crate::read::families::evidence_witness()
                    .declared()
                    .is_some()
            } else {
                self.declared_value_shape(id, shape_type, &scope)?
            };
            shapes.push(FormalValueShape {
                declared,
                erased,
                borrowed,
            });
        }
        for (_, type_reference) in binders {
            shapes.push(FormalValueShape {
                declared: self.declared_value_shape(id, *type_reference, &scope)?,
                erased: false,
                borrowed: false,
            });
        }
        for _ in 0..extra_scalar_binders {
            shapes.push(FormalValueShape {
                declared: true,
                erased: false,
                borrowed: false,
            });
        }
        let result = return_type.is_valid()
            && !matches!(
                typed.type_reference_table.type_reference(return_type),
                TypeReferenceNode::Unit
            );
        let result = result && self.declared_value_shape(id, return_type, &scope)?;
        let values = crate::body::formal_value_ids(shapes.iter().copied(), result);
        let mut inputs = Vec::new();
        for (position, (symbol, type_reference)) in binders.iter().enumerate() {
            // Dependent integer carriers are read after their width inputs
            // have been prepared, as before. Array extents currently require
            // a closed carrier, so only direct scalar binders enter this map.
            if !shapes[formals.len() + position].declared
                || !matches!(
                    typed.type_reference_table.type_reference(*type_reference),
                    TypeReferenceNode::Named { .. }
                )
            {
                continue;
            }
            let scalar_type = self.scalar_type(id, *type_reference)?;
            let value = values[formals.len() + position].ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Parameter("const parameter without an input identity"),
                )
            })?;
            inputs.push(crate::read::ConstBinding {
                symbol: *symbol,
                owner: id,
                value,
                scalar_type,
            });
        }
        inputs.sort_unstable_by_key(|binding| {
            (binding.symbol.arena_index(), binding.symbol.generation())
        });
        Ok((
            PreparedFormalValues {
                shapes,
                result,
                values,
            },
            inputs,
        ))
    }

    /// Unspecialized machines and requirements receive the same typed input
    /// for a static value. A structural constant occupies a place of its
    /// declared carrier just as a closed application does.
    pub(super) fn static_value_binder(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        type_reference: TypeReferenceHandle,
    ) -> Checked<ValueBinder> {
        let is_callable_info = crate::read::type_parameters::is_reflection_callable_info_carrier(
            self.typed,
            type_reference,
        );
        // Reflection descriptors borrow immutable constant program storage, not
        // a caller's runtime loan, so an elided `'text` on `const R: CallableInfo`
        // must not mint an extra input lifetime on the enclosing machine.
        let saved_elision = is_callable_info.then(|| {
            std::mem::replace(
                &mut self.elision,
                crate::read::regions::Elision::Declaration,
            )
        });
        let value_type = if is_callable_info
            && let TypeReferenceNode::FixedArray { element_type, .. } = *self
                .typed
                .type_reference_table
                .type_reference(type_reference)
        {
            // Expose the immutable compile-time reflection sequence as an
            // unborrowed `[|reflect|::CallableInfo]` value for `Issuance::Only`
            // and `allow_readers` / `allow_writers`. Its element type is checked
            // by `unborrowed_element_sequence_type`, and each concrete
            // application's exact length is validated by static operand binding.
            self.unborrowed_element_sequence_type(id, type_reference, element_type)
        } else {
            self.value_type(id, type_reference)
        };
        if let Some(elision) = saved_elision {
            self.elision = elision;
        }
        let value_type = value_type?;
        let is_header_type_parameter = {
            let base = self
                .typed
                .type_reference_table
                .unconstrained_type_reference(type_reference);
            matches!(
                self.typed.type_reference_table.type_reference(base),
                TypeReferenceNode::Named { symbol, .. }
                    if self
                        .typed
                        .data_type_parameter_by_symbol(*symbol)
                        .is_some_and(|param| {
                            matches!(param.kind, crate::source_state::data::TypeParameterKind::Type)
                        })
            )
        };
        if !matches!(
            value_type.scalar(),
            Some(
                semantic_vocabulary::ScalarType::Integer(_)
                    | semantic_vocabulary::ScalarType::Boolean
            )
        ) && !crate::source_state::canonical_const_carrier_is_supported(
            self.typed,
            type_reference,
        ) && !is_callable_info
            && !is_header_type_parameter
        {
            return Err(refuse_at(
                id,
                Unserved::Parameter("value parameter without a supported static carrier"),
            ));
        }
        Ok(ValueBinder {
            symbol,
            name: self.typed.symbols.name(symbol).to_owned(),
            value_type,
        })
    }

    /// The value parameters of a generic check form's entry, in declaration
    /// order: each `const` binder with its carrier type. generics.md, "Value
    /// binders and const requirements": a `const Count: u32` binds a value
    /// that "must be statically known within the compiled specialization",
    /// so the unspecialized body knows only its carrier and what the
    /// `requires` say of it. An integer carrier and `bool` are served: each
    /// is an ordinary scalar formal of that type with no definition.
    pub(super) fn value_binders(
        &mut self,
        id: MachineId,
        machine: &Machine,
    ) -> Checked<Vec<ValueBinder>> {
        let mut binders = Vec::new();
        for parameter in self.generic_parameters(id, machine)? {
            if self.mathematical
                && self.in_named_law(machine)
                && self.mathematical_binder(parameter)
            {
                continue;
            }
            let (crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference }) =
                parameter.kind
            else {
                continue;
            };
            if !parameter.symbol.is_valid() {
                return Err(refuse_at(
                    id,
                    Unserved::Spelling("value parameter without a symbol"),
                ));
            }
            if self.record_parameter(parameter.symbol).is_some() {
                // The complete source-only schema account owns this value and its members.
                continue;
            }
            if self.names_mathematical_data(id, type_reference) {
                // As `prepare_const_scope` leaves it out.
                continue;
            }
            binders.push(self.static_value_binder(id, parameter.symbol, type_reference)?);
        }
        Ok(binders)
    }

    /// A generic body may use its own structural requirements as definitions.
    /// Each definition is read before the frame that binds its left side, so
    /// dependent definitions are installed first. Actual applications keep
    /// their supplied tuple and prove the original clause instead.
    pub(super) fn assume_type_equations(
        &mut self,
        id: MachineId,
        machine: &Machine,
    ) -> Checked<()> {
        let typed = self.typed;
        let unavailable = |detail| refuse_at(id, Unserved::Type(detail));
        let mut definitions = Vec::with_capacity(machine.declared_type_equations.len());
        for equation in typed
            .declared_type_equations
            .span_or_empty(machine.declared_type_equations)
        {
            let Some(TypeReferenceNode::Named { symbol, .. }) =
                typed.contains_type_reference(equation.parameter).then(|| {
                    typed
                        .type_reference_table
                        .type_reference(equation.parameter)
                })
            else {
                return Err(unavailable(
                    "structural definition has no declared type binder",
                ));
            };
            let Some((_, bound)) = self.scope.iter().find(|(binder, _)| binder == symbol) else {
                return Err(unavailable(
                    "structural definition names another machine's binder",
                ));
            };
            if !typed.contains_type_reference(equation.definition) {
                return Err(unavailable("structural definition lost its retained type"));
            }
            // A finite alternative already chose this binder. Its requirement
            // still has to agree with that choice; it cannot overwrite it.
            if matches!(bound, ValueType::Rigid(_)) {
                definitions.push((*symbol, equation.definition));
            }
        }
        let key = |symbol: SymbolHandle| (symbol.generation(), symbol.arena_index());
        let mut targets = definitions
            .iter()
            .enumerate()
            .map(|(index, (symbol, _))| (key(*symbol), index))
            .collect::<Vec<_>>();
        targets.sort_unstable_by_key(|row| row.0);
        if targets.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(unavailable(
                "a structural binder has more than one definition",
            ));
        }
        let mut states = vec![0u8; definitions.len()];
        let mut order = Vec::with_capacity(definitions.len());
        let mut pending = Vec::new();
        for root in 0..definitions.len() {
            pending.push((root, false));
            while let Some((index, finishing)) = pending.pop() {
                if finishing {
                    states[index] = 2;
                    order.push(index);
                    continue;
                }
                match states[index] {
                    2 => continue,
                    1 => return Err(unavailable("structural type definitions are cyclic")),
                    _ => {}
                }
                states[index] = 1;
                pending.push((index, true));
                for symbol in crate::source_state::references::type_reference_inputs(
                    typed,
                    definitions[index].1,
                )
                .symbols
                {
                    if let Ok(position) = targets.binary_search_by_key(&key(symbol), |row| row.0) {
                        pending.push((targets[position].1, false));
                    }
                }
            }
        }
        for index in order {
            self.source_scope = self.extended_source_scope(vec![definitions[index]]);
        }
        Ok(())
    }
}
