use super::*;
use crate::publication::identity as foreign;

pub(super) struct PreparedMachineInputs {
    pub(super) formals: PreparedFormalValues,
    pub(super) extents: Vec<(String, TypeReferenceHandle)>,
}

impl<'t> Program<'t> {
    pub(super) fn prepare_const_scope(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
        extra_scalar_binders: usize,
    ) -> Checked<PreparedMachineInputs> {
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
        let mut record_binders = Vec::new();
        let mut binders = Vec::new();
        if !parameters.is_empty() {
            for parameter in &parameters {
                self.prepare_record_parameter(id, machine.symbol, parameter)?;
            }
            // A const record parameter, such as `const Algebra: IndexSemiring`,
            // is no scalar input, but its operations name it in index
            // expressions like `A * (B + C)`, so it is in scope like a const.
            for parameter in &parameters {
                if self.record_parameter(parameter.symbol).is_some() {
                    record_binders.push(parameter.symbol);
                } else if let TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } = parameter.kind
                {
                    // Skip mathematical data parameters (e.g. `C: Ctx`); they are not
                    // machine inputs and appear only in family clauses (`families::index_place`).
                    if !self.names_mathematical_data(id, type_reference) {
                        binders.push((parameter.symbol, type_reference));
                    }
                }
            }
        }
        if !binders.is_empty() {
            let key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
            let mut strictly_sorted = true;
            let mut previous_key = None;
            for &(symbol, _) in &binders {
                if !symbol.is_valid() {
                    return Err(foreign(id, "invalid or duplicate const binder"));
                }
                let current_key = key(symbol);
                if let Some(prev) = previous_key
                    && prev >= current_key
                {
                    strictly_sorted = false;
                }
                previous_key = Some(current_key);
            }
            if !strictly_sorted {
                let mut symbols = binders
                    .iter()
                    .map(|(symbol, _)| *symbol)
                    .collect::<Vec<_>>();
                symbols.sort_unstable_by_key(|symbol| key(*symbol));
                if symbols.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err(foreign(id, "invalid or duplicate const binder"));
                }
            }
        }
        // Preserve the order of existing inputs. A length shared by an
        // ordinary formal and a static binder needs just one slot.
        let extents = self.open_extent_identities_in(
            formals
                .iter()
                .map(|formal| formal.type_reference)
                .chain([state.return_type])
                .chain(binders.iter().map(|&(_, reference)| reference)),
        );
        let (prepared, inputs) = self.const_inputs(
            id,
            formals,
            state.return_type,
            &binders,
            extra_scalar_binders + extents.len(),
        )?;
        self.const_scope = inputs;
        // Record these const binders in `source_scope` so record headers keep
        // symbolic array extents without fixing a concrete layout size.
        if !self.const_scope.is_empty() || !record_binders.is_empty() {
            let mut source = (*self.source_scope).clone();
            source.rigid_parameters.extend(
                self.const_scope
                    .iter()
                    .map(|binding| binding.symbol)
                    .chain(record_binders),
            );
            self.source_scope = std::sync::Arc::new(source);
        }
        Ok(PreparedMachineInputs {
            formals: prepared,
            extents,
        })
    }

    /// Allocates scalar input slots for a bodyless requirement's `const`
    /// parameters after its normal parameters, in `contract` binder order
    /// (generics.md, "An extent index specifies logical shape").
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
                | TypeParameterKind::Value { type_reference }
                    if typed
                        .static_record_schema(type_reference, requirement.symbol)
                        .is_none() =>
                {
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

    /// Precomputes input value IDs for a signature's parameters, `const`
    /// binders, and result, returning the `const` bindings sorted by symbol.
    /// Emits no storage or regions; `contract` must match this allocation.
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
        let mut scope = if self.scope.is_empty() {
            Vec::new()
        } else {
            let mut scope = self.scope.clone();
            if scope.len() > 1 {
                scope.sort_unstable_by_key(|(symbol, _)| {
                    (symbol.arena_index(), symbol.generation())
                });
            }
            scope
        };
        let scope = scope.as_mut_slice();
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
            // Erased indexed-data proofs use their own value shape
            // (`families::evidence_witness`), matching `formal`.
            let declared = if erased
                && !borrowed
                && !self.mathematical
                && self.names_indexed_data(formal.type_reference)
            {
                crate::read::families::evidence_witness()
                    .declared()
                    .is_some()
            } else {
                self.declared_value_shape(id, shape_type, scope)?
            };
            shapes.push(FormalValueShape {
                declared,
                erased,
                borrowed,
            });
        }
        for (_, type_reference) in binders {
            shapes.push(FormalValueShape {
                declared: self.declared_value_shape(id, *type_reference, scope)?,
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
        let result = result && self.declared_value_shape(id, return_type, scope)?;
        let values = crate::body::formal_value_ids(shapes.iter().copied(), result);
        let mut inputs = Vec::new();
        if !binders.is_empty() {
            for (position, (symbol, type_reference)) in binders.iter().enumerate() {
                // Add only direct scalar binders here; width-dependent integer
                // types are read later, and array extents require a closed type.
                if !shapes[formals.len() + position].declared
                    || !matches!(
                        typed.type_reference_table.type_reference(*type_reference),
                        TypeReferenceNode::Named { .. }
                    )
                {
                    continue;
                }
                let scalar_type = self.scalar_type(id, *type_reference)?;
                let value = values[formals.len() + position]
                    .expect("declared non-erased const binder allocates an input identity");
                inputs.push(crate::read::ConstBinding {
                    symbol: *symbol,
                    owner: id,
                    value,
                    scalar_type,
                });
            }
            if inputs.len() > 1 {
                inputs.sort_unstable_by_key(|binding| {
                    (binding.symbol.arena_index(), binding.symbol.generation())
                });
            }
        }
        Ok((
            PreparedFormalValues {
                shapes,
                result,
                values,
            },
            inputs,
        ))
    }

    // An open array has no canonical length yet. Its checked storage must
    // refer to this form's own input. Keep the usual carrier rules for
    // the element, including nested arrays and records.
    fn static_binder_carrier(
        &self,
        id: MachineId,
        mut reference: TypeReferenceHandle,
        value: ValueType,
    ) -> bool {
        use crate::body::StorageShape;
        use terminal_psi::ArrayExtent;

        if let ValueType::Record(mut record, ..) = value {
            while let TypeReferenceNode::FixedArray { element_type, .. } =
                self.typed.type_reference_table.type_reference(reference)
            {
                let Some(StorageShape::FixedArray {
                    element, length, ..
                }) = self.records.get(record).map(|row| &row.shape)
                else {
                    return false;
                };
                if !matches!(length, ArrayExtent::Parameter { owner, .. } if *owner == id)
                    && self.typed.closed_fixed_array_length(reference).is_none()
                {
                    return false;
                }
                record = *element;
                reference = *element_type;
            }
        }
        crate::source_state::canonical_const_carrier_is_supported(self.typed, reference)
    }

    /// Builds a typed `ValueBinder` for a `const` or value parameter on an
    /// unspecialized machine or requirement.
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
        // Reflection descriptors borrow static program data rather than a
        // caller loan, so elided `'text` on `const R: CallableInfo` must not
        // add an input lifetime to the machine.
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
            // Treat compile-time reflection arrays as unborrowed
            // `[|reflect|::CallableInfo]` sequences for `Issuance::Only`,
            // `allow_readers`, and `allow_writers`; static binding checks length.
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
        ) && !is_callable_info
            && !is_header_type_parameter
            && !self.static_binder_carrier(id, type_reference, value_type)
        {
            return Err(crate::reject(
                id,
                self.declared_at(symbol),
                "value parameter does not have a supported static carrier",
            ));
        }
        Ok(ValueBinder {
            symbol,
            name: self.typed.symbols.name(symbol).to_owned(),
            value_type,
        })
    }

    /// Returns a generic machine's `const` and value parameters in declaration
    /// order. Unspecialized bodies see only each parameter's type and `requires`
    /// clauses (generics.md, "Value binders and const requirements").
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
                return Err(foreign(id, "value parameter without a symbol"));
            }
            if self.record_parameter(parameter.symbol).is_some() {
                // Handled by the source-only schema record table.
                continue;
            }
            if self.names_mathematical_data(id, type_reference) {
                // Omitted here to match `prepare_const_scope`.
                continue;
            }
            binders.push(self.static_value_binder(id, parameter.symbol, type_reference)?);
        }
        Ok(binders)
    }

    /// Installs a generic machine's declared type equations in topological order
    /// so dependent definitions resolve first. Concrete instantiations prove
    /// these clauses instead.
    pub(super) fn assume_type_equations(
        &mut self,
        id: MachineId,
        machine: &Machine,
    ) -> Checked<()> {
        if machine.declared_type_equations.is_empty() {
            return Ok(());
        }
        let typed = self.typed;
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
                return Err(foreign(
                    id,
                    "structural definition has no declared type binder",
                ));
            };
            let Some((_, bound)) = self.scope.iter().find(|(binder, _)| binder == symbol) else {
                return Err(foreign(
                    id,
                    "structural definition names another machine's binder",
                ));
            };
            if !typed.contains_type_reference(equation.definition) {
                return Err(foreign(id, "structural definition lost its retained type"));
            }
            // Only bind still-rigid parameters; do not overwrite a chosen value.
            if matches!(bound, ValueType::Rigid(_)) {
                definitions.push((*symbol, equation.definition));
            }
        }
        if definitions.is_empty() {
            return Ok(());
        }
        let key = |symbol: SymbolHandle| (symbol.generation(), symbol.arena_index());
        let mut targets = definitions
            .iter()
            .enumerate()
            .map(|(index, (symbol, _))| (key(*symbol), index))
            .collect::<Vec<_>>();
        if targets.len() > 1 {
            targets.sort_unstable_by_key(|row| row.0);
            if targets.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(crate::reject(
                    id,
                    self.declared_at(machine.symbol),
                    "a structural binder has more than one definition",
                ));
            }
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
                    1 => {
                        return Err(crate::reject(
                            id,
                            self.declared_at(machine.symbol),
                            "structural type definitions are cyclic",
                        ));
                    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::values::RigidType;

    #[test]
    fn type_equations_classify_missing_binders_as_foreign_and_duplicates_or_cycles_as_violations() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::TypeParameter, SymbolNameRef::Static("A")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("B")),
            ],
        );
        let a = children.handle_at(0);
        let b = children.handle_at(1);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let ref_a = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: a,
            name: Default::default(),
        });
        let ref_b = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: b,
            name: Default::default(),
        });
        let unit = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let foreign_eq = typed.declared_type_equations.insert_many([
            crate::source_state::machine::DeclaredTypeEquation {
                parameter: ref_a,
                definition: unit,
            },
        ]);
        let duplicate_eq = typed.declared_type_equations.insert_many([
            crate::source_state::machine::DeclaredTypeEquation {
                parameter: ref_a,
                definition: unit,
            },
            crate::source_state::machine::DeclaredTypeEquation {
                parameter: ref_a,
                definition: unit,
            },
        ]);
        let cyclic_eq = typed.declared_type_equations.insert_many([
            crate::source_state::machine::DeclaredTypeEquation {
                parameter: ref_a,
                definition: ref_b,
            },
            crate::source_state::machine::DeclaredTypeEquation {
                parameter: ref_b,
                definition: ref_a,
            },
        ]);

        let id = MachineId::new(1).expect("1 is nonzero");
        let mut machine = Machine::default();

        // Missing binder in scope -> ForeignIdentity.
        let mut program = Program::new(&typed, false);
        machine.declared_type_equations = foreign_eq;
        let err = program
            .assume_type_equations(id, &machine)
            .expect_err("foreign binder must refuse");
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // Duplicate definition -> Violation.
        program.scope = vec![
            (a, ValueType::Rigid(RigidType(0))),
            (b, ValueType::Rigid(RigidType(1))),
        ];
        machine.declared_type_equations = duplicate_eq;
        let err = program
            .assume_type_equations(id, &machine)
            .expect_err("duplicate binder definition must reject");
        assert_eq!(err.reason, RefusalReason::Violation);

        // Cyclic definitions -> Violation.
        machine.declared_type_equations = cyclic_eq;
        let err = program
            .assume_type_equations(id, &machine)
            .expect_err("cyclic definitions must reject");
        assert_eq!(err.reason, RefusalReason::Violation);
    }
}
