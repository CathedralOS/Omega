use crate::source_state::{
    AccessViewPlan, StaticConstArgumentValue, TypedTrees, static_const_argument_value,
};
use crate::source_state::{expression, types};

pub(crate) mod reference_descriptors {
    use crate::source_state::{TypedTrees, types::TypeReferenceHandle, types::TypeReferenceNode};
    use symbols::{BuiltinTypeAtom, SymbolKind};

    impl TypedTrees {
        pub fn reference_descriptor_word_count(
            &self,
            mut referee: TypeReferenceHandle,
        ) -> Option<u64> {
            let mut first_visited = None;
            let mut visited = Vec::new();
            loop {
                if !self.type_reference_table.contains_type_reference(referee) {
                    return None;
                }
                match self.type_reference_table.type_reference(referee) {
                    TypeReferenceNode::Constrained { base_type, .. } => {
                        if let Some(first) = first_visited {
                            if first == referee || visited.contains(&referee) {
                                return None;
                            }
                            visited.push(referee);
                        } else {
                            first_visited = Some(referee);
                        }
                        referee = *base_type;
                    }
                    TypeReferenceNode::Slice { .. } => return Some(2),
                    TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::Unit => return Some(1),
                    TypeReferenceNode::Named { symbol, .. }
                    | TypeReferenceNode::Generic {
                        base_symbol: symbol,
                        ..
                    } => {
                        if !symbol.is_valid() {
                            return None;
                        }
                        if let Some(atom) = self.symbols.builtin_type_atom(*symbol) {
                            return (atom != BuiltinTypeAtom::Slice).then_some(1);
                        }
                        return match self.symbols.get(*symbol).kind {
                            SymbolKind::Data
                                if self.unique_data_definition_by_symbol(*symbol).is_some() =>
                            {
                                Some(1)
                            }
                            SymbolKind::Machine if self.machine_by_symbol(*symbol).is_some() => {
                                Some(1)
                            }
                            _ => None,
                        };
                    }
                    TypeReferenceNode::ConstExpression(_) => return None,
                }
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::source_state::{
            data::{DataDefinition, TypeParameter, TypeParameterKind},
            name::Identifier,
        };
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolHandle, SymbolNameRef};

        #[test]
        fn descriptor_shape_requires_known_referent_kind_without_pointee_geometry() {
            let mut symbols = SymbolTableBuilder::default();
            let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("descriptors"));
            let children = symbols.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain([
                        (SymbolKind::Data, SymbolNameRef::Static("Open")),
                        (SymbolKind::Data, SymbolNameRef::Static("string")),
                        (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                        (SymbolKind::TypeParameter, SymbolNameRef::Static("u64")),
                        (SymbolKind::BuiltinType, SymbolNameRef::Static("Slice")),
                    ]),
            );
            let data = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
            let string = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 1);
            let unknown = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 2);
            let primitive_spelling = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 3);
            let fake_slice = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 4);
            let marker = symbols
                .insert_children(
                    data,
                    [(SymbolKind::TypeParameter, SymbolNameRef::Static("N"))],
                )
                .handle_at(0);
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            let named = |program: &mut TypedTrees, symbol: SymbolHandle, name: &str| {
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol,
                        name: Identifier::generated(name),
                    })
            };
            let u64_type = named(
                &mut program,
                children.handle_at(BuiltinTypeAtom::U64.ordinal() as u32),
                "u64",
            );
            let marker_type = named(&mut program, marker, "N");
            let parameters = program.data_type_parameters.insert_many([TypeParameter {
                symbol: marker,
                name: Identifier::generated("N"),
                kind: TypeParameterKind::Const {
                    type_reference: u64_type,
                },
                ..Default::default()
            }]);
            program.push_data_definition(DataDefinition {
                symbol: data,
                name: Identifier::generated("Open"),
                type_parameters: parameters,
                ..Default::default()
            });
            program.push_data_definition(DataDefinition {
                symbol: string,
                name: Identifier::generated("string"),
                ..Default::default()
            });
            let arguments = program
                .type_reference_table
                .insert_type_reference_handles([marker_type]);
            let open = program
                .type_reference_table
                .insert(TypeReferenceNode::Generic {
                    base_symbol: data,
                    base_name: Identifier::generated("Open"),
                    lifetime_arguments: Vec::new(),
                    arguments,
                });
            assert!(program.closed_data_definition(open).is_none());
            assert_eq!(program.reference_descriptor_word_count(open), Some(1));
            assert_eq!(program.reference_descriptor_word_count(u64_type), Some(1));
            let unknown = named(&mut program, unknown, "T");
            assert_eq!(program.reference_descriptor_word_count(unknown), None);
            let primitive_spelling = named(&mut program, primitive_spelling, "u64");
            assert_eq!(
                program.reference_descriptor_word_count(primitive_spelling),
                None
            );
            let string = named(&mut program, string, "string");
            assert_eq!(program.reference_descriptor_word_count(string), Some(1));
            let unresolved = named(&mut program, SymbolHandle::invalid(), "string");
            assert_eq!(program.reference_descriptor_word_count(unresolved), None);
            let fake_slice = named(&mut program, fake_slice, "Slice");
            assert_eq!(program.reference_descriptor_word_count(fake_slice), None);
            let builtin_slice = named(
                &mut program,
                children.handle_at(BuiltinTypeAtom::Slice.ordinal() as u32),
                "Slice",
            );
            assert_eq!(program.reference_descriptor_word_count(builtin_slice), None);
            let slice = program
                .type_reference_table
                .insert(TypeReferenceNode::Slice {
                    element_type: unknown,
                });
            let constrained = program
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: slice,
                    constraints: Default::default(),
                });
            assert_eq!(program.reference_descriptor_word_count(slice), Some(2));
            assert_eq!(
                program.reference_descriptor_word_count(constrained),
                Some(2)
            );
            let reference = program
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: slice,
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: None,
                });
            assert_eq!(program.reference_descriptor_word_count(reference), Some(1));
            assert_eq!(
                program.reference_descriptor_word_count(TypeReferenceHandle::invalid()),
                None
            );
            assert_eq!(
                program.reference_descriptor_word_count(TypeReferenceHandle::from_parts(
                    open.arena_index(),
                    open.generation() + 1
                )),
                None
            );
        }
    }
}

impl TypedTrees {
    pub fn retain_collection_result_types(&mut self, reference: types::TypeReferenceHandle) {
        self.tables
            .type_reference_table
            .retain_collection_result_types(&self.symbols, reference);
    }

    pub fn unwrapped_type_reference(
        &self,
        type_reference: types::TypeReferenceHandle,
    ) -> Option<types::TypeReferenceHandle> {
        type_reference.is_valid().then(|| {
            self.type_reference_table
                .peeled_type_reference(type_reference)
        })
    }

    /*
        A nominal whose values a contract can name field by field: a
        checked-shape, non-generic declaration with no quotient and no laid
        layout, access view or wire schema that would give its fields a
        representation the proof side cannot read structurally.
    */
    /*
        The erased scalar lanes of one erased binding type, in declaration
        order. A primitive, or a shared reference to one, is a single lane
        with an empty path. A closed record of runtime-relevant scalar
        fields (nested records included), by value or behind a shared
        reference, contributes one lane per scalar leaf, so a contract can
        name `record.field` without the record acquiring a runtime field,
        address, read or cleanup. Every other type has no lanes: arrays,
        sums, erased fields and proof-only carriers stay with the
        contract-term lane or are refused by its admission.

        This is the only owner of the expansion. Erased formal positions,
        parameter plans and call-site actuals all index the lanes it
        returns; none re-derives the leaf order.
    */
    /*
        Dense index of the first erased scalar lane owned by the parameter at
        `position`: the lanes of every erased formal authored before it.
    */
    pub fn display_type_reference(&self, type_reference: types::TypeReferenceHandle) -> String {
        self.type_reference_table.display_name(type_reference)
    }

    pub fn display_type_reference_with_constraints(
        &self,
        type_reference: types::TypeReferenceHandle,
    ) -> String {
        self.type_reference_table
            .display_name_with_constraints(type_reference, &self.expression_table)
    }

    pub fn primitive_type_reference(
        &self,
        type_reference: types::TypeReferenceHandle,
    ) -> Option<types::PrimitiveType> {
        self.type_reference_table
            .primitive_type(type_reference, &self.symbols)
    }

    pub fn static_const_argument_identity(
        &self,
        argument: &expression::StaticMachineArgument,
    ) -> Option<String> {
        match static_const_argument_value(self, argument)? {
            StaticConstArgumentValue::Integer(value) => Some(
                application_identity::const_value::FiniteScalarValue::Integer(value)
                    .canonical_identity(),
            ),
            StaticConstArgumentValue::Literal(literal) => Some(format!(
                "named(name({}))",
                crate::source_state::escape(&literal.to_string())
            )),
            StaticConstArgumentValue::Canonical(value) => value.application_identity(),
        }
    }

    pub fn static_const_type_reference_identity(
        &self,
        reference: types::TypeReferenceHandle,
    ) -> Option<String> {
        if let Some(literal) = self.static_const_literal_from_type_reference(reference) {
            return self.static_const_argument_identity(&expression::StaticMachineArgument {
                const_literal: Some(literal),
                ..expression::StaticMachineArgument::default()
            });
        }
        match self.type_reference_table.type_reference(reference) {
            types::TypeReferenceNode::ConstExpression(value) => {
                let expression::ExpressionNode::Boolean(value) =
                    self.expression_table.expression(*value)
                else {
                    return None;
                };
                Some(
                    application_identity::const_value::FiniteScalarValue::Boolean(*value)
                        .canonical_identity(),
                )
            }
            types::TypeReferenceNode::Named { symbol, name } if symbol.is_valid() => self
                .static_const_argument_identity(&expression::StaticMachineArgument {
                    symbol: *symbol,
                    path: vec![name.clone()].into_boxed_slice(),
                    ..expression::StaticMachineArgument::default()
                }),
            types::TypeReferenceNode::Named { symbol, name } => self
                .static_const_argument_identity(&expression::StaticMachineArgument {
                    symbol: *symbol,
                    path: vec![name.clone()].into_boxed_slice(),
                    ..expression::StaticMachineArgument::default()
                })
                .or_else(|| Some(self.normalized_type_identity_text(reference))),
            _ => None,
        }
    }

    pub fn static_binding_matches_argument(
        &self,
        kind: &crate::source_state::data::TypeParameterKind,
        value: &crate::source_state::static_applications::StaticMachineBindingValue,
        argument: &crate::source_state::expression::StaticMachineArgument,
        source_owner: symbols::SymbolHandle,
        binding_owner: symbols::SymbolHandle,
    ) -> bool {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::static_applications::StaticMachineBindingValue;
        match (kind, value) {
            (TypeParameterKind::Proof { .. }, StaticMachineBindingValue::Proof(actual)) => {
                // This compares the retained citation, not logical proof
                // identity and not a selected executable declaration.
                argument == actual
            }
            (TypeParameterKind::Type, StaticMachineBindingValue::Type(actual)) => {
                use crate::source_state::type_identity::{
                    IndexIdentityArgument, applied_index_identity,
                };
                applied_index_identity(
                    self,
                    IndexIdentityArgument::StaticArgument(argument),
                    source_owner,
                    &[],
                )
                .zip(applied_index_identity(
                    self,
                    IndexIdentityArgument::TypeArgument(*actual),
                    binding_owner,
                    &[],
                ))
                .is_some_and(|(expected, actual)| expected == actual)
            }
            (
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference },
                StaticMachineBindingValue::Const(actual),
            ) => {
                if self
                    .static_record_schema(*type_reference, binding_owner)
                    .is_some()
                    || self
                        .static_record_schema(*type_reference, source_owner)
                        .is_some()
                {
                    use crate::source_state::type_identity::{
                        IndexIdentityArgument, applied_index_identity,
                    };
                    return applied_index_identity(
                        self,
                        IndexIdentityArgument::StaticArgument(argument),
                        source_owner,
                        &[],
                    )
                    .zip(applied_index_identity(
                        self,
                        IndexIdentityArgument::TypeReference(*actual),
                        binding_owner,
                        &[],
                    ))
                    .is_some_and(|(expected, actual)| expected == actual);
                }
                if self.is_closed_aggregate_operand(*type_reference, argument) {
                    let Ok(bound) = self.static_operand_from_type_reference(*actual) else {
                        return false;
                    };
                    let identity = |operand: &_| {
                        self.canonical_aggregate_argument(*type_reference, operand)
                            .ok()
                            .and_then(|value| value.application_identity())
                    };
                    return identity(argument)
                        .zip(identity(&bound))
                        .is_some_and(|(a, b)| a == b);
                }
                // Inference may carry the same scalar as a typed operand, while
                // the binding retains its landed literal. Compare their values at
                // the declared carrier before considering symbolic operands.
                if let Some(primitive) = self.primitive_type_reference(*type_reference)
                    && (primitive.computational_integer().is_some()
                        || primitive == types::PrimitiveType::Bool)
                {
                    let Ok(bound_operand) = self.static_operand_from_type_reference(*actual) else {
                        return false;
                    };
                    let supplied = self.callable_scalar_value(primitive, argument);
                    let bound = self.callable_scalar_value(primitive, &bound_operand);
                    match (supplied, bound) {
                        (Ok(supplied), Ok(bound)) => return supplied == bound,
                        (Err(_), Err(_))
                            if static_const_argument_value(self, &bound_operand).is_none()
                                && static_const_argument_value(self, argument).is_none() => {}
                        _ => return false,
                    }
                }
                if let Some((expected, actual)) = self
                    .static_const_argument_identity(argument)
                    .zip(self.static_const_type_reference_identity(*actual))
                {
                    return expected == actual;
                }
                let expression = argument.type_reference.is_valid()
                    && matches!(
                        self.type_reference_table
                            .type_reference(argument.type_reference),
                        types::TypeReferenceNode::ConstExpression(_)
                    );
                let value = if expression {
                    crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                        argument,
                    )
                } else if argument.symbol.is_valid()
                    && self.symbols.get(argument.symbol).kind == symbols::SymbolKind::TypeParameter
                    && self
                        .data_type_parameter_by_symbol(argument.symbol)
                        .is_some_and(|parameter| {
                            matches!(parameter.kind, TypeParameterKind::Const { .. })
                        })
                    && argument.const_literal.is_none()
                    && argument.application.is_none()
                    && argument.evidence_projection.is_none()
                    && (!argument.type_reference.is_valid()
                        || matches!(
                            self.type_reference_table.type_reference(argument.type_reference),
                            types::TypeReferenceNode::Named { symbol, .. } if *symbol == argument.symbol
                        ))
                {
                    crate::source_state::type_identity::IndexIdentityArgument::Subject(
                        argument.symbol,
                    )
                } else {
                    return false;
                };
                crate::source_state::type_identity::applied_index_identity(
                    self,
                    value,
                    source_owner,
                    &[],
                )
                .zip(crate::source_state::type_identity::applied_index_identity(
                    self,
                    crate::source_state::type_identity::IndexIdentityArgument::TypeReference(
                        *actual,
                    ),
                    binding_owner,
                    &[],
                ))
                .is_some_and(|(expected, actual)| expected == actual)
            }
            (
                TypeParameterKind::Machine {
                    contract:
                        crate::source_state::data::MachineParameterContract::RequirementIdentity,
                },
                StaticMachineBindingValue::Machine(actual),
            )
            | (TypeParameterKind::Implementation, StaticMachineBindingValue::Conformance(actual)) => {
                self.same_static_machine_operand(argument, source_owner, actual, binding_owner)
            }
            (TypeParameterKind::Machine { .. }, StaticMachineBindingValue::Machine(actual)) => {
                // Executable callable selections can name the machine or
                // its entry. Declaration-only operands keep their exact
                // authored correspondence in the preceding arm.
                use crate::source_state::type_identity::{
                    IndexIdentityArgument, portable_applied_index_identity,
                };
                argument.const_literal == actual.const_literal
                    && argument.evidence_projection == actual.evidence_projection
                    && portable_applied_index_identity(
                        self,
                        IndexIdentityArgument::StaticArgument(argument),
                        source_owner,
                        &[],
                    )
                    .zip(portable_applied_index_identity(
                        self,
                        IndexIdentityArgument::StaticArgument(actual),
                        binding_owner,
                        &[],
                    ))
                    .is_some_and(|(left, right)| left == right)
            }
            (
                TypeParameterKind::Value { .. },
                StaticMachineBindingValue::RuntimeValue { subject, .. },
            ) => {
                subject.is_valid()
                    && argument.symbol == *subject
                    && argument.const_literal.is_none()
                    && argument.application.is_none()
                    && argument.evidence_projection.is_none()
            }
            _ => false,
        }
    }

    /// Whether two machine or conformance operands select the same thing.
    ///
    /// Each call spells its operand through its own type reference, so two
    /// calls that select one operand differ by handle and never compare
    /// equal field for field. Everything authored must still match exactly;
    /// only the type reference is compared by what it denotes, as type and
    /// constant operands already are.
    pub(crate) fn same_static_machine_operand(
        &self,
        left: &crate::source_state::expression::StaticMachineArgument,
        left_owner: symbols::SymbolHandle,
        right: &crate::source_state::expression::StaticMachineArgument,
        right_owner: symbols::SymbolHandle,
    ) -> bool {
        use crate::source_state::type_identity::applied_type_identity;
        self.expression_table
            .static_arguments_equal_with(left, right, &|left, right| {
                left == right
                    || left.is_valid()
                        && right.is_valid()
                        && applied_type_identity(self, left, left_owner, &[])
                            .zip(applied_type_identity(self, right, right_owner, &[]))
                            .is_some_and(|(left, right)| left == right)
            })
    }

    pub fn access_view_plan_for_type_reference(
        &self,
        type_reference: types::TypeReferenceHandle,
    ) -> Option<&AccessViewPlan> {
        if self.access_view_plans.is_empty() {
            return None;
        }
        let view_symbol = self.type_reference_table.type_symbol(type_reference);
        if !view_symbol.is_valid() {
            return None;
        }
        self.access_view_plans
            .iter()
            .find(|view| view.data_symbol == view_symbol)
    }

    pub fn access_view_plan_for_input_type_reference(
        &self,
        type_reference: types::TypeReferenceHandle,
    ) -> Option<&AccessViewPlan> {
        let types::TypeReferenceNode::Reference { referee, .. } =
            self.type_reference_table.type_reference(type_reference)
        else {
            return None;
        };
        self.access_view_plan_for_type_reference(*referee)
    }

    pub fn is_borrowed_byte_slice(&self, type_reference: types::TypeReferenceHandle) -> bool {
        self.type_reference_table
            .is_borrowed_byte_slice(type_reference, &self.symbols)
    }

    pub fn type_multiplicity(
        &self,
        mut type_reference: types::TypeReferenceHandle,
    ) -> language_core::Multiplicity {
        use language_core::Multiplicity;
        use types::TypeReferenceNode;

        loop {
            if !type_reference.is_valid() {
                return Multiplicity::Affine;
            }
            if let Some(storage) = self.layout_storage_arguments(type_reference) {
                type_reference = storage.semantic_type;
                continue;
            }
            match self.type_reference_table.type_reference(type_reference) {
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Unit => return Multiplicity::Unrestricted,
                TypeReferenceNode::Constrained { base_type, .. } => {
                    type_reference = *base_type;
                }
                TypeReferenceNode::FixedArray { element_type, .. } => {
                    return self.stored_value_multiplicity(*element_type);
                }
                TypeReferenceNode::Named { symbol, name } => {
                    let parameter = if symbol.is_valid() {
                        self.first_data_type_parameter_by_symbol(*symbol)
                    } else {
                        self.data_type_parameters.iter().find_map(|(_, parameter)| {
                            (parameter.symbol == *symbol).then_some(parameter)
                        })
                    };
                    if let Some(parameter) = parameter {
                        return parameter.bounds.multiplicity;
                    }
                    if self.symbols.primitive_type(*symbol).is_some() {
                        return Multiplicity::Unrestricted;
                    }
                    let definition = self.data_definition_by_symbol(*symbol).or_else(|| {
                        let position = self
                            .tables
                            .data_definitions
                            .first_position_for_name(self.roots.data_definitions, name.as_str())?;
                        self.data_definitions().get(position)
                    });
                    return definition
                        .map(|definition| definition.properties.multiplicity)
                        .unwrap_or(Multiplicity::Affine);
                }
                TypeReferenceNode::Generic {
                    base_symbol,
                    base_name,
                    ..
                } => {
                    let definition = self.data_definition_by_symbol(*base_symbol).or_else(|| {
                        let position = self.tables.data_definitions.first_position_for_name(
                            self.roots.data_definitions,
                            base_name.as_str(),
                        )?;
                        self.data_definitions().get(position)
                    });
                    return definition
                        .map(|definition| definition.properties.multiplicity)
                        .unwrap_or(Multiplicity::Affine);
                }
                TypeReferenceNode::Callable { .. } => return Multiplicity::Unrestricted,
                TypeReferenceNode::Slice { .. } => return Multiplicity::Affine,
            }
        }
    }

    pub fn stored_value_multiplicity(
        &self,
        mut type_reference: types::TypeReferenceHandle,
    ) -> language_core::Multiplicity {
        loop {
            match self.type_reference_table.type_reference(type_reference) {
                types::TypeReferenceNode::Reference { access, .. }
                    if *access != language_core::ReferenceAccess::Shared =>
                {
                    return language_core::Multiplicity::Affine;
                }
                types::TypeReferenceNode::Constrained { base_type, .. } => {
                    type_reference = *base_type;
                }
                _ => return self.type_multiplicity(type_reference),
            }
        }
    }

    pub fn type_reference_symbol(
        &self,
        type_reference: types::TypeReferenceHandle,
    ) -> symbols::SymbolHandle {
        self.type_reference_table.type_symbol(type_reference)
    }
}
#[cfg(test)]
pub(crate) mod static_const_binding_tests {
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{MachineParameterContract, TypeParameter, TypeParameterKind};
    use crate::source_state::expression::{
        EvidenceProjection, ExpressionNode, StaticMachineArgument, StaticSymbolApplication,
        TableNamePath,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::static_applications::StaticMachineBindingValue;
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use crate::source_symbols::SymbolTableBuilder;
    use numeric_literals::{IntegerLiteral, IntegerRadix};
    use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

    macro_rules! same {
        ($fixture:expr => $argument:expr => $reference:expr => $owner:expr) => {
            matches($fixture, $argument, $reference, $owner)
        };
    }

    struct Fixture {
        program: TypedTrees,
        owner: SymbolHandle,
        foreign_owner: SymbolHandle,
        carrier: TypeReferenceHandle,
        parameters: [SymbolHandle; 6],
        references: [TypeReferenceHandle; 6],
    }

    fn fixture() -> Fixture {
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("binding_tests"));
        let roots = builder
            .insert_children(
                root,
                [
                    (SymbolKind::Machine, SymbolNameRef::Static("Owner")),
                    (SymbolKind::Machine, SymbolNameRef::Static("Foreign")),
                    (SymbolKind::Data, SymbolNameRef::Static("i32")),
                ],
            )
            .handles()
            .collect::<Vec<_>>();
        let (owner, foreign_owner, carrier_symbol) = (roots[0], roots[1], roots[2]);
        let local = builder
            .insert_children(
                owner,
                [
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("Tag")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("Other")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("Type")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("Value")),
                    (
                        SymbolKind::MachineParameter,
                        SymbolNameRef::Static("Machine"),
                    ),
                ],
            )
            .handles()
            .collect::<Vec<_>>();
        let foreign = builder
            .insert_children(
                foreign_owner,
                [(SymbolKind::TypeParameter, SymbolNameRef::Static("Tag"))],
            )
            .start();
        let parameters = [local[0], local[1], local[2], local[3], local[4], foreign];
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..TypedTrees::default()
        };
        let carrier = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: carrier_symbol,
                name: Identifier::from("i32"),
            });
        let kinds = [
            TypeParameterKind::Const {
                type_reference: carrier,
            },
            TypeParameterKind::Const {
                type_reference: carrier,
            },
            TypeParameterKind::Type,
            TypeParameterKind::Value {
                type_reference: carrier,
            },
            TypeParameterKind::Machine {
                contract: MachineParameterContract::RequirementIdentity,
            },
            TypeParameterKind::Const {
                type_reference: carrier,
            },
        ];
        for (symbol, kind) in parameters.into_iter().zip(kinds) {
            let name = Identifier::from(program.symbols.name(symbol));
            program.data_type_parameters.insert(TypeParameter {
                symbol,
                name,
                kind,
                ..TypeParameter::default()
            });
        }
        let references = parameters.map(|symbol| {
            let name = Identifier::from(program.symbols.name(symbol));
            program
                .type_reference_table
                .insert(TypeReferenceNode::Named { symbol, name })
        });
        Fixture {
            program,
            owner,
            foreign_owner,
            carrier,
            parameters,
            references,
        }
    }

    fn named(fixture: &Fixture, index: usize) -> StaticMachineArgument {
        StaticMachineArgument {
            symbol: fixture.parameters[index],
            path: vec![Identifier::from(
                fixture.program.symbols.name(fixture.parameters[index]),
            )]
            .into_boxed_slice(),
            ..StaticMachineArgument::default()
        }
    }

    fn matches(
        fixture: &Fixture,
        argument: &StaticMachineArgument,
        retained: TypeReferenceHandle,
        retained_owner: SymbolHandle,
    ) -> bool {
        fixture.program.static_binding_matches_argument(
            &TypeParameterKind::Const {
                type_reference: fixture.carrier,
            },
            &StaticMachineBindingValue::Const(retained),
            argument,
            fixture.owner,
            retained_owner,
        )
    }

    fn integer(value: &str) -> IntegerLiteral {
        IntegerLiteral::from_parts(false, IntegerRadix::Decimal, value).unwrap()
    }

    #[test]
    fn open_const_rejoins_its_exact_retained_named_value() {
        let fixture = fixture();
        let argument = named(&fixture, 0);
        assert!(same!(&fixture => &argument => fixture.references[0] => fixture.owner));
        let typed_argument = StaticMachineArgument {
            type_reference: fixture.references[0],
            ..argument
        };
        assert!(same!(&fixture => &typed_argument => fixture.references[0] => fixture.owner));
    }

    #[test]
    fn static_const_identity_uses_the_retained_value_without_reparsing_a_key() {
        let program = TypedTrees::default();
        for (radix, digits, expected) in [
            (IntegerRadix::Hexadecimal, "10", "named(integer-const(16))"),
            (
                IntegerRadix::Decimal,
                "18446744073709551616",
                "named(integer-const(18446744073709551616))",
            ),
            (
                IntegerRadix::Decimal,
                "170141183460469231731687303715884105728",
                "named(name(170141183460469231731687303715884105728))",
            ),
        ] {
            let argument = StaticMachineArgument {
                const_literal: Some(IntegerLiteral::from_parts(false, radix, digits).unwrap()),
                ..StaticMachineArgument::default()
            };
            assert_eq!(
                program.static_const_argument_identity(&argument).as_deref(),
                Some(expected)
            );
        }
        let malformed = StaticMachineArgument {
            path: vec![Identifier::from("canonical-const:broken")].into_boxed_slice(),
            ..StaticMachineArgument::default()
        };
        assert!(program.static_const_argument_identity(&malformed).is_none());
    }

    #[test]
    fn another_const_or_same_spelled_foreign_const_is_not_the_selected_value() {
        let fixture = fixture();
        let argument = named(&fixture, 0);
        assert!(!same!(&fixture => &argument => fixture.references[1] => fixture.owner));
        assert!(!same!(&fixture => &argument => fixture.references[5] => fixture.foreign_owner));
        assert!(!same!(&fixture => &named(&fixture, 5) => fixture.references[0] => fixture.owner));
    }

    #[test]
    fn receiving_const_kind_does_not_reclassify_type_value_or_machine_binders() {
        let fixture = fixture();
        for index in [2, 3, 4] {
            let argument = StaticMachineArgument {
                type_reference: fixture.references[index],
                ..named(&fixture, index)
            };
            assert!(!same!(&fixture => &argument => fixture.references[index] => fixture.owner));
        }
    }

    #[test]
    fn named_const_rejects_conflicting_or_mixed_source_payloads() {
        let fixture = fixture();
        let original = named(&fixture, 0);
        let conflicting_reference = StaticMachineArgument {
            type_reference: fixture.references[1],
            ..original.clone()
        };
        assert!(
            !same!(&fixture => &conflicting_reference => fixture.references[0] => fixture.owner)
        );
        let mixed_literal = StaticMachineArgument {
            const_literal: Some(integer("7")),
            ..original.clone()
        };
        assert!(!same!(&fixture => &mixed_literal => fixture.references[0] => fixture.owner));
        let mixed_application = StaticMachineArgument {
            application: Some(Box::new(StaticSymbolApplication {
                member: arena::Handle::invalid(),
                lifetime_arguments: Box::default(),
                arguments: Box::default(),
            })),
            ..original.clone()
        };
        assert!(!same!(&fixture => &mixed_application => fixture.references[0] => fixture.owner));
        let mixed_evidence = StaticMachineArgument {
            evidence_projection: Some(EvidenceProjection {
                term: Identifier::from("proof"),
                member: Identifier::from("value"),
                term_symbol: SymbolHandle::invalid(),
            }),
            ..original
        };
        assert!(!same!(&fixture => &mixed_evidence => fixture.references[0] => fixture.owner));
    }

    #[test]
    fn closed_literal_value_comparison_keeps_equal_and_unequal_values_distinct() {
        let mut fixture = fixture();
        let seven = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: SymbolHandle::invalid(),
                name: Identifier::from("7"),
            });
        let nineteen = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: SymbolHandle::invalid(),
                name: Identifier::from("19"),
            });
        let argument = StaticMachineArgument {
            const_literal: Some(integer("7")),
            ..StaticMachineArgument::default()
        };
        assert!(matches(&fixture, &argument, seven, fixture.owner));
        assert!(!matches(&fixture, &argument, nineteen, fixture.owner));
    }

    #[test]
    fn existing_const_expression_value_route_keeps_exact_open_subject_identity() {
        let mut fixture = fixture();
        let expression = fixture
            .program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                head_symbol: fixture.parameters[0],
                symbol: fixture.parameters[0],
                ..TableNamePath::default()
            }));
        let reference = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(expression));
        let argument = StaticMachineArgument {
            type_reference: reference,
            ..StaticMachineArgument::default()
        };
        assert!(same!(&fixture => &argument => fixture.references[0] => fixture.owner));
        assert!(!same!(&fixture => &argument => fixture.references[1] => fixture.owner));
    }
}
