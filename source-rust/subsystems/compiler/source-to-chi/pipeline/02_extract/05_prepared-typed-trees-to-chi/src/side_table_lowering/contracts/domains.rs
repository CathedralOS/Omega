// Domain entry clauses, `data ... requires` standing invariants, generic-width `requires`, proof-fact membership routing, and domain predicate expansion.

use super::*;

/// Lowers `domain ... requires ...` predicates for an `as +Domain` domain-entry cast
/// into canonical `ExpressionKind::Establish` clauses with `self` bound to `ValueId(1)`.
pub(in super::super) fn domain_width_param_name(
    context: &SideTableContext<'_>,
    domain_def: &DomainDefinition,
) -> Option<String> {
    if !domain_def.target_type.is_valid() {
        return None;
    }
    let syntax_trees::types::TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = context
        .syntax
        .type_references
        .type_reference(domain_def.target_type)
    else {
        return None;
    };
    if !matches!(base_name.as_str(context.syntax), "u" | "i") {
        return None;
    }
    let [width_arg] = context
        .syntax
        .type_references
        .type_reference_handles(*arguments)
    else {
        return None;
    };
    match context.syntax.type_references.type_reference(*width_arg) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            Some(ident.as_str(context.syntax).to_owned())
        }
        syntax_trees::types::TypeReferenceNode::ConstExpression(width_expr) => {
            let ExpressionNode::Name { members, .. } =
                context.syntax.expressions.expression(*width_expr)
            else {
                return None;
            };
            let [ident] = context.syntax.expressions.identifier_path_members(*members) else {
                return None;
            };
            Some(ident.as_str(context.syntax).to_owned())
        }
        _ => None,
    }
}

pub(in super::super) fn domain_carrier_type_param_name(
    context: &SideTableContext<'_>,
    domain_def: &DomainDefinition,
) -> Option<String> {
    if !domain_def.target_type.is_valid() {
        return None;
    }
    let syntax_trees::types::TypeReferenceNode::Named(ident) = context
        .syntax
        .type_references
        .type_reference(domain_def.target_type)
    else {
        return None;
    };
    let name = ident.as_str(context.syntax);
    let type_parameters = context
        .syntax
        .items
        .type_parameters(domain_def.type_parameters);
    type_parameters
        .iter()
        .any(|param| {
            matches!(param.kind, syntax_trees::item::TypeParameterKind::Type)
                && param.name.as_str(context.syntax) == name
        })
        .then(|| name.to_owned())
}

pub(in super::super) fn scalar_type_to_type_id(
    context: &SideTableContext<'_>,
    scalar_type: ScalarType,
) -> Option<TypeId> {
    match scalar_type {
        ScalarType::UnsizedBoolean => Some(TypeId::BOOL),
        ScalarType::BooleanBits(width) => {
            let want_bits = u64::from(width.bits());
            for raw in 1..=context.typed.type_pool.len() as u32 {
                if let Some(tid) = TypeId::new(raw)
                    && let Some(row) = context.typed.type_pool.row(tid)
                    && row.boolean_width() == Some(want_bits)
                {
                    return Some(tid);
                }
            }
            None
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some(TypeId::F32),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some(TypeId::F64),
        ScalarType::Integer(int_ty) => {
            if int_ty.is_address() {
                return Some(TypeId::ADDRESS);
            }
            let want_signed = u32::from(int_ty.sign() == IntegerSign::Signed);
            let want_bits = int_ty.bits().map_or(0u32, u32::from);
            for raw in 1..=context.typed.type_pool.len() as u32 {
                if let Some(tid) = TypeId::new(raw)
                    && let Some(row) = context.typed.type_pool.row(tid)
                    && row.kind == TypeKind::Int
                    && row.data_first == want_signed
                    && row.data_second == want_bits
                {
                    return Some(tid);
                }
            }
            None
        }
        _ => None,
    }
}

pub(in super::super) fn bind_domain_carrier_type_param(
    context: &SideTableContext<'_>,
    domain_def: &DomainDefinition,
    scalar_type: ScalarType,
    domain_scope: &mut ClauseScope<'_>,
) {
    let Some(carrier_name) = domain_carrier_type_param_name(context, domain_def) else {
        return;
    };
    let Some(carrier_ty) = scalar_type_to_type_id(context, scalar_type) else {
        return;
    };
    let type_parameters = context
        .syntax
        .items
        .type_parameters(domain_def.type_parameters);
    for parameter in type_parameters {
        if matches!(parameter.kind, syntax_trees::item::TypeParameterKind::Type)
            && parameter.name.as_str(context.syntax) == carrier_name
            && let Some(param_symbol) = context
                .resolved
                .parameter_symbol(parameter.name.source_span())
            && !domain_scope
                .type_param_bindings
                .iter()
                .any(|(sym, _)| *sym == param_symbol)
        {
            domain_scope
                .type_param_bindings
                .push((param_symbol, carrier_ty));
        }
    }
}

pub(in super::super) fn domain_width_const_binding(
    context: &SideTableContext<'_>,
    domain_def: &DomainDefinition,
    scalar_type: ScalarType,
) -> Option<(Arc<str>, ScalarTerm, ScalarType)> {
    let ScalarType::Integer(int_type) = scalar_type else {
        return None;
    };
    let bits = int_type.bits()?;
    let name = domain_width_param_name(context, domain_def)?;
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let term = ScalarTerm::integer_literal(u64_ty, bignum::BigInt::from(bits)).ok()?;
    Some((Arc::from(name), term, ScalarType::Integer(u64_ty)))
}

pub(crate) fn lower_domain_entry_clauses(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    spec_type_arguments: &[u32],
    domain_def: &DomainDefinition,
    scalar_type: ScalarType,
    mut const_bindings: Vec<(Arc<str>, ScalarTerm, ScalarType)>,
) -> Checked<Vec<Proposition>> {
    let facts: Vec<ProofFact> = context.syntax.items.proof_facts(domain_def.facts).to_vec();
    if facts.is_empty() {
        return Ok(Vec::new());
    }
    if let Some((width_name, term, ty)) =
        domain_width_const_binding(context, domain_def, scalar_type)
        && !const_bindings
            .iter()
            .any(|(name, _, _)| name == &width_name)
    {
        const_bindings.push((width_name, term, ty));
    }
    let mut scope =
        ClauseScope::for_domain_entry(machine_id, spec_type_arguments, scalar_type, const_bindings);
    bind_domain_carrier_type_param(context, domain_def, scalar_type, &mut scope);
    let mut lowered = Vec::new();
    for fact in facts {
        lower_proof_fact(context, &scope, fact, &mut lowered)?;
    }
    if lowered.is_empty() {
        Ok(Vec::new())
    } else {
        crate::canonical::clauses(lowered, crate::canonical::Repeated::Merge, machine_id)
    }
}

/// Publish the complete carrier predicate independently of the issuer list.
/// The declaration uses the same canonical self slot as a cast or entry check.
pub(crate) fn lower_record_requires_facts(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    record_id: StructuralTypeId,
    facts: &[(ProofFact, Vec<u32>)],
) -> Checked<Vec<Proposition>> {
    let mut lowered = Vec::new();
    for (fact, fact_arguments) in facts {
        let scope = ClauseScope::for_data_record(machine_id, fact_arguments, record_id);
        lower_proof_fact(context, &scope, fact.clone(), &mut lowered)?;
    }
    Ok(lowered)
}

fn bind_value_parameters_to_record_fields(
    context: &SideTableContext<'_>,
    type_parameters: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    record: StructuralTypeId,
    scope: &mut ClauseScope<'_>,
) {
    let root_place = PlaceId::new(1).expect("self place id");
    let Some(record_row) = context.records.get(record) else {
        return;
    };
    let parameters = context.syntax.items.type_parameters(type_parameters);
    for (ordinal, parameter) in parameters.iter().enumerate() {
        if !matches!(
            parameter.kind,
            syntax_trees::item::TypeParameterKind::Value { .. }
        ) {
            continue;
        }
        let Some(erased_field) = record_row
            .erased
            .iter()
            .find(|field| field.value_parameter == Some(ordinal))
        else {
            continue;
        };
        let ValueType::Scalar(scalar, ..) = erased_field.value_type else {
            continue;
        };
        let path = vec![CanonicalStructuralPathSegment::Field(erased_field.id)];
        let term = match scalar {
            ScalarType::Integer(integer_type) => ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Current,
                root: root_place,
                path,
                scalar_type: integer_type,
            },
            ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version: ContentPlaceVersion::Current,
                root: root_place,
                path,
                width,
            },
            ScalarType::UnsizedBoolean | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => {
                continue;
            }
        };
        scope.const_bindings.push((
            Arc::from(parameter.name.as_str(context.syntax)),
            term,
            scalar,
        ));
    }
}

/// Publication has the closed type arguments of the domain instance, not
/// the syntax or specialization scope of any one use of that instance.
pub(in super::super) fn applied_record_predicate(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
    record: StructuralTypeId,
    carrier: ValueType,
    arguments: &[super::super::context::CanonicalGenericArg],
) -> Checked<Proposition> {
    use super::super::context::CanonicalGenericArg;
    use syntax_trees::item::TypeParameterKind;
    use syntax_trees::types::TypeReferenceNode;

    let parameters = context
        .syntax
        .items
        .type_parameters(definition.type_parameters);
    let index_refs = context
        .syntax
        .type_references
        .type_reference_handles(definition.index_arguments);
    let parameter_positions: Vec<usize> = if !index_refs.is_empty() {
        index_refs
            .iter()
            .enumerate()
            .map(|(ordinal, &index_ref)| {
                if let TypeReferenceNode::Named(name) =
                    context.syntax.type_references.type_reference(index_ref)
                    && let Some(found) = parameters.iter().position(|param| {
                        param.name.as_str(context.syntax) == name.as_str(context.syntax)
                    })
                {
                    found
                } else {
                    ordinal
                }
            })
            .collect()
    } else {
        (0..parameters.len()).collect()
    };
    if parameter_positions.len() != arguments.len() {
        return Err(super::super::access::unsupported(machine));
    }

    let mut raw_arguments = vec![0u32; parameters.len()];
    let mut canonical_const_bindings = Vec::new();
    for (&param_position, argument) in parameter_positions.iter().zip(arguments.iter()) {
        let Some(parameter) = parameters.get(param_position) else {
            return Err(super::super::access::unsupported(machine));
        };
        match (&parameter.kind, argument) {
            (TypeParameterKind::Value { .. }, CanonicalGenericArg::ValueIndex) => {
                raw_arguments[param_position] = 0;
            }
            (TypeParameterKind::Type, CanonicalGenericArg::Raw(raw)) => {
                raw_arguments[param_position] = *raw;
            }
            (
                TypeParameterKind::Const { type_reference },
                CanonicalGenericArg::ConstU64(const_value),
            ) => {
                let carrier_from_parameter = context
                    .type_reference_type(*type_reference)
                    .and_then(|ty| scalar_type_from_type_id(context, ty));
                let integer_type = match carrier_from_parameter {
                    Some(ScalarType::Integer(integer_type)) => integer_type,
                    _ => IntegerType::new(IntegerSign::Unsigned, 64)
                        .map_err(|_| super::super::access::unsupported(machine))?,
                };
                let value_big = if integer_type.sign() == IntegerSign::Signed {
                    bignum::BigInt::from(*const_value as i64)
                } else {
                    bignum::BigInt::from(*const_value)
                };
                let term = ScalarTerm::integer_literal(integer_type, value_big)
                    .map_err(|_| super::super::access::unsupported(machine))?;
                canonical_const_bindings.push((
                    Arc::from(parameter.name.as_str(context.syntax)),
                    term,
                    ScalarType::Integer(integer_type),
                ));
                raw_arguments[param_position] = 0;
            }
            (TypeParameterKind::Const { type_reference }, CanonicalGenericArg::ConstBool(flag)) => {
                let Some(boolean_type) = context
                    .type_reference_type(*type_reference)
                    .and_then(|ty| scalar_type_from_type_id(context, ty))
                    .filter(|scalar| scalar.is_boolean())
                else {
                    return Err(super::super::access::unsupported(machine));
                };
                canonical_const_bindings.push((
                    Arc::from(parameter.name.as_str(context.syntax)),
                    ScalarTerm::Boolean(*flag),
                    boolean_type,
                ));
                raw_arguments[param_position] = 0;
            }
            (TypeParameterKind::Const { .. }, CanonicalGenericArg::Raw(raw)) => {
                raw_arguments[param_position] = *raw;
            }
            _ => return Err(super::super::access::unsupported(machine)),
        }
    }

    let mut scope = ClauseScope::for_data_record(machine, &raw_arguments, record);
    bind_value_parameters_to_record_fields(context, definition.type_parameters, record, &mut scope);
    scope.const_bindings.extend(canonical_const_bindings);
    for binding in
        const_bindings_from_type_params(context, definition.type_parameters, &raw_arguments)
    {
        if !scope
            .const_bindings
            .iter()
            .any(|(name, _, _)| name == &binding.0)
        {
            scope.const_bindings.push(binding);
        }
    }
    scope.type_param_bindings =
        type_param_bindings_from_type_params(context, definition.type_parameters, &raw_arguments);
    let expected_type_parameters = parameters
        .iter()
        .filter(|param| matches!(param.kind, TypeParameterKind::Type))
        .count();
    let all_const_parameters_bound = parameters.iter().all(|param| {
        !matches!(param.kind, TypeParameterKind::Const { .. })
            || scope
                .const_bindings
                .iter()
                .any(|(name, _, _)| name.as_ref() == param.name.as_str(context.syntax))
    });
    if scope.type_param_bindings.len() != expected_type_parameters || !all_const_parameters_bound {
        return Err(super::super::access::unsupported(machine));
    }
    let mut clauses = Vec::new();
    lower_qualified_facts(context, &scope, definition, Some(carrier), &mut clauses)?;
    crate::canonical::conjunction(clauses, machine)
}

pub(in super::super) fn domain_predicate(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
    carrier: ValueType,
) -> Checked<Proposition> {
    domain_predicate_with_arguments(
        context,
        machine,
        definition,
        carrier,
        arena::HandleSpan::empty(),
        &[],
        None,
    )
}

pub(in super::super) fn domain_predicate_with_arguments(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
    carrier: ValueType,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    spec_type_arguments: &[u32],
    enclosing_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
) -> Checked<Proposition> {
    let mut base_scope = match carrier {
        ValueType::Scalar(scalar, _) => {
            let mut bindings = Vec::new();
            if let Some(binding) = domain_width_const_binding(context, definition, scalar) {
                bindings.push(binding);
            }
            ClauseScope::for_domain_entry(machine, spec_type_arguments, scalar, bindings)
        }
        ValueType::Record(record, ..) => {
            let mut scope = ClauseScope::for_data_record(machine, spec_type_arguments, record);
            bind_value_parameters_to_record_fields(
                context,
                definition.type_parameters,
                record,
                &mut scope,
            );
            scope
        }
    };
    if let Some(type_params) = enclosing_type_parameters {
        base_scope
            .const_bindings
            .extend(const_bindings_from_type_params(
                context,
                type_params,
                spec_type_arguments,
            ));
        base_scope
            .type_param_bindings
            .extend(type_param_bindings_from_type_params(
                context,
                type_params,
                spec_type_arguments,
            ));
    }
    let clauses = match carrier {
        ValueType::Scalar(scalar, _) => {
            let mut bindings = Vec::new();
            if let Some(binding) = domain_width_const_binding(context, definition, scalar) {
                bindings.push(binding);
            }
            let mut scope =
                ClauseScope::for_domain_entry(machine, spec_type_arguments, scalar, bindings);
            bind_domain_carrier_type_param(context, definition, scalar, &mut scope);
            if !arguments.is_empty() {
                bind_domain_constraint_arguments(
                    context,
                    &base_scope,
                    definition,
                    arguments,
                    &mut scope,
                );
            }
            let mut clauses = Vec::new();
            lower_qualified_facts(context, &scope, definition, Some(carrier), &mut clauses)?;
            clauses
        }
        ValueType::Record(record, ..) => {
            let mut scope = ClauseScope::for_data_record(machine, spec_type_arguments, record);
            if let Some(StorageShape::Reference { referent, .. }) =
                context.records.get(record).map(|row| &row.shape)
                && let Some((_, path, subject)) = &mut scope.self_structural
            {
                path.push(CanonicalStructuralPathSegment::Referent);
                *subject = *referent;
            }
            if !arguments.is_empty() {
                bind_domain_constraint_arguments(
                    context,
                    &base_scope,
                    definition,
                    arguments,
                    &mut scope,
                );
            }
            let mut clauses = Vec::new();
            if !expand_alias_predicates(
                context,
                &scope,
                definition,
                arguments,
                &base_scope,
                Some(carrier),
                &mut clauses,
            )? {
                lower_qualified_facts(context, &scope, definition, Some(carrier), &mut clauses)?;
            }
            clauses
        }
    };
    crate::canonical::conjunction(clauses, machine)
}

/// Lowers `data Name requires ...` standing invariants into `RecordType.requires`.
/// In a kernel family law the first values are exactly the integer indices.
/// Payload references in an induction step project the matched case of self.
pub(in super::super) fn indexed_clauses(
    context: &SideTableContext<'_>,
    machine: MachineId,
    indices: &[crate::read::families::FamilyValue],
    case: Option<&crate::read::families::FamilyCase>,
    data: Option<(StructuralTypeId, &DataDefinition)>,
    operation: Option<(&Machine, &State)>,
) -> Checked<Vec<Proposition>> {
    let mut scope = ClauseScope::for_data_record(
        machine,
        &[],
        data.map_or_else(
            || StructuralTypeId::new(1).expect("one"),
            |(record, _)| record,
        ),
    );
    if data.is_none() {
        scope.self_structural = None;
    }
    let invalid = || Unserved::Contract("unsupported indexed clause").at_machine(machine);
    for (position, index) in indices.iter().enumerate() {
        let ty = ScalarType::Integer(index.integer().ok_or_else(invalid)?);
        let value = ValueId::new(position as u64 + 1).ok_or_else(invalid)?;
        scope
            .const_bindings
            .push((Arc::clone(&index.name), ScalarTerm::value(value, ty), ty));
    }
    if let Some(case) = case {
        for field in &case.payload {
            let ty = ScalarType::Integer(field.integer().ok_or_else(invalid)?);
            let path = vec![
                CanonicalStructuralPathSegment::Case(case.case),
                CanonicalStructuralPathSegment::Field(field.field.ok_or_else(invalid)?),
            ];
            scope.const_bindings.push((
                Arc::clone(&field.name),
                scalar_field_term(
                    ContentPlaceVersion::Current,
                    PlaceId::new(1).expect("self"),
                    path,
                    ty,
                ),
                ty,
            ));
        }
    }
    let mut result = Vec::new();
    if let Some((_, definition)) = data {
        scope.self_data_definition = Some(definition);
        for fact in context.syntax.items.proof_facts(definition.requires_facts) {
            lower_proof_fact(context, &scope, fact.clone(), &mut result)?;
        }
    }
    if let Some((decl, state)) = operation {
        for contract in context
            .syntax
            .items
            .capability_contracts(decl.contracts)
            .iter()
            .chain(context.syntax.items.capability_contracts(state.contracts))
        {
            if matches!(contract.kind, CapabilityContractKind::Requires) {
                for fact in context.syntax.items.proof_facts(contract.facts) {
                    lower_proof_fact(context, &scope, fact.clone(), &mut result)?;
                }
            } else if case.is_some() {
                return Err(invalid());
            }
        }
    }
    Ok(result)
}

/// Lowers `requires` clauses of a generic machine over its rigid `const` width
/// parameters (ignoring clauses that reference runtime parameters, since runtime
/// inputs cannot prove their own width positive).
pub(crate) fn lower_generic_width_requires(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    width_param_names: &[String],
    signature: &Signature,
    requires_facts: &[ProofFact],
) -> Vec<Proposition> {
    let formal_values = signature.formal_values();
    let formal_count = width_param_names.len();
    let scope = ClauseScope {
        machine_id,
        spec_type_args: &[],
        formals: (0..formal_count)
            .map(|position| ClauseFormal {
                name: Some(Arc::from(width_param_names[position].as_str())),
                value_type: signature.parameters[position],
                domain: None,
                value: formal_values[position],
                place: None,
                is_borrowed: false,
            })
            .collect(),
        result_value: None,
        result_policy: None,
        result_place: None,
        self_structural: None,
        self_data_definition: None,
        self_scalar: None,
        const_bindings: Vec::new(),
        composite_const_bindings: Vec::new(),
        type_param_bindings: Vec::new(),
        relation_bindings: Vec::new(),
        active_case: None,
        place_version: ContentPlaceVersion::Entry,
        conformance: None,
        is_state_signature: false,
        is_boundary_ensures: false,
        arg_substitutions: Vec::new(),
        parent_substitutions: SubstitutionFrames::default(),
        pattern_place_bindings: Vec::new(),
        inline_depth: 0,
        layout_queries: Vec::new(),
        premises: Vec::new(),
        at_completion: false,
        collects_clause_calls: false,
    };

    fn collect_conjuncts(
        syntax: &syntax_trees::SyntaxTrees,
        expr: syntax_trees::expression::ExpressionHandle,
        out: &mut Vec<ProofFact>,
    ) {
        if let syntax_trees::expression::ExpressionNode::Binary(binary) =
            syntax.expressions.expression(expr)
            && binary.operator == syntax_trees::expression::BinaryOperator::And
        {
            collect_conjuncts(syntax, binary.left, out);
            collect_conjuncts(syntax, binary.right, out);
            return;
        }
        out.push(ProofFact::Expression(expr));
    }

    let mut facts = Vec::new();
    for fact in requires_facts {
        match fact {
            ProofFact::Expression(expr) => collect_conjuncts(context.syntax, *expr, &mut facts),
            other => facts.push(other.clone()),
        }
    }

    let mut lowered = Vec::new();
    for fact in facts {
        let mut clause_out = Vec::new();
        if lower_proof_fact(context, &scope, fact, &mut clause_out).is_ok() {
            lowered.extend(clause_out);
        }
    }
    lowered
}

pub(crate) fn lower_open_generic_layout_requires(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    formal_names: &[String],
    signature: &Signature,
    requires_facts: &[ProofFact],
    layout_slots: &[(
        symbol_resolved_trees::side_table::SymbolId,
        terminal_psi::LayoutMeasurement,
        semantic_vocabulary::ValueId,
    )],
) -> Vec<Proposition> {
    use language_core::data_layout_queries::DataLayoutQueryKind;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarTerm, ScalarType};
    use symbol_resolved_trees::side_table::CallRouteKind;
    use syntax_trees::expression::ExpressionNode;
    use terminal_psi::LayoutMeasurement;

    let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let u64_scalar = ScalarType::Integer(u64_int);
    let formal_values = signature.formal_values();
    let formal_count = formal_names.len();
    let mut scope = ClauseScope {
        machine_id,
        spec_type_args: &[],
        formals: (0..formal_count)
            .map(|position| ClauseFormal {
                name: Some(Arc::from(formal_names[position].as_str())),
                value_type: signature.parameters[position],
                domain: None,
                value: formal_values[position],
                place: None,
                is_borrowed: false,
            })
            .collect(),
        result_value: None,
        result_policy: None,
        result_place: None,
        self_structural: None,
        self_data_definition: None,
        self_scalar: None,
        const_bindings: Vec::new(),
        composite_const_bindings: Vec::new(),
        type_param_bindings: Vec::new(),
        relation_bindings: Vec::new(),
        active_case: None,
        place_version: ContentPlaceVersion::Entry,
        conformance: None,
        is_state_signature: false,
        is_boundary_ensures: false,
        arg_substitutions: Vec::new(),
        parent_substitutions: SubstitutionFrames::default(),
        pattern_place_bindings: Vec::new(),
        inline_depth: 0,
        layout_queries: Vec::new(),
        premises: Vec::new(),
        at_completion: false,
        collects_clause_calls: false,
    };

    fn bind_open_layout_queries(
        context: &SideTableContext<'_>,
        expr: syntax_trees::expression::ExpressionHandle,
        u64_scalar: ScalarType,
        layout_slots: &[(
            symbol_resolved_trees::side_table::SymbolId,
            LayoutMeasurement,
            semantic_vocabulary::ValueId,
        )],
        out: &mut Vec<(syntax_trees::expression::ExpressionHandle, ScalarTerm)>,
    ) {
        if !expr.is_valid() {
            return;
        }
        let syntax = context.syntax;
        match syntax.expressions.expression(expr) {
            ExpressionNode::Call(call) => {
                if let Some(CallRouteKind::DataLayout(query)) = context
                    .resolved
                    .call_route_for_expression(context.dense_index, expr)
                    .map(|route| route.kind)
                {
                    let measurement = match query {
                        DataLayoutQueryKind::Size => LayoutMeasurement::Size,
                        DataLayoutQueryKind::Alignment => LayoutMeasurement::Alignment,
                    };
                    let args = if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(app),
                            ..
                        } = syntax.expressions.expression(call.callee)
                    {
                        &app.arguments[..]
                    } else {
                        &call.machine_arguments[..]
                    };
                    if let [operand] = args
                        && operand.application.is_none()
                    {
                        let sym = if operand.type_reference.is_valid() {
                            context
                                .resolved
                                .type_symbol(context.dense_index, operand.type_reference)
                        } else {
                            context
                                .resolved
                                .static_argument_symbol(context.dense_index, operand)
                        };
                        if let Some(sym) = sym
                            && let Some(&(_, _, val_id)) =
                                layout_slots
                                    .iter()
                                    .find(|&&(slot_symbol, slot_measurement, _)| {
                                        slot_symbol == sym && slot_measurement == measurement
                                    })
                            && !out.iter().any(|&(expr_handle, _)| expr_handle == expr)
                        {
                            out.push((expr, ScalarTerm::value(val_id, u64_scalar)));
                        }
                    }
                }
                for &arg in syntax.expressions.expression_handles(call.arguments) {
                    bind_open_layout_queries(context, arg, u64_scalar, layout_slots, out);
                }
            }
            ExpressionNode::Binary(binary) => {
                bind_open_layout_queries(context, binary.left, u64_scalar, layout_slots, out);
                bind_open_layout_queries(context, binary.right, u64_scalar, layout_slots, out);
            }
            ExpressionNode::Unary(unary) => {
                bind_open_layout_queries(context, unary.operand, u64_scalar, layout_slots, out);
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = context.syntax.expressions.cast(*cast_handle);
                bind_open_layout_queries(context, cast.value, u64_scalar, layout_slots, out);
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }

    fn collect_conjuncts(
        syntax: &syntax_trees::SyntaxTrees,
        expr: syntax_trees::expression::ExpressionHandle,
        out: &mut Vec<ProofFact>,
    ) {
        if let syntax_trees::expression::ExpressionNode::Binary(binary) =
            syntax.expressions.expression(expr)
            && binary.operator == syntax_trees::expression::BinaryOperator::And
        {
            collect_conjuncts(syntax, binary.left, out);
            collect_conjuncts(syntax, binary.right, out);
            return;
        }
        out.push(ProofFact::Expression(expr));
    }

    let mut lowered = Vec::new();
    for &(_, measurement, val_id) in layout_slots {
        if measurement == LayoutMeasurement::Alignment {
            lowered.push(Proposition::LessOrEqual(
                ScalarTerm::Integer {
                    value: semantic_vocabulary::IntegerValue::Unsigned(1),
                    scalar_type: u64_int,
                },
                ScalarTerm::value(val_id, u64_scalar),
            ));
        }
    }

    let mut facts = Vec::new();
    for fact in requires_facts {
        match fact {
            ProofFact::Expression(expr) => {
                bind_open_layout_queries(
                    context,
                    *expr,
                    u64_scalar,
                    layout_slots,
                    &mut scope.layout_queries,
                );
                collect_conjuncts(context.syntax, *expr, &mut facts);
            }
            other => facts.push(other.clone()),
        }
    }
    for fact in facts {
        let mut clause_out = Vec::new();
        if lower_proof_fact(context, &scope, fact, &mut clause_out).is_ok() {
            lowered.extend(clause_out);
        }
    }
    lowered
}

pub(crate) fn lower_data_requires(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    record_id: StructuralTypeId,
    definition: &DataDefinition,
    spec_type_arguments: &[u32],
) -> Checked<Vec<Proposition>> {
    if !definition.type_parameters.is_empty() && spec_type_arguments.is_empty() {
        return Ok(Vec::new());
    }
    let facts: Vec<ProofFact> = context
        .syntax
        .items
        .proof_facts(definition.requires_facts)
        .to_vec();
    let mut scope = ClauseScope::for_data_record(machine_id, spec_type_arguments, record_id);
    scope.self_data_definition = Some(definition);
    scope.const_bindings.extend(const_bindings_from_type_params(
        context,
        definition.type_parameters,
        spec_type_arguments,
    ));
    scope
        .type_param_bindings
        .extend(type_param_bindings_from_type_params(
            context,
            definition.type_parameters,
            spec_type_arguments,
        ));
    let mut lowered: Vec<(Proposition, Option<usize>)> = Vec::new();
    for (fact_index, fact) in facts.into_iter().enumerate() {
        match fact {
            ProofFact::Expression(expression_handle) => {
                let mut contract_context = super::ContractContext::Mutable(context);
                super::collect_contract_layout_queries(
                    &mut contract_context,
                    machine_id,
                    spec_type_arguments,
                    &scope.type_param_bindings,
                    expression_handle,
                    &mut scope.layout_queries,
                )?;
                lowered.push((
                    lower_proposition(context, &scope, expression_handle)?,
                    Some(fact_index),
                ));
            }
            ProofFact::Membership(membership) => {
                let mut membership_clauses = Vec::new();
                lower_membership_fact_into(context, &scope, membership, &mut membership_clauses)?;
                lowered.extend(
                    membership_clauses
                        .into_iter()
                        .map(|clause| (clause, Some(fact_index))),
                );
            }
        }
    }
    let mut field_clauses = Vec::new();
    lower_data_field_domain_constraints(
        context,
        &scope,
        machine_id,
        record_id,
        definition,
        &mut field_clauses,
    )?;
    lowered.extend(field_clauses.into_iter().map(|clause| (clause, None)));
    if lowered.is_empty() {
        Ok(Vec::new())
    } else {
        let canonical = crate::canonical::associated_clauses(
            lowered,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?;
        let (clauses, origins): (Vec<_>, Vec<_>) = canonical.into_iter().unzip();
        if origins
            .iter()
            .enumerate()
            .any(|(position, origin)| origin.is_some_and(|authored| authored != position))
        {
            if let Some((_, existing)) = context
                .data_type_requires_origins
                .iter_mut()
                .find(|(id, _)| *id == record_id)
            {
                *existing = origins;
            } else {
                context
                    .data_type_requires_origins
                    .push((record_id, origins));
            }
        }
        Ok(clauses)
    }
}

pub(super) fn lower_data_field_domain_constraints(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    machine_id: MachineId,
    record_id: StructuralTypeId,
    definition: &DataDefinition,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let Some(record) = context.records.get(record_id) else {
        return Ok(());
    };
    let mut data_scope = scope.clone();
    bind_value_parameters_to_record_fields(
        context,
        definition.type_parameters,
        record_id,
        &mut data_scope,
    );
    let scope = &data_scope;
    let root_place = PlaceId::new(1).expect("self place id");
    let members = context.syntax.items.data_members(definition.members);
    match &record.shape {
        StorageShape::Record(record_fields) => {
            for member in members {
                let syntax_trees::item::DataMember::Field(field) = member else {
                    continue;
                };
                let field_name = field.name.as_str(context.syntax);
                let Some(record_field) = record_fields
                    .iter()
                    .find(|candidate| candidate.identity.as_ref() == field_name)
                else {
                    continue;
                };
                let path = vec![CanonicalStructuralPathSegment::Field(record_field.id)];
                expand_type_ref_domain_constraints(
                    context,
                    scope,
                    root_place,
                    &path,
                    record_field.value_type,
                    field.type_reference,
                    out,
                )?;
                lower_nested_field_value_indices(
                    context,
                    scope,
                    NestedFieldContext {
                        root_place,
                        field_path: &path,
                        sibling_fields: record_fields,
                        sibling_erased: &record.erased,
                        sibling_case: None,
                        field_value_type: record_field.value_type,
                        field_type_ref: field.type_reference,
                    },
                    out,
                )?;
            }
        }
        StorageShape::Sum(cases) => {
            let mut case_ordinal = 0usize;
            for member in members {
                let syntax_trees::item::DataMember::Variant(variant) = member else {
                    continue;
                };
                let Some(case_type) = cases.get(case_ordinal) else {
                    break;
                };
                let current_case_ordinal = case_ordinal;
                case_ordinal += 1;
                let mut owed = Vec::new();
                for payload_field in context.syntax.items.data_payload_fields(variant.payload) {
                    let payload_name = payload_field.name.as_str(context.syntax);
                    let Some(record_field) = case_type
                        .fields
                        .iter()
                        .find(|candidate| candidate.identity.as_ref() == payload_name)
                    else {
                        continue;
                    };
                    let path = vec![
                        CanonicalStructuralPathSegment::Case(case_type.id),
                        CanonicalStructuralPathSegment::Field(record_field.id),
                    ];
                    expand_type_ref_domain_constraints(
                        context,
                        scope,
                        root_place,
                        &path,
                        record_field.value_type,
                        payload_field.type_reference,
                        &mut owed,
                    )?;
                    lower_nested_field_value_indices(
                        context,
                        scope,
                        NestedFieldContext {
                            root_place,
                            field_path: &path,
                            sibling_fields: &case_type.fields,
                            sibling_erased: &record.erased,
                            sibling_case: Some((current_case_ordinal, case_type.id)),
                            field_value_type: record_field.value_type,
                            field_type_ref: payload_field.type_reference,
                        },
                        &mut owed,
                    )?;
                }
                if owed.is_empty() {
                    continue;
                }
                // Guard each variant's field invariants with a disjunction over all cases:
                // `(in_case(this) && owed) || in_case(other_1) || ...` so payload constraints
                // only apply when this variant is the active tag.
                let in_case = |case_id| Proposition::StructuralCaseMembership {
                    subject: semantic_vocabulary::StructuralCaseSubject::new(
                        root_place,
                        Vec::new(),
                    ),
                    case: case_id,
                };
                owed.push(in_case(case_type.id));
                let mut disjuncts = Vec::with_capacity(cases.len());
                disjuncts.push(crate::canonical::conjunction(owed, machine_id)?);
                for (other_ordinal, other_case) in cases.iter().enumerate() {
                    if other_ordinal != current_case_ordinal {
                        disjuncts.push(in_case(other_case.id));
                    }
                }
                out.push(if disjuncts.len() == 1 {
                    disjuncts.remove(0)
                } else {
                    Proposition::Disjunction(crate::canonical::clauses(
                        disjuncts,
                        crate::canonical::Repeated::Refuse,
                        machine_id,
                    )?)
                });
            }
        }
        StorageShape::Opaque
        | StorageShape::BorrowingOpaque { .. }
        | StorageShape::ByteSequence(_)
        | StorageShape::Reference { .. }
        | StorageShape::ElementView { .. }
        | StorageShape::FixedArray { .. }
        | StorageShape::AtomicCell(..)
        | StorageShape::PrimitiveScalar { .. } => {}
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct NestedFieldContext<'a> {
    root_place: PlaceId,
    field_path: &'a [CanonicalStructuralPathSegment],
    sibling_fields: &'a [crate::body::RecordField],
    sibling_erased: &'a [crate::body::ErasedField],
    sibling_case: Option<(usize, semantic_vocabulary::StructuralCaseId)>,
    field_value_type: ValueType,
    field_type_ref: syntax_trees::types::TypeReferenceHandle,
}

fn lower_nested_field_value_indices(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    field: NestedFieldContext<'_>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let NestedFieldContext {
        root_place,
        field_path,
        sibling_fields,
        sibling_erased,
        sibling_case,
        field_value_type,
        field_type_ref,
    } = field;
    use syntax_trees::types::TypeReferenceNode;
    let ValueType::Record(inner_record_id, ..) = field_value_type else {
        return Ok(());
    };
    let Some(inner_record) = context.records.get(inner_record_id) else {
        return Ok(());
    };
    if !inner_record
        .erased
        .iter()
        .any(|erased_field| erased_field.value_parameter.is_some())
    {
        return Ok(());
    }
    let syntax = context.syntax;
    let mut unwrapped_ref = field_type_ref;
    while unwrapped_ref.is_valid() {
        match syntax.type_references.type_reference(unwrapped_ref) {
            TypeReferenceNode::Constrained { base_type, .. } => unwrapped_ref = *base_type,
            TypeReferenceNode::Reference { referee, .. } => unwrapped_ref = *referee,
            _ => break,
        }
    }
    if !unwrapped_ref.is_valid() {
        return Ok(());
    }
    if context
        .type_reference_type(unwrapped_ref)
        .and_then(|ty| context.typed.type_pool.row(ty))
        .is_some_and(|row| row.kind == typed_trees::TypeKind::GenericParam)
    {
        return Ok(());
    }
    let invalid = || {
        Unserved::Contract("unresolved value index on record field").at_machine(scope.machine_id)
    };
    let sibling_term = |sibling_name: &str, expected_scalar: ScalarType| -> Option<ScalarTerm> {
        let (sibling_id, sibling_value_type) = sibling_fields
            .iter()
            .find(|candidate| candidate.identity.as_ref() == sibling_name)
            .map(|candidate| (candidate.id, candidate.value_type))
            .or_else(|| {
                sibling_erased
                    .iter()
                    .find(|candidate| {
                        candidate.case == sibling_case.map(|(ordinal, _)| ordinal)
                            && candidate.value_parameter.is_none()
                            && candidate.identity.as_ref() == sibling_name
                    })
                    .map(|candidate| (candidate.id, candidate.value_type))
            })?;
        let ValueType::Scalar(sibling_scalar, ..) = sibling_value_type else {
            return None;
        };
        if sibling_scalar != expected_scalar {
            return None;
        }
        let mut sibling_path = Vec::with_capacity(2);
        if let Some((_, case_id)) = sibling_case {
            sibling_path.push(CanonicalStructuralPathSegment::Case(case_id));
        }
        sibling_path.push(CanonicalStructuralPathSegment::Field(sibling_id));
        match sibling_scalar {
            ScalarType::Integer(integer_type) => Some(ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Current,
                root: root_place,
                path: sibling_path,
                scalar_type: integer_type,
            }),
            ScalarType::BooleanBits(width) => Some(ScalarTerm::BooleanField {
                version: ContentPlaceVersion::Current,
                root: root_place,
                path: sibling_path,
                width,
            }),
            _ => None,
        }
    };
    let resolve_named = |spelling: &str, scalar: ScalarType| -> Checked<ScalarTerm> {
        if let Some(term) = sibling_term(spelling, scalar) {
            return Ok(term);
        }
        if let Some((_, bound_term, bound_scalar)) = scope
            .const_bindings
            .iter()
            .find(|(bound, _, _)| bound.as_ref() == spelling)
            && *bound_scalar == scalar
        {
            return Ok(bound_term.clone());
        }
        Err(invalid())
    };
    for erased_field in inner_record
        .erased
        .iter()
        .filter(|candidate| candidate.value_parameter.is_some())
    {
        let position = erased_field.value_parameter.ok_or_else(invalid)?;
        let ValueType::Scalar(scalar, ..) = erased_field.value_type else {
            return Err(invalid());
        };
        let expected = match syntax.type_references.type_reference(unwrapped_ref) {
            TypeReferenceNode::Generic { arguments, .. } => {
                let argument = *syntax
                    .type_references
                    .type_reference_handles(*arguments)
                    .get(position)
                    .ok_or_else(invalid)?;
                match syntax.type_references.type_reference(argument) {
                    TypeReferenceNode::Named(name) => resolve_named(name.as_str(syntax), scalar)?,
                    TypeReferenceNode::ConstExpression(handle) => {
                        lower_scalar_term(context, scope, *handle, Some(scalar))?.0
                    }
                    _ => return Err(invalid()),
                }
            }
            TypeReferenceNode::StaticSelection(selection)
            | TypeReferenceNode::ConstructorCarrier(selection) => {
                let mut static_arguments = Vec::new();
                if let Some(app) = &selection.application {
                    static_arguments.extend(app.arguments.iter());
                    if app.member.is_valid()
                        && let Some(member) = syntax.expressions.static_member(app.member)
                        && let Some(member_app) = &member.application
                    {
                        static_arguments.extend(member_app.arguments.iter());
                    }
                }
                let static_argument = *static_arguments.get(position).ok_or_else(invalid)?;
                if let Some(const_lit) = &static_argument.const_literal
                    && let Some(literal_value) = const_lit.value_u64()
                {
                    let ScalarType::Integer(integer_type) = scalar else {
                        return Err(invalid());
                    };
                    ScalarTerm::integer_literal(integer_type, bignum::BigInt::from(literal_value))
                        .map_err(|_| invalid())?
                } else if static_argument.type_reference.is_valid() {
                    match syntax
                        .type_references
                        .type_reference(static_argument.type_reference)
                    {
                        TypeReferenceNode::ConstExpression(handle) => {
                            lower_scalar_term(context, scope, *handle, Some(scalar))?.0
                        }
                        TypeReferenceNode::Named(name) => {
                            resolve_named(name.as_str(syntax), scalar)?
                        }
                        _ => return Err(invalid()),
                    }
                } else if let Some(name) = static_argument.path.last() {
                    resolve_named(name.as_str(syntax), scalar)?
                } else {
                    return Err(invalid());
                }
            }
            _ => return Err(invalid()),
        };
        let mut actual_path = field_path.to_vec();
        actual_path.push(CanonicalStructuralPathSegment::Field(erased_field.id));
        let actual = match scalar {
            ScalarType::Integer(integer_type) => ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Current,
                root: root_place,
                path: actual_path,
                scalar_type: integer_type,
            },
            ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version: ContentPlaceVersion::Current,
                root: root_place,
                path: actual_path,
                width,
            },
            _ => return Err(invalid()),
        };
        out.push(crate::canonical::equal(actual, expected, scope.machine_id)?);
    }
    Ok(())
}

fn expand_alias_predicates(
    context: &SideTableContext<'_>,
    base_scope: &ClauseScope<'_>,
    definition: &DomainDefinition,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    subject: &ClauseScope<'_>,
    qualified: Option<ValueType>,
    out: &mut Vec<Proposition>,
) -> Checked<bool> {
    let Some(alias) = &definition.alias else {
        return Ok(false);
    };
    let mut expanded = false;
    for constituent in &alias.constituents {
        let path = context.syntax.items.identifier_path_members(*constituent);
        let name = path
            .iter()
            .map(|segment| segment.as_str(context.syntax))
            .collect::<Vec<_>>()
            .join("::");
        let target = context
            .domain_for_type(&name, context.type_reference_type(definition.target_type))
            .filter(|target| target.alias.is_none())
            .ok_or_else(|| {
                Unserved::Contract("unresolved domain alias constituent")
                    .at_machine(base_scope.machine_id)
            })?;
        if !target.facts.is_empty() {
            let mut bound = subject.clone();
            bind_domain_constraint_arguments(context, base_scope, target, arguments, &mut bound);
            lower_qualified_facts(context, &bound, target, qualified, out)?;
            expanded = true;
        }
    }
    Ok(expanded)
}

pub(super) fn expand_type_ref_domain_constraints(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    root_place: PlaceId,
    path: &[CanonicalStructuralPathSegment],
    value_type: ValueType,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    if !type_reference.is_valid() {
        return Ok(());
    }
    if let syntax_trees::types::TypeReferenceNode::Reference { referee, .. } = context
        .syntax
        .type_references
        .type_reference(type_reference)
        && let ValueType::Record(descriptor, qualification, regions) = value_type
        && let Some(StorageShape::Reference { referent, .. }) =
            context.records.get(descriptor).map(|row| &row.shape)
    {
        let mut projected = path.to_vec();
        projected.push(CanonicalStructuralPathSegment::Referent);
        let backing = match context.records.get(*referent).map(|row| &row.shape) {
            Some(StorageShape::PrimitiveScalar { scalar_type, .. }) => {
                ValueType::Scalar(*scalar_type, qualification)
            }
            _ => ValueType::Record(*referent, qualification, regions),
        };
        return expand_type_ref_domain_constraints(
            context, scope, root_place, &projected, backing, *referee, out,
        );
    }
    let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } = context
        .syntax
        .type_references
        .type_reference(type_reference)
    else {
        return Ok(());
    };
    for ordinal in 0..context
        .syntax
        .type_references
        .constraints(*constraints)
        .len()
    {
        let Some(domain_def) = context.constraint_definition(type_reference, ordinal) else {
            continue;
        };
        if domain_def.facts.is_empty() && domain_def.alias.is_none() {
            continue;
        }
        let mut domain_scope = match value_type {
            ValueType::Scalar(scalar_type, _) => {
                let term = scalar_field_term(
                    ContentPlaceVersion::Current,
                    root_place,
                    path.to_vec(),
                    scalar_type,
                );
                scope.with_self_scalar(term, scalar_type)
            }
            ValueType::Record(child_record_id, _, _) => {
                scope.with_self_structural(root_place, path.to_vec(), child_record_id)
            }
        };
        let constraint = &context.syntax.type_references.constraints(*constraints)[ordinal];
        if expand_alias_predicates(
            context,
            scope,
            domain_def,
            constraint.arguments,
            &domain_scope,
            Some(value_type),
            out,
        )? {
            continue;
        }
        bind_domain_constraint_arguments(
            context,
            scope,
            domain_def,
            constraint.arguments,
            &mut domain_scope,
        );
        lower_qualified_facts(context, &domain_scope, domain_def, Some(value_type), out)?;
    }
    Ok(())
}

pub(super) fn resolve_membership_domain<'a>(
    context: &'a SideTableContext<'a>,
    domain_members: &[Identifier],
    subject: ExpressionHandle,
    expression_handle: Option<ExpressionHandle>,
) -> Option<&'a syntax_trees::item::DomainDefinition> {
    let resolved_symbol = domain_members
        .last()
        .and_then(|member| context.proof_symbol(member.source_span()))
        .or_else(|| {
            expression_handle.and_then(|handle| {
                context
                    .resolved
                    .expression_symbol(context.dense_index, handle)
            })
        });
    if let Some(symbol) = resolved_symbol
        && let Some(item_handle) = context.item_for_symbol(symbol.raw())
        && let Item::Domain(domain_def) = context.syntax.items.item(item_handle)
    {
        return Some(domain_def);
    }
    let full_name = domain_members
        .iter()
        .map(|ident| ident.as_str(context.syntax))
        .collect::<Vec<_>>()
        .join("::");
    if let Some(domain_def) = context.domain_for_subject(&full_name, subject) {
        return Some(domain_def);
    }
    if domain_members.len() >= 2 {
        let first = domain_members[0].as_str(context.syntax);
        if first.starts_with('|') && first.ends_with('|') {
            let unqualified = domain_members[1..]
                .iter()
                .map(|ident| ident.as_str(context.syntax))
                .collect::<Vec<_>>()
                .join("::");
            if let Some(domain_def) = context.domain_for_subject(&unqualified, subject) {
                return Some(domain_def);
            }
        }
    }
    None
}

/// A routed membership promises a fact about the value itself. Keep it
/// separate from the carrier predicates which Stage 06 must also prove.
pub(super) fn lower_signature_fact(
    context: &mut super::ContractContext<'_, '_>,
    scope: &ClauseScope<'_>,
    fact: ProofFact,
    signature: &mut Signature,
    ensures: bool,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    use crate::body::{RuntimeMembership, RuntimeMembershipSubject};
    if ensures
        && let ProofFact::Expression(handle) = fact
        && let Some(equation) = content::equation(context, scope, handle)?
    {
        // The implementation may restate an inherited law at another span.
        // Its source location is diagnostic metadata, not part of the proof.
        if !signature.content_ensures.iter().any(|prior| {
            prior.algebra == equation.algebra
                && prior.left == equation.left
                && prior.right == equation.right
        }) {
            let mut items = signature.content_ensures.to_vec();
            items.push(equation);
            signature.content_ensures = std::sync::Arc::from(items);
        }
        return Ok(());
    }
    let (value, members, arguments, expr_handle) = match fact {
        ProofFact::Membership(membership) => (
            membership.value,
            context
                .syntax
                .items
                .identifier_path_members(membership.domain),
            membership.domain_arguments,
            None,
        ),
        ProofFact::Expression(handle) => match context.syntax.expressions.expression(handle) {
            ExpressionNode::Membership(membership_handle) => {
                let membership = context.syntax.expressions.membership(*membership_handle);
                (
                    membership.value,
                    context
                        .syntax
                        .expressions
                        .identifier_path_members(membership.domain),
                    membership.domain_arguments,
                    Some(handle),
                )
            }
            _ => return lower_proof_fact(context, scope, fact, out),
        },
    };
    let Some(definition_handle) = resolve_membership_domain(context, members, value, expr_handle)
        .filter(|definition| super::super::access::needs_routed_membership(context, definition))
        .and_then(|definition| super::super::access::domain_symbol(context, definition))
        .and_then(|symbol| context.item_for_symbol(symbol))
    else {
        return lower_proof_fact(context, scope, fact, out);
    };
    let syntax = context.syntax;
    let syntax_trees::item::Item::Domain(definition) = syntax.items.item(definition_handle) else {
        return Err(super::super::access::unsupported(scope.machine_id));
    };
    let domain = if !arguments.is_empty() {
        let Some(mutable_context) = context.as_mut_or_defer() else {
            return Ok(());
        };
        super::super::access::instance_with_arguments(
            mutable_context,
            definition,
            scope.machine_id,
            arguments,
            scope.spec_type_args,
        )?
    } else {
        super::super::access::instance(context, definition, scope.machine_id)?
    };
    let subject =
        if let Some((root, path, carrier)) = resolve_structural_place(context, scope, value) {
            RuntimeMembershipSubject::Structural {
                root,
                path: std::sync::Arc::from(path),
                carrier,
                version: scope.place_version,
            }
        } else {
            RuntimeMembershipSubject::Scalar(lower_scalar_term(context, scope, value, None)?.0)
        };
    // Like read/clauses/predicates, require an identifiable result or formal.
    // A computed scalar has no persistent storage to which a grant could attach.
    let identified = match &subject {
        RuntimeMembershipSubject::Scalar(ScalarTerm::Value { id, .. }) => {
            scope.formals.iter().any(|formal| formal.value == Some(*id))
                || scope.result_value.is_some_and(|(result, _)| result == *id)
        }
        RuntimeMembershipSubject::Structural { root, .. }
        | RuntimeMembershipSubject::Scalar(
            ScalarTerm::BooleanField { root, .. }
            | ScalarTerm::IntegerField { root, .. }
            | ScalarTerm::IeeeFloatField { root, .. },
        ) => {
            scope
                .formals
                .iter()
                .any(|formal| formal.place == Some(*root))
                || scope
                    .result_place
                    .is_some_and(|(result, _)| result == *root)
        }
        _ => false,
    };
    if !identified {
        return Err(super::super::access::unsupported(scope.machine_id));
    }
    let membership = RuntimeMembership { domain, subject };
    let target = if ensures {
        &mut signature.membership_ensures
    } else if definition.classification
        == Some(language_core::DomainClassification::ProgressProfile)
    {
        &mut signature.termination_premises
    } else {
        &mut signature.membership_requires
    };
    if !target.contains(&membership) {
        let mut items = target.to_vec();
        items.push(membership);
        *target = std::sync::Arc::from(items);
    }
    expand_carrier_predicates(context, scope, value, definition, out)
}

pub(super) fn lower_proof_fact(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    fact: ProofFact,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    match fact {
        ProofFact::Expression(expr_handle) => {
            lower_proposition_into(context, scope, expr_handle, out)
        }
        ProofFact::Membership(membership) => {
            lower_membership_fact_into(context, scope, membership, out)
        }
    }
}

pub(super) fn lower_membership_fact_into(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    membership: ProofMembershipFact,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let items_members = context
        .syntax
        .items
        .identifier_path_members(membership.domain);
    let domain_members = if !items_members.is_empty() {
        items_members
    } else {
        context
            .syntax
            .expressions
            .identifier_path_members(membership.domain)
    };
    if let Some(domain_def) =
        resolve_membership_domain(context, domain_members, membership.value, None)
    {
        if let Some((_, _, mut carrier_record)) =
            resolve_structural_place(context, scope, membership.value)
        {
            if let Some(StorageShape::Reference { referent, .. }) =
                context.records.get(carrier_record).map(|row| &row.shape)
            {
                carrier_record = *referent;
            }
            if let Some(layout_rec) = context
                .layout_storage_records
                .iter()
                .find(|entry| entry.record_id == carrier_record)
            {
                carrier_record = layout_rec.schema_record_id;
            }
            let subject_owner = context
                .record_metadata_for(carrier_record)
                .and_then(|meta| meta.owner);
            let domain_target = context
                .resolved
                .type_symbol(context.dense_index, domain_def.target_type);
            if let (Some(subject_owner), Some(domain_target)) = (subject_owner, domain_target)
                && subject_owner != domain_target.raw()
            {
                return Err(crate::reject(
                    scope.machine_id,
                    crate::SourceOrigin::of(
                        context.syntax.expressions.source_span(membership.value),
                    ),
                    "domain declared on another carrier",
                ));
            }
        }
        return expand_domain_facts_with_args(
            context,
            scope,
            membership.value,
            domain_def,
            membership.domain_arguments,
            out,
        );
    }
    let domain_name = domain_members
        .iter()
        .map(|ident| ident.as_str(context.syntax))
        .collect::<Vec<_>>()
        .join("::");
    if context.is_declared_domain_name(&domain_name) {
        return Ok(());
    }
    let symbol = domain_members
        .last()
        .and_then(|member| context.proof_symbol(member.source_span()));
    if let Some(prop) = try_lower_structural_case_membership(
        context,
        scope,
        membership.value,
        &domain_name,
        symbol,
    )? {
        out.push(prop);
        return Ok(());
    }
    if let Some(case) = symbol.and_then(|symbol| context.resolved.variant_owner(symbol))
        && let Some(prop) =
            constructor_result::project_call(context, scope, membership.value, case, None)?
    {
        out.push(prop);
        return Ok(());
    }
    Err(
        Unserved::Expression("unknown domain in contract membership clause")
            .at_machine(scope.machine_id),
    )
}

fn expression_uses_old_place(
    context: &SideTableContext<'_>,
    expression_handle: ExpressionHandle,
) -> bool {
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Call(_)
            if intrinsic_expression(context, expression_handle)
                == Some(IntrinsicDeclaration::Old) =>
        {
            true
        }
        ExpressionNode::Member(inner_handle) => {
            let inner = context.syntax.expressions.member(*inner_handle);
            expression_uses_old_place(context, inner.receiver)
        }
        ExpressionNode::Indexed(indexed) => expression_uses_old_place(context, indexed.collection),
        ExpressionNode::Borrow(borrow) => expression_uses_old_place(context, borrow.target),
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
            expression_uses_old_place(context, unary.operand)
        }
        ExpressionNode::SavedSubject(saved) => {
            let subject_expression = context
                .syntax
                .expressions
                .match_subject(saved.capture)
                .subject;
            expression_uses_old_place(context, subject_expression)
        }
        _ => false,
    }
}

pub(super) fn try_lower_structural_case_membership(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    value_expression: ExpressionHandle,
    case_name: &str,
    symbol: Option<symbol_resolved_trees::side_table::SymbolId>,
) -> Checked<Option<Proposition>> {
    let Some((root_place, path, record_id)) =
        resolve_structural_place(context, scope, value_expression)
    else {
        return Ok(None);
    };
    let Some(case_index) = context.case_index(record_id, symbol, case_name) else {
        return Ok(None);
    };
    let Some(record) = context.records.get(record_id) else {
        return Ok(None);
    };
    let StorageShape::Sum(cases) = &record.shape else {
        return Ok(None);
    };
    let Some(case) = cases.get(case_index) else {
        return Ok(None);
    };
    let version = if scope.place_version == ContentPlaceVersion::Entry
        || expression_uses_old_place(context, value_expression)
    {
        if !scope.at_completion {
            return Err(
                Unserved::Expression("old(...) is only allowed in ensures clauses")
                    .at_machine(scope.machine_id),
            );
        }
        ContentPlaceVersion::Entry
    } else {
        ContentPlaceVersion::Current
    };
    Ok(Some(Proposition::StructuralCaseMembership {
        subject: semantic_vocabulary::StructuralCaseSubject::with_version(
            version, root_place, path,
        ),
        case: case.id,
    }))
}

pub(super) fn expand_domain_facts_with_args(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    value_expression: ExpressionHandle,
    domain_def: &DomainDefinition,
    domain_arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    // Conditional propositions cannot unconditionally grant membership.
    // Only a proved unrestricted plan without content reduces to its predicates.
    if content::has_projection(context, domain_def)
        || domain_def.access_policy.as_deref().is_some_and(|policy| {
            !matches!(
                super::super::views::issuer_plan(context, policy),
                Some(super::super::access::Issuance::Unrestricted)
            )
        })
    {
        return Err(super::super::access::unsupported(scope.machine_id));
    }
    expand_carrier_predicates_with_args(
        context,
        scope,
        value_expression,
        domain_def,
        domain_arguments,
        out,
    )
}

pub(super) fn expand_carrier_predicates(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    value_expression: ExpressionHandle,
    domain_def: &DomainDefinition,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    expand_carrier_predicates_with_args(
        context,
        scope,
        value_expression,
        domain_def,
        arena::HandleSpan::empty(),
        out,
    )
}

pub(super) fn expand_carrier_predicates_with_args(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    value_expression: ExpressionHandle,
    domain_def: &DomainDefinition,
    domain_arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let facts: Vec<ProofFact> = context.syntax.items.proof_facts(domain_def.facts).to_vec();
    if facts.is_empty() {
        return Ok(());
    }
    let mut domain_scope = if let Some((root_place, path, record_id)) =
        resolve_structural_place(context, scope, value_expression)
    {
        scope.with_self_structural(root_place, path, record_id)
    } else {
        let (subject_term, subject_scalar) =
            lower_scalar_term(context, scope, value_expression, None)?;
        scope.with_self_scalar(subject_term, subject_scalar)
    };
    if !domain_arguments.is_empty() {
        let type_parameters = context
            .syntax
            .items
            .type_parameters(domain_def.type_parameters);
        let argument_handles = context
            .syntax
            .type_references
            .type_reference_handles(domain_arguments);
        for (param, &arg_ref) in type_parameters.iter().zip(argument_handles.iter()) {
            let syntax_trees::item::TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let syntax_trees::types::TypeReferenceNode::ConstExpression(arg_expr) =
                context.syntax.type_references.type_reference(arg_ref)
            else {
                continue;
            };
            let parameter_scalar = context
                .type_reference_type(type_reference)
                .and_then(|ty| context.integer_type(ty))
                .map(ScalarType::Integer);
            if let Ok((term, scalar)) =
                lower_scalar_term(context, scope, *arg_expr, parameter_scalar)
            {
                domain_scope.const_bindings.push((
                    Arc::from(param.name.as_str(context.syntax)),
                    term,
                    scalar,
                ));
            }
        }
    }
    for fact in facts {
        lower_proof_fact(context, &domain_scope, fact, out)?;
    }
    Ok(())
}

pub(super) fn unwrap_constrained_type_reference(
    context: &SideTableContext<'_>,
    mut type_ref: syntax_trees::types::TypeReferenceHandle,
) -> Option<arena::HandleSpan<syntax_trees::types::DomainConstraint>> {
    while type_ref.is_valid() {
        match context.syntax.type_references.type_reference(type_ref) {
            syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } => {
                return Some(*constraints);
            }
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                type_ref = *referee;
            }
            _ => return None,
        }
    }
    None
}

pub(super) fn type_reference_has_non_policy_domain(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
) -> bool {
    let Some(constraints) = unwrap_constrained_type_reference(context, type_ref) else {
        return false;
    };
    context
        .syntax
        .type_references
        .constraints(constraints)
        .iter()
        .enumerate()
        .any(|(ordinal, _)| {
            context.constraint_definition(type_ref, ordinal).is_some()
                && context.policy_for_constraint(type_ref, ordinal).is_none()
        })
}

pub(super) fn expand_domain_constraints_on_scope(
    context: &SideTableContext<'_>,
    base_scope: &ClauseScope<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    self_scalar: Option<(ScalarTerm, ScalarType)>,
    self_structural: Option<(PlaceId, StructuralTypeId)>,
    qualified: Option<ValueType>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let Some(constraints) = unwrap_constrained_type_reference(context, type_ref) else {
        return Ok(());
    };
    let constraint_list: Vec<_> = context
        .syntax
        .type_references
        .constraints(constraints)
        .to_vec();
    for (ordinal, constraint) in constraint_list.into_iter().enumerate() {
        let Some(domain_def) = context.constraint_definition(type_ref, ordinal) else {
            continue;
        };
        if context.policy_for_constraint(type_ref, ordinal).is_some() {
            continue;
        }
        let domain_symbol = super::super::access::domain_symbol(context, domain_def);
        if let Some((_, record)) = self_structural {
            let carrier = match context.records.get(record).map(|row| &row.shape) {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => record,
            };
            if context.views.iter().any(|view| {
                view.carrier == carrier && Some(view.domain.identity.0) == domain_symbol
            }) {
                continue;
            }
        }
        if let Some(alias) = &domain_def.alias {
            let subject = if let Some((place, record)) = self_structural {
                base_scope.with_self_structural(place, Vec::new(), record)
            } else if let Some((term, scalar)) = self_scalar.clone() {
                base_scope.with_self_scalar(term, scalar)
            } else {
                return Err(super::super::access::unsupported(base_scope.machine_id));
            };
            if expand_alias_predicates(
                context,
                base_scope,
                domain_def,
                constraint.arguments,
                &subject,
                qualified,
                out,
            )? {
                continue;
            }
            // Marker alias: check if any constituent is declared on carrier or issued.
            let issued =
                super::super::access::declared_domains(context, base_scope.machine_id, domain_def)?;
            if !issued.is_empty() {
                continue;
            }
            let alias_declared_on_carrier = alias.constituents.iter().all(|constituent| {
                let path = context.syntax.items.identifier_path_members(*constituent);
                let name = path
                    .iter()
                    .map(|segment| segment.as_str(context.syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let Some(target) = context
                    .domain_for_type(&name, context.type_reference_type(domain_def.target_type))
                else {
                    return false;
                };
                let target_sym = super::super::access::domain_symbol(context, target);
                self_structural.is_some_and(|(_, carrier)| {
                    context.nominal.iter().any(|application| {
                        application.carrier == carrier
                            && qualified.is_some_and(|ty| {
                                ty.qualification().domains.contains(application.instance)
                            })
                            && Some(application.instance.declaration.arena_index()) == target_sym
                    })
                })
            });
            if !alias_declared_on_carrier {
                return Err(Unserved::Contract(
                    "nominal domain qualification without lowered carrier facts",
                )
                .at_machine(base_scope.machine_id));
            }
            continue;
        }
        let issued =
            super::super::access::declared_domains(context, base_scope.machine_id, domain_def)?;
        if domain_def.facts.is_empty() {
            if !issued.is_empty() {
                continue;
            }
            let has_domain_operator = context.syntax.roots.items.iter().any(|&item_handle| {
                let syntax_trees::item::Item::Machine(machine) =
                    context.syntax.items.item(item_handle)
                else {
                    return false;
                };
                machine.spelling.is_some()
                    && domain_symbol.is_some()
                    && context
                        .syntax
                        .items
                        .state_handles(machine.states)
                        .iter()
                        .any(|&state| {
                            let parameters = context.syntax.items.state(state).parameters;
                            context
                                .syntax
                                .items
                                .state_parameters(parameters)
                                .iter()
                                .any(|&parameter| {
                                    let reference = context
                                        .syntax
                                        .items
                                        .state_parameter(parameter)
                                        .type_reference;
                                    let Some(constraints) =
                                        unwrap_constrained_type_reference(context, reference)
                                    else {
                                        return false;
                                    };
                                    (0..context
                                        .syntax
                                        .type_references
                                        .constraints(constraints)
                                        .len())
                                        .any(|ordinal| {
                                            context
                                                .constraint_definition(reference, ordinal)
                                                .and_then(|domain| {
                                                    super::super::access::domain_symbol(
                                                        context, domain,
                                                    )
                                                })
                                                == domain_symbol
                                        })
                                })
                        })
            });
            let declared_on_carrier = self_structural.is_some_and(|(_, carrier)| {
                context.nominal.iter().any(|application| {
                    application.carrier == carrier
                        && qualified.is_some_and(|ty| {
                            ty.qualification().domains.contains(application.instance)
                        })
                        && Some(application.instance.declaration.arena_index()) == domain_symbol
                })
            }) || self_scalar.as_ref().is_some_and(|(_, carrier)| {
                context.scalar_applications.iter().any(|application| {
                    application.carrier == *carrier
                        && qualified.is_some_and(|ty| {
                            ty.qualification().domains.contains(application.instance)
                        })
                        && Some(application.declaration_symbol_raw()) == domain_symbol
                })
            });
            // A fact-free domain is only valid here if it is already enforced via an issued
            // domain, a carrier-declared nominal application, or a domain-dispatched operator.
            if !declared_on_carrier && !has_domain_operator {
                return Err(Unserved::Contract(
                    "nominal domain qualification without lowered carrier facts",
                )
                .at_machine(base_scope.machine_id));
            }
            continue;
        }
        let mut domain_scope = if let Some((place_id, record_id)) = self_structural {
            base_scope.with_self_structural(place_id, Vec::new(), record_id)
        } else if let Some((term, scalar_ty)) = self_scalar.clone() {
            base_scope.with_self_scalar(term, scalar_ty)
        } else {
            continue;
        };
        bind_domain_constraint_arguments(
            context,
            base_scope,
            domain_def,
            constraint.arguments,
            &mut domain_scope,
        );
        lower_qualified_facts(context, &domain_scope, domain_def, qualified, out)?;
    }
    Ok(())
}

// A refinement's generated self-membership has two obligations. The lowered
// qualification carries the issuer requirement, and the predicates still apply
// to the same self slot. Conditional and authored facts use lower_proof_fact.
pub(super) fn lower_qualified_facts(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    definition: &DomainDefinition,
    qualified: Option<ValueType>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let mut current = definition;
    loop {
        let facts = context.syntax.items.proof_facts(current.facts);
        let parent = super::super::access::refinement_parent(context, scope.machine_id, current)?;
        let Some(parent) = parent else {
            for fact in facts {
                lower_proof_fact(context, scope, fact.clone(), out)?;
            }
            return Ok(());
        };
        let issued = super::super::access::declared_domains(context, scope.machine_id, parent)?;
        if !issued.is_empty()
            && !qualified.is_some_and(|ty| issued.is_subset_of(&ty.qualification().domains))
        {
            return Err(super::super::access::unsupported(scope.machine_id));
        }
        for fact in &facts[1..] {
            lower_proof_fact(context, scope, fact.clone(), out)?;
        }
        current = parent;
    }
}

pub(super) fn bind_domain_constraint_arguments(
    context: &SideTableContext<'_>,
    base_scope: &ClauseScope<'_>,
    domain_def: &DomainDefinition,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    domain_scope: &mut ClauseScope<'_>,
) {
    let width_param_name = domain_width_param_name(context, domain_def);
    let carrier_type_param_name = domain_carrier_type_param_name(context, domain_def);
    if let Some((_, self_scalar_ty)) = domain_scope.self_scalar {
        if let Some((width_name, term, ty)) =
            domain_width_const_binding(context, domain_def, self_scalar_ty)
            && !domain_scope
                .const_bindings
                .iter()
                .any(|(name, _, _)| name == &width_name)
        {
            domain_scope.const_bindings.push((width_name, term, ty));
        }
        bind_domain_carrier_type_param(context, domain_def, self_scalar_ty, domain_scope);
    }
    if let Some(ref width_name) = width_param_name
        && !domain_scope
            .const_bindings
            .iter()
            .any(|(name, _, _)| name.as_ref() == width_name.as_str())
        && base_scope.const_bindings.len() == 1
    {
        let (_, ref term, ty) = base_scope.const_bindings[0];
        domain_scope
            .const_bindings
            .push((Arc::from(width_name.as_str()), term.clone(), ty));
    }
    let type_parameters: Vec<_> = context
        .syntax
        .items
        .type_parameters(domain_def.type_parameters)
        .iter()
        .filter(|param| {
            let param_name = param.name.as_str(context.syntax);
            width_param_name.as_deref() != Some(param_name)
                && carrier_type_param_name.as_deref() != Some(param_name)
        })
        .cloned()
        .collect();
    let domain_arguments = context
        .syntax
        .type_references
        .type_reference_handles(arguments);
    for (param, &arg_ref) in type_parameters.iter().zip(domain_arguments.iter()) {
        match param.kind {
            syntax_trees::item::TypeParameterKind::Const { type_reference } => {
                let expected_scalar = context
                    .type_reference_type(type_reference)
                    .and_then(|ty| context.integer_type(ty))
                    .map(ScalarType::Integer);
                match context.syntax.type_references.type_reference(arg_ref) {
                    syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
                        if let Ok((term, scalar_ty)) =
                            lower_scalar_term(context, base_scope, *expr_handle, expected_scalar)
                        {
                            domain_scope.const_bindings.push((
                                Arc::from(param.name.as_str(context.syntax)),
                                term,
                                scalar_ty,
                            ));
                        }
                    }
                    syntax_trees::types::TypeReferenceNode::Named(ident) => {
                        let argument_name = ident.as_str(context.syntax);
                        if let Some((_, term, scalar_ty)) = base_scope
                            .const_bindings
                            .iter()
                            .find(|(name, _, _)| name.as_ref() == argument_name)
                            .cloned()
                            .or_else(|| {
                                let symbol =
                                    context.resolved.type_symbol(context.dense_index, arg_ref)?;
                                lookup_const_item_scalar(context, base_scope, symbol)
                                    .map(|(term, ty)| (Arc::from(""), term, ty))
                            })
                        {
                            domain_scope.const_bindings.push((
                                Arc::from(param.name.as_str(context.syntax)),
                                term,
                                scalar_ty,
                            ));
                        }
                    }
                    syntax_trees::types::TypeReferenceNode::Reference { .. }
                    | syntax_trees::types::TypeReferenceNode::Constrained { .. }
                    | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
                    | syntax_trees::types::TypeReferenceNode::Slice { .. }
                    | syntax_trees::types::TypeReferenceNode::Generic { .. }
                    | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
                    | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
                    | syntax_trees::types::TypeReferenceNode::Callable { .. }
                    | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
                    | syntax_trees::types::TypeReferenceNode::Unit => {}
                }
            }
            syntax_trees::item::TypeParameterKind::Type => {
                let Some(param_symbol) =
                    context.resolved.parameter_symbol(param.name.source_span())
                else {
                    continue;
                };
                let resolved_argument = context
                    .resolved
                    .type_symbol(context.dense_index, arg_ref)
                    .and_then(|sym| {
                        base_scope
                            .type_param_bindings
                            .iter()
                            .find(|(param_symbol, _)| *param_symbol == sym)
                            .map(|&(_, ty)| ty)
                    })
                    .or_else(|| {
                        context.type_reference_type(arg_ref).map(|raw| {
                            substitute_generic_param_type(context, raw, base_scope.spec_type_args)
                        })
                    });
                if let Some(arg_ty) = resolved_argument {
                    domain_scope
                        .type_param_bindings
                        .push((param_symbol, arg_ty));
                }
            }
            syntax_trees::item::TypeParameterKind::Implementation
            | syntax_trees::item::TypeParameterKind::Value { .. }
            | syntax_trees::item::TypeParameterKind::Proof { .. }
            | syntax_trees::item::TypeParameterKind::Machine { .. }
            | syntax_trees::item::TypeParameterKind::Proposition { .. }
            | syntax_trees::item::TypeParameterKind::SomeType => {}
        }
    }
}

pub(super) fn expand_formal_domain_predicates(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    position: usize,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    signature: &Signature,
    requires: &mut Vec<Proposition>,
    ensures: &mut Vec<Proposition>,
) -> Checked<()> {
    if !type_reference_has_non_policy_domain(context, type_ref) {
        return Ok(());
    }
    let Some(formal) = scope.formals.get(position) else {
        return Ok(());
    };
    let formal_type = formal.value_type;
    let (self_scalar, self_structural) = match formal_type {
        ValueType::Scalar(scalar_type, _) => {
            if let Some(value_id) = formal.value {
                (
                    Some((ScalarTerm::value(value_id, scalar_type), scalar_type)),
                    None,
                )
            } else if let Some(place_id) = formal.place {
                (
                    Some((
                        scalar_field_term(scope.place_version, place_id, Vec::new(), scalar_type),
                        scalar_type,
                    )),
                    None,
                )
            } else {
                (None, None)
            }
        }
        ValueType::Record(record_id, _, _) => {
            if let Some(place_id) = formal.place {
                (None, Some((place_id, record_id)))
            } else {
                (None, None)
            }
        }
    };
    let first_predicate = requires.len();
    expand_domain_constraints_on_scope(
        context,
        scope,
        type_ref,
        self_scalar,
        self_structural,
        Some(formal_type),
        requires,
    )?;
    // Current place terms bind to the incoming storage at entry and to the
    // final storage at each normal exit. Only the declared domain is owed back.
    if signature
        .borrowed(position)
        .is_some_and(|formal| formal.access == language_core::ReferenceAccess::Mutable)
    {
        ensures.extend_from_slice(&requires[first_predicate..]);
    }
    Ok(())
}

pub(super) fn expand_result_domain_predicates(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    result: Option<ValueType>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    if !type_reference_has_non_policy_domain(context, type_ref) {
        return Ok(());
    }
    let self_scalar = scope
        .result_value
        .map(|(value_id, scalar_ty)| (ScalarTerm::value(value_id, scalar_ty), scalar_ty));
    let self_structural = scope.result_place;
    expand_domain_constraints_on_scope(
        context,
        scope,
        type_ref,
        self_scalar,
        self_structural,
        result,
        out,
    )
}

pub(super) fn lower_inherited_guarantee(
    context: &mut super::ContractContext<'_, '_>,
    scope: &ClauseScope<'_>,
    fact: ProofFact,
    signature: &mut Signature,
    clauses: &mut Vec<Proposition>,
    texts: &mut Vec<Option<crate::ClauseText>>,
) -> Checked<()> {
    let formal_names = scope.formal_names_vec();
    let text = clause_text_from_proof_fact(
        context.syntax,
        &formal_names,
        &scope.const_bindings,
        &[],
        true,
        &fact,
    );
    texts.resize(clauses.len(), None);
    lower_signature_fact(context, scope, fact, signature, true, clauses)?;
    texts.resize(clauses.len(), Some(text));
    Ok(())
}
