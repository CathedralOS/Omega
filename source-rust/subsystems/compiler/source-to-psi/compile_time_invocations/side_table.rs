// Settle compile-time requests in dependency order. Every request in one
// round reads the same prepared snapshot. Publish its constants together
// before evaluating any requests that depend on them.

use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_source::side_table::PreparedPayload;
use prepared_source::side_table::{
    ConstEvalState, ConstValueId, PreparedConstValue, PreparedSideTable, SpecId,
};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_interpreter::TerminalScalarValue;
use typed_trees::side_table::TypedSideTable;

use super::domain_access_plans::side_table::SideTableDomainAccessPlan;
use super::fixed_layouts::side_table::{
    LayoutSchema, SideTableEvaluatedLayout, build_schema_argument_from_side_tables,
};
use crate::compile_time_invocations::BuildTimeValue;

pub use super::calls::side_table::execute_side_table_invocation as execute_invocation_from_side_tables;
pub use super::calls::side_table::lower_side_table_invocation as lower_invocation_from_side_tables;
pub use super::constants::side_table::{
    ConstantProviderInputs, prepare_constants_from_side_tables,
};
pub use super::domain_access_plans::side_table::decode_returned_access_plan_from_side_tables as decode_access_plan_from_side_tables;
pub use super::domain_access_plans::side_table::prepare_domain_access_plans_from_side_tables;
pub use super::fixed_layouts::side_table::prepare_fixed_layouts_from_side_tables;
pub use super::fixed_layouts::side_table::validate_returned_layout_from_side_tables as validate_layout_from_side_tables;
pub use super::fixed_layouts::side_table::{
    CompiledLayoutPlans, DemandedLayoutStorage, layout_storage_data_name,
    settle_demanded_layout_storage_plans_for_target,
    settle_demanded_layout_storage_plans_from_side_tables,
    settle_layout_storage_plans_from_side_tables,
    validate_layout_storage_applications_from_side_tables,
};

/// Borrowed frozen frontend syntax and Stage 02–03 additive side-tables.
#[derive(Clone, Copy)]
pub struct TypedSideTableInputs<'a> {
    pub syntax: &'a SyntaxTrees,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
}

/// Borrowed frozen frontend syntax and Stage 02–04 additive side-tables.
#[derive(Clone, Copy)]
pub struct SideTableContext<'a> {
    pub syntax: &'a SyntaxTrees,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
    pub prepared: &'a PreparedSideTable,
}

/// One pure compile-time execution demand to settle through
/// `lower_invocation_from_side_tables` -> Stage 06 `judge_publication` ->
/// Stage 07 `publish_checked_program` -> `terminal_interpreter`.
pub enum SideTableExecutionRequest {
    /// An authored constant initializer must prove the concrete call before execution.
    Initializer {
        symbol_id: u32,
        item_handle: syntax_trees::item::ItemHandle,
        entry_specialization: Option<SpecId>, // Present when lowered through a concrete specialization; None for direct expression execution.
    },
    /// Pure non-foldable constant initializer machine whose result is installed
    /// back into [`PreparedSideTable::symbol_consts`].
    Constant {
        symbol_id: u32,
        entry_specialization: SpecId,
        scalar_arguments: Vec<TerminalScalarValue>,
        prerequisites: Vec<u32>, // Holder symbol IDs that must settle in an earlier round; symbols outside this batch are treated as already ready.
    },
    /// Fixed-layout policy machine receiving its reflected `Schema` argument and
    /// validated through [`validate_layout_from_side_tables`].
    FixedLayout {
        data_symbol_id: u32,
        policy_specialization: SpecId,
        schema: LayoutSchema,
        field_names: Vec<std::sync::Arc<str>>, // Parallel to `schema.fields`; maps validated field keys back to source field names.
        prerequisites: Vec<u32>, // Holder symbol IDs that must settle before this layout policy runs.
    },
    /// Domain access-policy machine receiving its subject schema argument and
    /// decoded through [`decode_access_plan_from_side_tables`].
    DomainAccessPlan {
        domain_symbol_id: u32,
        policy_specialization: SpecId,
        schema_argument: BuildTimeValue,
        prerequisites: Vec<u32>, // Holder symbol IDs that must settle before this access policy runs.
    },
}

impl SideTableExecutionRequest {
    fn holder_symbol(&self) -> u32 {
        match self {
            Self::Initializer { symbol_id, .. } | Self::Constant { symbol_id, .. } => *symbol_id,
            Self::FixedLayout { data_symbol_id, .. } => *data_symbol_id,
            Self::DomainAccessPlan {
                domain_symbol_id, ..
            } => *domain_symbol_id,
        }
    }

    fn prerequisites(&self) -> &[u32] {
        match self {
            Self::Initializer { .. } => &[],
            Self::Constant { prerequisites, .. }
            | Self::FixedLayout { prerequisites, .. }
            | Self::DomainAccessPlan { prerequisites, .. } => prerequisites,
        }
    }
}

/// Results settled by [`settle_side_table_demands`] across demand-ordered rounds.
#[derive(Debug, Default)]
pub struct SideTableSettledValues {
    pub evaluated_constants: Vec<(u32, ConstValueId, BuildTimeValue)>, // (symbol_id, interned PreparedSideTable constant ID, materialized value).
    pub evaluated_layouts: Vec<(u32, SideTableEvaluatedLayout)>, // (data_symbol_id, validated layout).
    pub evaluated_access_plans: Vec<SideTableDomainAccessPlan>,
}

/// Converts a materialized [`BuildTimeValue`] into a [`PreparedConstValue`] and
/// interns it into `prepared`.
pub fn build_time_value_to_prepared_const(
    prepared: &mut PreparedSideTable,
    value: &BuildTimeValue,
) -> Option<ConstValueId> {
    match value {
        BuildTimeValue::Int(signed_value) => {
            Some(prepared.push_const_value(PreparedConstValue::Int(*signed_value)))
        }
        BuildTimeValue::Bool(flag) => {
            Some(prepared.push_const_value(PreparedConstValue::Bool(*flag)))
        }
        BuildTimeValue::Text(bytes) => Some(
            prepared.push_payload(PreparedPayload::Bytes(std::sync::Arc::from(bytes.as_ref()))),
        ),
        BuildTimeValue::Case { variant, payload } => {
            let fields = prepare_fields(prepared, payload)?;
            Some(prepared.push_payload(PreparedPayload::Case {
                variant: variant.clone(),
                fields,
            }))
        }
        BuildTimeValue::Struct { type_name, fields } => {
            let fields = prepare_fields(prepared, fields)?;
            Some(prepared.push_payload(PreparedPayload::Record {
                owner: None,
                application: None,
                name: type_name.clone(),
                fields,
            }))
        }
        BuildTimeValue::Array(elements) => {
            let elements = elements
                .iter()
                .map(|element| {
                    let id = match element {
                        BuildTimeValue::Int(word) if *word < 0 => {
                            prepared.push_payload(PreparedPayload::Word(*word))
                        }
                        child => build_time_value_to_prepared_const(prepared, child)?,
                    };
                    prepared.const_value(id)
                })
                .collect::<Option<std::sync::Arc<[_]>>>()?;
            Some(prepared.push_payload(PreparedPayload::Array(elements)))
        }
        _ => None,
    }
}

fn prepare_fields(
    prepared: &mut PreparedSideTable,
    fields: &[(Box<str>, BuildTimeValue)],
) -> Option<std::sync::Arc<[(Box<str>, PreparedConstValue)]>> {
    fields
        .iter()
        .map(|(name, value)| {
            let id = match value {
                BuildTimeValue::Int(word) if *word < 0 => {
                    prepared.push_payload(PreparedPayload::Word(*word))
                }
                child => build_time_value_to_prepared_const(prepared, child)?,
            };
            Some((name.clone(), prepared.const_value(id)?))
        })
        .collect()
}

/// Executes pure compile-time demands (constants, fixed-layout policies, domain
/// access policies) in topological dependency rounds through Stage 05 -> Stage 06
/// -> Stage 07 -> `terminal_interpreter` and installs evaluated constants back
/// into `prepared`.
///
/// Fails closed if any demand cycle prevents progress.
pub fn settle_side_table_demands(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    requests: &[SideTableExecutionRequest],
) -> Result<SideTableSettledValues, Vec<Diagnostic>> {
    let mut settled_flags = vec![false; requests.len()];
    let mut settled_holders: Vec<u32> = Vec::with_capacity(requests.len());
    let mut all_holders: Vec<u32> = requests
        .iter()
        .map(SideTableExecutionRequest::holder_symbol)
        .collect();
    all_holders.sort_unstable();
    all_holders.dedup();

    let mut settled = SideTableSettledValues::default();
    let mut remaining = requests.len();

    while remaining > 0 {
        let mut ready_indices = Vec::new();
        for (index, request) in requests.iter().enumerate() {
            if settled_flags[index] {
                continue;
            }
            let dependencies_ready = request.prerequisites().iter().all(|prereq| {
                // Only wait on prerequisites that are produced by another request in this batch.
                all_holders.binary_search(prereq).is_err()
                    || settled_holders.binary_search(prereq).is_ok()
            });
            if dependencies_ready {
                ready_indices.push(index);
            }
        }

        if ready_indices.is_empty() {
            return Err(vec![
                Diagnostic::error(
                    "compile-time side-table demand cycle prevents evaluating remaining values",
                )
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
            ]);
        }

        // Execute all ready demands in this round against the current immutable `prepared`;
        // newly evaluated constants are buffered and installed once the round finishes so
        // every demand in the round sees a consistent snapshot and `prepared` is only mutated between rounds.
        let mut round_const_results: Vec<(u32, BuildTimeValue)> = Vec::new();
        for &index in &ready_indices {
            let context = SideTableContext {
                syntax,
                dense_index,
                resolved,
                typed,
                prepared,
            };
            match &requests[index] {
                SideTableExecutionRequest::Initializer {
                    symbol_id,
                    item_handle,
                    entry_specialization,
                } => {
                    let value = super::calls::side_table::execute_initializer(
                        &context,
                        *entry_specialization,
                        *item_handle,
                    )?;
                    round_const_results.push((*symbol_id, value));
                }
                SideTableExecutionRequest::Constant {
                    symbol_id,
                    entry_specialization,
                    scalar_arguments,
                    ..
                } => {
                    let value = execute_invocation_from_side_tables(
                        &context,
                        *entry_specialization,
                        scalar_arguments,
                        &[],
                    )?;
                    round_const_results.push((*symbol_id, value));
                }
                SideTableExecutionRequest::FixedLayout {
                    data_symbol_id,
                    policy_specialization,
                    schema,
                    field_names,
                    ..
                } => {
                    let schema_argument =
                        build_schema_argument_from_side_tables(schema).map_err(|reason| {
                            vec![
                                Diagnostic::error(reason)
                                    .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                            ]
                        })?;
                    let returned = execute_invocation_from_side_tables(
                        &context,
                        *policy_specialization,
                        &[],
                        &[schema_argument],
                    )?;
                    let evaluated =
                        validate_layout_from_side_tables(schema, field_names, &returned).map_err(
                            |reason| {
                                vec![
                                    Diagnostic::error(reason).with_refusal_kind(
                                        DriverRefusalKind::FixedLayoutScopeInvalid,
                                    ),
                                ]
                            },
                        )?;
                    settled.evaluated_layouts.push((*data_symbol_id, evaluated));
                }
                SideTableExecutionRequest::DomainAccessPlan {
                    domain_symbol_id,
                    policy_specialization,
                    schema_argument,
                    ..
                } => {
                    let returned = execute_invocation_from_side_tables(
                        &context,
                        *policy_specialization,
                        &[],
                        std::slice::from_ref(schema_argument),
                    )?;
                    let decoded = decode_access_plan_from_side_tables(*domain_symbol_id, &returned)
                        .map_err(|reason| {
                            vec![
                                Diagnostic::error(reason)
                                    .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
                            ]
                        })?;
                    settled.evaluated_access_plans.push(decoded);
                }
            }
            settled_flags[index] = true;
            remaining -= 1;
            let holder = requests[index].holder_symbol();
            if let Err(insert_at) = settled_holders.binary_search(&holder) {
                settled_holders.insert(insert_at, holder);
            }
        }

        // Install newly evaluated constants back into `prepared` before the next round.
        for (symbol_id, value) in round_const_results {
            let value_id =
                build_time_value_to_prepared_const(prepared, &value).ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "evaluated compile-time constant has no side-table constant encoding",
                        )
                        .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
                    ]
                })?;
            prepared.record_symbol_const(symbol_id, value_id);
            prepared.set_const_eval_state(symbol_id, ConstEvalState::Evaluated);
            settled
                .evaluated_constants
                .push((symbol_id, value_id, value));
        }
    }

    Ok(settled)
}

#[cfg(test)]
mod tests {
    use arena::HandleSpan;
    use layout_plans::LayoutTargetFacts;
    use numeric_literals::IntegerLiteral;
    use numerics::arithmetic::ArithmeticDomain;
    use prepared_source::side_table::{PreparedCallTarget, PreparedConstValue};
    use source_text::SourceId;
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::SyntaxTrees;
    use syntax_trees::expression::{
        self, BinaryOperator, ExpressionHandle, ExpressionNode, StaticMachineArgument,
        TableBinaryExpression, TableCallExpression,
    };
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{
        ConstDefinition, ConstSyntax, DataDefinition, DataField, DataMember, DomainDefinition,
        Item, Machine, State,
    };
    use syntax_trees::statement::StatementNode;
    use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};
    use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table;

    use super::*;
    use crate::compile_time_invocations::BuildTimeValue;
    use crate::compile_time_invocations::domain_access_plans::side_table::discover_domain_access_plans_from_side_tables;
    use crate::compile_time_invocations::domain_access_plans::side_table::{
        SideTableIssuanceRule, decode_returned_access_plan_from_side_tables,
    };
    use crate::compile_time_invocations::fixed_layouts::side_table::reflect_data_layout_schema_from_side_tables;
    use crate::compile_time_invocations::fixed_layouts::side_table::validate_returned_layout_from_side_tables;

    fn test_target_facts() -> LayoutTargetFacts {
        LayoutTargetFacts {
            profile: "x86_64-unknown-linux".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }
    }

    #[test]
    fn evaluates_constants_layouts_domains_and_calls_purely_from_side_tables() {
        let mut syntax = SyntaxTrees::new(SourceId(10));

        // const COUNT = 3 * 4;
        let lit_3 = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(3)));
        let lit_4 = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(4)));
        let mul_expression =
            syntax
                .expressions
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    left: lit_3,
                    operator: BinaryOperator::Multiply,
                    right: lit_4,
                    policy: ArithmeticDomain::Exact,
                    negation: false,
                }));
        let const_item = syntax.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
            name: Identifier::generated("COUNT"),
            initializer: mul_expression,
            ..Default::default()
        })));

        // data Packet { tag: u32, payload: u64 }
        let u32_type_ref = syntax.type_references.insert_unit();
        let u64_type_ref = syntax.type_references.insert_unit();
        let member_first = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                identity: Some(1),
                name: Identifier::generated("tag"),
                relevance: language_core::BindingRelevance::default(),
                type_reference: u32_type_ref,
                mathematical_type: None,
            }));
        let _ = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                identity: Some(2),
                name: Identifier::generated("payload"),
                relevance: language_core::BindingRelevance::default(),
                type_reference: u64_type_ref,
                mathematical_type: None,
            }));
        let data_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: Identifier::generated("Packet"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            access_policy: None,
            requires_facts: HandleSpan::empty(),
            members: HandleSpan::from_parts(member_first, 2),
        }));

        // domain Sealed::Packet access SealPolicy;
        let domain_target_ref = syntax.type_references.insert_unit();
        let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
            name: Identifier::generated("Sealed"),
            target_type: domain_target_ref,
            access_policy: Some(std::sync::Arc::new(StaticMachineArgument {
                path: std::sync::Arc::from([Identifier::generated("SealPolicy")]),
                ..Default::default()
            })),
            ..Default::default()
        }));

        // machine helper() {} and machine main() { helper(); }
        let helper_state = syntax.items.insert_state(&State {
            name: Identifier::generated("entry"),
            ..Default::default()
        });
        let helper_state_handle = syntax.items.append_state_handle(helper_state);
        let helper_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("helper"),
            states: HandleSpan::from_parts(helper_state_handle, 1),
            ..Default::default()
        }));

        let call_helper =
            syntax
                .expressions
                .insert(ExpressionNode::Call(expression::CallRow::new(
                    TableCallExpression {
                        callee: ExpressionHandle::invalid(),
                        receiver: ExpressionHandle::invalid(),
                        target: Identifier::generated("helper"),
                        target_is_static: false,
                        is_runtime_invoke: false,
                        lifetime_arguments: std::sync::Arc::from([]),
                        machine_arguments: std::sync::Arc::from([]),
                        arguments: HandleSpan::empty(),
                        evidence_arguments: HandleSpan::empty(),
                        operational_acknowledgement: Default::default(),
                    },
                )));
        let call_stmt = syntax
            .statements
            .insert(StatementNode::Expression(call_helper));
        let call_stmt_handle = syntax.items.append_statement_handle(call_stmt);
        let main_state = syntax.items.insert_state(&State {
            name: Identifier::generated("entry"),
            statements: HandleSpan::from_parts(call_stmt_handle, 1),
            ..Default::default()
        });
        let main_state_handle = syntax.items.append_state_handle(main_state);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("main"),
            states: HandleSpan::from_parts(main_state_handle, 1),
            ..Default::default()
        }));

        let dense_index = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense_index);
        let symbol_const = SymbolId::from_zero_based(1);
        let symbol_data = SymbolId::from_zero_based(2);
        let symbol_domain = SymbolId::from_zero_based(3);
        let symbol_helper = SymbolId::from_zero_based(4);
        let symbol_main = SymbolId::from_zero_based(5);

        resolved.bind_item_symbol(&dense_index, const_item, symbol_const);
        resolved.bind_item_symbol(&dense_index, data_item, symbol_data);
        resolved.bind_item_symbol(&dense_index, domain_item, symbol_domain);
        resolved.bind_item_symbol(&dense_index, helper_item, symbol_helper);
        resolved.bind_item_symbol(&dense_index, main_item, symbol_main);
        resolved.bind_expression_symbol(&dense_index, call_helper, symbol_helper);

        let counts = syntax.table_counts();
        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            expression_count: counts.expression_count,
            type_reference_count: counts.type_reference_count,
            item_count: counts.item_count,
            statement_count: counts.statement_count,
            symbol_count: 10,
        });
        typed.bind_item_type(dense_index.item_slot(const_item).unwrap(), TypeId::U64);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u32_type_ref).unwrap(),
            TypeId::U32,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_type_ref).unwrap(),
            TypeId::U64,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(domain_target_ref).unwrap(),
            TypeId::U64,
        );

        let mut prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
        assert!(prepared.is_ok());
        prepare_constants_from_side_tables(
            &syntax,
            &dense_index,
            &resolved,
            &typed,
            &mut prepared,
            ConstantProviderInputs::default(),
        )
        .expect("validate the folded COUNT initializer");
        assert_eq!(
            prepared.symbol_const_value(symbol_const.raw()),
            Some(PreparedConstValue::Uint(12))
        );

        let context = SideTableContext {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
        };

        // Reflect just the requested declaration using its resolved handle.
        let Item::Data(packet) = syntax.items.item(data_item) else {
            panic!("missing data declaration")
        };
        assert_eq!(packet.name.as_str(&syntax), "Packet");
        let (schema, field_names) =
            reflect_data_layout_schema_from_side_tables(&context, data_item, &test_target_facts())
                .unwrap();
        build_schema_argument_from_side_tables(&schema).expect("encode Packet fields");
        assert_eq!(schema.fields.len(), 2);
        assert_eq!(schema.fields[0].byte_size, 4);
        assert_eq!(schema.fields[1].byte_size, 8);

        let mut entries = vec![
            BuildTimeValue::Struct {
                type_name: "LayoutFieldEntry".into(),
                fields: vec![
                    ("key".into(), BuildTimeValue::Int(1)),
                    (
                        "representation".into(),
                        BuildTimeValue::Case {
                            variant: "At".into(),
                            payload: vec![("offset".into(), BuildTimeValue::Int(0))],
                        },
                    ),
                ],
            },
            BuildTimeValue::Struct {
                type_name: "LayoutFieldEntry".into(),
                fields: vec![
                    ("key".into(), BuildTimeValue::Int(2)),
                    (
                        "representation".into(),
                        BuildTimeValue::Case {
                            variant: "At".into(),
                            payload: vec![("offset".into(), BuildTimeValue::Int(8))],
                        },
                    ),
                ],
            },
        ];
        entries.resize(64, entries[0].clone());
        let returned_layout = BuildTimeValue::Struct {
            type_name: "LayoutPlan".into(),
            fields: vec![
                ("entry_count".into(), BuildTimeValue::Int(2)),
                ("entries".into(), BuildTimeValue::Array(entries)),
                ("size_is_dynamic".into(), BuildTimeValue::Bool(false)),
                ("size_fixed".into(), BuildTimeValue::Int(16)),
                ("align".into(), BuildTimeValue::Int(8)),
            ],
        };
        let validated_layout =
            validate_returned_layout_from_side_tables(&schema, &field_names, &returned_layout)
                .unwrap();
        assert_eq!(validated_layout.byte_size, 16);
        assert_eq!(validated_layout.byte_alignment, 8);
        assert_eq!(validated_layout.entries.len(), 2);

        let domains = discover_domain_access_plans_from_side_tables(&context);
        assert_eq!(domains.len(), 1);
        assert_eq!(&*domains[0].domain_name, "Sealed");
        assert_eq!(&*domains[0].policy_name, "SealPolicy");
        let returned_access = BuildTimeValue::Struct {
            type_name: "AccessPlan".into(),
            fields: vec![
                (
                    "issuance".into(),
                    BuildTimeValue::Case {
                        variant: "Only".into(),
                        payload: vec![("routes".into(), BuildTimeValue::Array(vec![]))],
                    },
                ),
                ("allows_direct_read".into(), BuildTimeValue::Bool(true)),
                ("allows_direct_write".into(), BuildTimeValue::Bool(false)),
            ],
        };
        let decoded_plan =
            decode_returned_access_plan_from_side_tables(symbol_domain.raw(), &returned_access)
                .unwrap();
        assert_eq!(
            decoded_plan.issuance,
            SideTableIssuanceRule::Only { route_count: 0 }
        );
        assert!(decoded_plan.allows_direct_read);
        assert!(!decoded_plan.allows_direct_write);

        let mut unrelated = returned_access;
        let BuildTimeValue::Struct { fields, .. } = &mut unrelated else {
            unreachable!()
        };
        let BuildTimeValue::Case { variant, .. } = &mut fields[0].1 else {
            unreachable!()
        };
        *variant = "Other::Only".into();
        assert!(
            decode_returned_access_plan_from_side_tables(symbol_domain.raw(), &unrelated).is_err()
        );

        let main_spec = prepared
            .find_monomorphic_specialization(symbol_main.raw())
            .expect("main specialization registered");
        let helper_spec = prepared
            .find_monomorphic_specialization(symbol_helper.raw())
            .expect("helper specialization registered");
        let [call] = prepared.closed_calls.as_slice() else {
            panic!("expected one closed call from main to helper");
        };
        assert_eq!(call.caller_spec, main_spec);
        assert_eq!(
            call.target,
            PreparedCallTarget::Machine {
                spec_id: helper_spec
            }
        );

        let lowered = lower_invocation_from_side_tables(&context, main_spec).unwrap();
        assert!(
            !lowered
                .module
                .execution
                .callables
                .machine_envelopes
                .is_empty()
        );
        assert_eq!(validated_layout.byte_size, 16);
        assert_eq!(decoded_plan.domain_symbol_id, symbol_domain.raw());

        // An already folded initializer still has to pass carrier validation.
        let slice = typed.type_pool.intern_slice(TypeId::U64);
        assert!(typed.bind_item_type(dense_index.item_slot(const_item).unwrap(), slice));
        let diagnostics = prepare_constants_from_side_tables(
            &syntax,
            &dense_index,
            &resolved,
            &typed,
            &mut prepared,
            ConstantProviderInputs::default(),
        )
        .unwrap_err();
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].message,
            "constant `COUNT` must have an unrestricted value type"
        );
    }

    #[test]
    fn executes_pure_compile_time_machine_through_stage_06_and_interpreter_and_installs_const() {
        let source_text = "\
machine compute_extent() -> i64 {
    let base: i64 = 6;
    let factor: i64 = 7;
    base *% factor
}
";
        let tokens = crate::test_support::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .expect("lex fixture");
        let mut syntax = SyntaxTrees::new(SourceId(99));
        source_parser::parse_with_shared_source(
            &mut syntax,
            SourceId(99),
            source_admission::SlabStr::from(source_text),
            &tokens,
        )
        .expect("parse fixture");
        let resolved_program = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
                syntax,
                sources: None,
                top_level_bindings: Vec::new(),
            },
        );
        assert!(resolved_program.is_ok());
        let typed_program =
            symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program);
        assert!(typed_program.is_ok());

        let mut prepared = prepare_syntax_side_table(
            &typed_program.ast,
            &typed_program.dense_index,
            &typed_program.resolved,
            &typed_program.typed,
        );
        assert!(prepared.is_ok());
        assert_eq!(prepared.specs.len(), 1);
        let entry_spec = prepared_source::side_table::SpecId::from_zero_based(0);
        let const_symbol_id = 777u32;

        let settled = settle_side_table_demands(
            &typed_program.ast,
            &typed_program.dense_index,
            &typed_program.resolved,
            &typed_program.typed,
            &mut prepared,
            &[SideTableExecutionRequest::Constant {
                symbol_id: const_symbol_id,
                entry_specialization: entry_spec,
                scalar_arguments: Vec::new(),
                prerequisites: Vec::new(),
            }],
        )
        .unwrap();

        assert_eq!(settled.evaluated_constants.len(), 1);
        assert_eq!(settled.evaluated_constants[0].2, BuildTimeValue::Int(42));
        assert_eq!(
            prepared.symbol_const_value(const_symbol_id),
            Some(PreparedConstValue::Int(42))
        );
    }

    #[test]
    fn reflects_nested_data_layout_and_refuses_recursive_data_layout() {
        let mut syntax = SyntaxTrees::new(SourceId(20));

        // data Inner { a: u32, b: u64 } -> size 16, align 8
        let u32_ref = syntax.type_references.insert_unit();
        let u64_ref = syntax.type_references.insert_unit();
        let inner_m1 = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                identity: Some(1),
                name: Identifier::generated("a"),
                relevance: language_core::BindingRelevance::default(),
                type_reference: u32_ref,
                mathematical_type: None,
            }));
        let _inner_m2 = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                identity: Some(2),
                name: Identifier::generated("b"),
                relevance: language_core::BindingRelevance::default(),
                type_reference: u64_ref,
                mathematical_type: None,
            }));
        let inner_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: Identifier::generated("Inner"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: HandleSpan::from_parts(inner_m1, 2),
        }));

        // data Outer { inner: Inner, tail: u8 }
        let inner_ref = syntax.type_references.insert_unit();
        let u8_ref = syntax.type_references.insert_unit();
        let outer_m1 = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                identity: Some(1),
                name: Identifier::generated("inner"),
                relevance: language_core::BindingRelevance::default(),
                type_reference: inner_ref,
                mathematical_type: None,
            }));
        let _outer_m2 = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                identity: Some(2),
                name: Identifier::generated("tail"),
                relevance: language_core::BindingRelevance::default(),
                type_reference: u8_ref,
                mathematical_type: None,
            }));
        let outer_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: Identifier::generated("Outer"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: HandleSpan::from_parts(outer_m1, 2),
        }));

        // data Recursive { next: Recursive } (negative twin)
        let rec_ref = syntax.type_references.insert_unit();
        let rec_m1 = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                identity: Some(1),
                name: Identifier::generated("next"),
                relevance: language_core::BindingRelevance::default(),
                type_reference: rec_ref,
                mathematical_type: None,
            }));
        let rec_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: Identifier::generated("Recursive"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: HandleSpan::from_parts(rec_m1, 1),
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let symbol_inner = SymbolId::from_zero_based(1);
        let symbol_outer = SymbolId::from_zero_based(2);
        let symbol_rec = SymbolId::from_zero_based(3);
        resolved.bind_item_symbol(&dense, inner_item, symbol_inner);
        resolved.bind_item_symbol(&dense, outer_item, symbol_outer);
        resolved.bind_item_symbol(&dense, rec_item, symbol_rec);

        let counts = syntax.table_counts();
        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            expression_count: counts.expression_count,
            type_reference_count: counts.type_reference_count,
            item_count: counts.item_count,
            statement_count: counts.statement_count,
            symbol_count: 8,
        });
        let inner_type = typed.type_pool.intern(
            typed_trees::side_table::TypeKind::Data,
            symbol_inner.raw(),
            0,
            TypeId::NONE,
        );
        let rec_type = typed.type_pool.intern(
            typed_trees::side_table::TypeKind::Data,
            symbol_rec.raw(),
            0,
            TypeId::NONE,
        );
        typed.bind_type_reference_type(dense.type_reference_slot(u32_ref).unwrap(), TypeId::U32);
        typed.bind_type_reference_type(dense.type_reference_slot(u64_ref).unwrap(), TypeId::U64);
        typed.bind_type_reference_type(dense.type_reference_slot(inner_ref).unwrap(), inner_type);
        typed.bind_type_reference_type(dense.type_reference_slot(u8_ref).unwrap(), TypeId::U8);
        typed.bind_type_reference_type(dense.type_reference_slot(rec_ref).unwrap(), rec_type);

        let prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);
        let context = SideTableContext {
            syntax: &syntax,
            dense_index: &dense,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
        };
        let target = test_target_facts();
        let (outer_schema, outer_names) =
            reflect_data_layout_schema_from_side_tables(&context, outer_item, &target)
                .expect("nested record layout reflection should succeed");
        assert_eq!(
            outer_names,
            vec![std::sync::Arc::from("inner"), std::sync::Arc::from("tail")]
        );
        assert_eq!(outer_schema.fields[0].byte_size, 16);
        assert_eq!(outer_schema.fields[0].byte_alignment, 8);
        assert_eq!(outer_schema.fields[1].byte_size, 1);
        assert_eq!(outer_schema.fields[1].byte_alignment, 1);

        let rec_err = match reflect_data_layout_schema_from_side_tables(&context, rec_item, &target)
        {
            Ok(_) => panic!("recursive data layout must fail closed"),
            Err(err) => err,
        };
        assert!(
            rec_err.contains("recursive data declaration"),
            "unexpected recursive error: {rec_err}"
        );
    }

    #[test]
    fn prepare_entrypoints_fail_closed_on_missing_declarations_and_encode_compound_values() {
        let mut syntax = SyntaxTrees::new(SourceId(21));
        let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
            name: Identifier::generated("Unrestricted"),
            ..Default::default()
        }));
        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let symbol_domain = SymbolId::from_zero_based(1);
        resolved.bind_item_symbol(&dense, domain_item, symbol_domain);
        let counts = syntax.table_counts();
        let typed = TypedSideTable::from_counts(TypedSideTableCounts {
            expression_count: counts.expression_count,
            type_reference_count: counts.type_reference_count,
            item_count: counts.item_count,
            statement_count: counts.statement_count,
            symbol_count: 4,
        });
        let mut prepared = prepare_syntax_side_table(&syntax, &dense, &resolved, &typed);

        let layout_err = prepare_fixed_layouts_from_side_tables(
            &syntax,
            &dense,
            &resolved,
            &typed,
            &mut prepared,
            &test_target_facts(),
            &[(999, SpecId::from_zero_based(0))],
        )
        .expect_err("unknown data symbol must fail closed");
        assert!(
            layout_err[0]
                .message
                .contains("has no closed data declaration")
        );

        let access_err = prepare_domain_access_plans_from_side_tables(
            &syntax,
            &dense,
            &resolved,
            &typed,
            &mut prepared,
            &[(
                symbol_domain.raw(),
                SpecId::from_zero_based(0),
                BuildTimeValue::Unit,
            )],
        )
        .expect_err("domain without access_policy must fail closed");
        assert!(
            access_err[0]
                .message
                .contains("has no policy-governed domain declaration")
        );

        // Compound BuildTimeValue round-trip into PreparedSideTable.
        let case_id = build_time_value_to_prepared_const(
            &mut prepared,
            &BuildTimeValue::Case {
                variant: Box::from("symbol:42"),
                payload: Vec::new(),
            },
        )
        .expect("ordinary case should be retained");
        let Some(PreparedConstValue::EvaluatedRef { index }) = prepared.const_value(case_id) else {
            panic!("a case spelling cannot issue a SymbolId");
        };
        assert!(
            matches!(prepared.payload(index), Some(PreparedPayload::Case { variant, .. }) if variant.as_ref() == "symbol:42")
        );
        let record_id = build_time_value_to_prepared_const(
            &mut prepared,
            &BuildTimeValue::Struct {
                type_name: Box::from("Pair"),
                fields: vec![
                    (Box::from("x"), BuildTimeValue::Int(1)),
                    (Box::from("y"), BuildTimeValue::Bool(true)),
                ],
            },
        )
        .expect("struct value should encode");
        assert!(prepared.const_value(record_id).is_some());
        let array_id = build_time_value_to_prepared_const(
            &mut prepared,
            &BuildTimeValue::Array(vec![BuildTimeValue::Int(7), BuildTimeValue::Int(8)]),
        )
        .expect("array value should encode");
        assert_eq!(
            prepared.const_array_element(array_id, 1),
            Some(PreparedConstValue::Int(8))
        );
        let text = BuildTimeValue::Text(b"embedded,other=i:7}\xff".to_vec());
        let compound = BuildTimeValue::Struct {
            type_name: "Bytes".into(),
            fields: vec![
                ("first".into(), text),
                ("last".into(), BuildTimeValue::Int(19)),
            ],
        };
        let record = build_time_value_to_prepared_const(&mut prepared, &compound).unwrap();
        assert_eq!(
            prepared.const_record_field(record, "last"),
            Some(PreparedConstValue::Int(19))
        );
        assert_eq!(prepared.const_record_field(record, "other"), None);
        let Some(PreparedConstValue::EvaluatedRef { index }) =
            prepared.const_record_field(record, "first")
        else {
            panic!("expected a retained byte payload")
        };
        assert!(matches!(prepared.payload(index),
            Some(PreparedPayload::Bytes(bytes)) if &bytes[..] == b"embedded,other=i:7}\xff"));

        prepare_constants_from_side_tables(
            &syntax,
            &dense,
            &resolved,
            &typed,
            &mut prepared,
            ConstantProviderInputs::default(),
        )
        .expect("a unit without constants still validates");
    }
}
