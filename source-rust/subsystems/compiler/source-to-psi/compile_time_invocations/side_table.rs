//! Additive side-table entry point for `compile_time_invocations/`.
//!
//! Coordinates `constants::side_table`, `fixed_layouts::side_table`,
//! `domain_access_plans::side_table`, and `calls::side_table` over frozen
//! `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable, &PreparedSideTable)`
//! without touching legacy `TypedTrees`.

use diagnostics::{Diagnostic, DriverRefusalKind};
use layout_plans::LayoutTargetFacts;
use prepared_source::side_table::PreparedSideTable;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::TypedSideTable;

use super::calls::side_table::{SideTablePlannedInvocation, plan_calls_from_side_tables};
use super::constants::side_table::{
    SideTableEvaluatedConstant, evaluate_constants_from_side_tables,
};
use super::domain_access_plans::side_table::{
    SideTableDomainAccessDemand, discover_domain_access_plans_from_side_tables,
};
use super::fixed_layouts::side_table::{
    SideTableLayoutDemand, discover_fixed_layouts_from_side_tables,
};

pub use super::calls::side_table::lower_side_table_invocation as lower_invocation_from_side_tables;
pub use super::domain_access_plans::side_table::decode_returned_access_plan_from_side_tables as decode_access_plan_from_side_tables;
pub use super::fixed_layouts::side_table::validate_returned_layout_from_side_tables as validate_layout_from_side_tables;

/// Borrowed frozen frontend syntax and Stage 02–04 additive side-tables.
#[derive(Clone, Copy)]
pub struct SideTableContext<'a> {
    pub syntax: &'a SyntaxTrees,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
    pub prepared: &'a PreparedSideTable,
}

/// Complete compile-time evaluation inventory produced directly from additive side-tables.
pub struct SideTableEvaluatedValues {
    pub constants: Vec<SideTableEvaluatedConstant>,
    pub fixed_layouts: Vec<SideTableLayoutDemand>,
    pub domain_access_plans: Vec<SideTableDomainAccessDemand>,
    pub planned_calls: Vec<SideTablePlannedInvocation>,
}

/// Evaluates and discovers all compile-time constants, fixed-layout schemas,
/// domain access-plan demands, and closed call targets directly from additive
/// side-tables without reading `TypedTrees`.
pub fn evaluate_demanded_values_from_side_tables(
    context: &SideTableContext<'_>,
    target: &LayoutTargetFacts,
) -> Result<SideTableEvaluatedValues, Vec<Diagnostic>> {
    if !context.prepared.is_ok() {
        return Err(context
            .prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed)
            })
            .collect());
    }

    let constants = evaluate_constants_from_side_tables(context)?;
    let fixed_layouts = discover_fixed_layouts_from_side_tables(context, target)?;
    let domain_access_plans = discover_domain_access_plans_from_side_tables(context);
    let planned_calls = plan_calls_from_side_tables(context);

    Ok(SideTableEvaluatedValues {
        constants,
        fixed_layouts,
        domain_access_plans,
        planned_calls,
    })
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
        BinaryOperator, ExpressionHandle, ExpressionNode, StaticMachineArgument,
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
    use crate::compile_time_invocations::domain_access_plans::side_table::{
        SideTableIssuanceRule, decode_returned_access_plan_from_side_tables,
    };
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
        let mul_expr = syntax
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
            initializer: mul_expr,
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
            cleanup_selection: None,
            requires_facts: HandleSpan::empty(),
            members: HandleSpan::from_parts(member_first, 2),
        }));

        // domain Sealed::Packet access SealPolicy;
        let domain_target_ref = syntax.type_references.insert_unit();
        let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
            name: Identifier::generated("Sealed"),
            target_type: domain_target_ref,
            access_policy: Some(Box::new(StaticMachineArgument {
                path: Box::from([Identifier::generated("SealPolicy")]),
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
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee: ExpressionHandle::invalid(),
                    receiver: ExpressionHandle::invalid(),
                    target: Identifier::generated("helper"),
                    target_is_static: false,
                    lifetime_arguments: Box::new([]),
                    machine_arguments: Box::new([]),
                    arguments: HandleSpan::empty(),
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                })));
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
        let sym_const = SymbolId::from_zero_based(1);
        let sym_data = SymbolId::from_zero_based(2);
        let sym_domain = SymbolId::from_zero_based(3);
        let sym_helper = SymbolId::from_zero_based(4);
        let sym_main = SymbolId::from_zero_based(5);

        resolved.bind_item_symbol(&dense_index, const_item, sym_const);
        resolved.bind_item_symbol(&dense_index, data_item, sym_data);
        resolved.bind_item_symbol(&dense_index, domain_item, sym_domain);
        resolved.bind_item_symbol(&dense_index, helper_item, sym_helper);
        resolved.bind_item_symbol(&dense_index, main_item, sym_main);
        resolved.bind_expression_symbol(&dense_index, call_helper, sym_helper);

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

        let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
        assert!(prepared.is_ok());

        let context = SideTableContext {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
        };
        let evaluated =
            evaluate_demanded_values_from_side_tables(&context, &test_target_facts()).unwrap();

        // 1. Constants
        assert_eq!(evaluated.constants.len(), 1);
        assert_eq!(evaluated.constants[0].name, "COUNT");
        assert_eq!(evaluated.constants[0].value, PreparedConstValue::Uint(12));
        assert_eq!(
            evaluated.constants[0].build_time_value,
            Some(BuildTimeValue::Int(12))
        );

        // 2. Fixed layouts: reflection + returned LayoutPlan validation
        assert_eq!(evaluated.fixed_layouts.len(), 1);
        let packet_demand = &evaluated.fixed_layouts[0];
        assert_eq!(packet_demand.data_name, "Packet");
        assert_eq!(packet_demand.schema.fields.len(), 2);
        assert_eq!(packet_demand.schema.fields[0].byte_size, 4);
        assert_eq!(packet_demand.schema.fields[1].byte_size, 8);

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
        let validated_layout = validate_returned_layout_from_side_tables(
            &packet_demand.schema,
            &packet_demand.field_names,
            &returned_layout,
        )
        .unwrap();
        assert_eq!(validated_layout.byte_size, 16);
        assert_eq!(validated_layout.byte_alignment, 8);
        assert_eq!(validated_layout.entries.len(), 2);

        // 3. Domain access plans: discovery + returned plan decoding
        assert_eq!(evaluated.domain_access_plans.len(), 1);
        assert_eq!(evaluated.domain_access_plans[0].domain_name, "Sealed");
        assert_eq!(evaluated.domain_access_plans[0].policy_name, "SealPolicy");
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
            decode_returned_access_plan_from_side_tables(sym_domain.raw(), &returned_access)
                .unwrap();
        assert_eq!(
            decoded_plan.issuance,
            SideTableIssuanceRule::Only { route_count: 0 }
        );
        assert!(decoded_plan.allows_direct_read);
        assert!(!decoded_plan.allows_direct_write);

        // 4. Planned calls + source-free invocation lowering
        assert_eq!(evaluated.planned_calls.len(), 1);
        assert_eq!(evaluated.planned_calls[0].caller_symbol_id, sym_main.raw());
        assert!(matches!(
            evaluated.planned_calls[0].target,
            PreparedCallTarget::Machine { .. }
        ));
        let main_spec = prepared
            .find_monomorphic_specialization(sym_main.raw())
            .expect("main specialization registered");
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
        assert_eq!(decoded_plan.domain_symbol_id, sym_domain.raw());
    }
}
