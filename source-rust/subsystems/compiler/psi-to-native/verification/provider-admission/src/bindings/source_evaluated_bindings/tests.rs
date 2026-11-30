use super::{SAME_STACK_BYTES, SourceEvaluatedImportSettlement, prepare_source_evaluated_bindings};
use crate::NativeBoundaryRealization;
use build_providers::plans::{
    ProviderBinding, ProviderIdentityTable, ProviderPlan, ProviderPlanRow,
};
use std::collections::BTreeSet;

fn leaf_plan(binding: ProviderBinding, bytes: u64) -> ProviderPlan {
    let mut identities = ProviderIdentityTable::default();
    let requirement_identity = identities.intern("Leaves::output_string");
    ProviderPlan {
        name: "leaves".to_owned(),
        identities,
        rows: vec![ProviderPlanRow {
            method: "output_string".to_owned(),
            requirement_identity,
            declared_requirement_identity: requirement_identity,
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: bytes,
            binding,
        }],
        ..ProviderPlan::default()
    }
}

#[test]
fn authored_same_stack_bytes_replace_the_unmeasured_reserve() {
    let demanded = BTreeSet::from(["Leaves::output_string".to_owned()]);
    let identities = terminal_psi::TerminalIdentityTable::from(vec![
        String::new(),
        "Leaves::output_string".to_owned(),
    ]);
    for binding in [
        ProviderBinding::VtableField {
            table: "Protocol".to_owned(),
            field: "output_string".to_owned(),
            storage: Err("this control observes only same-stack demand".into()),
        },
        ProviderBinding::TableFunction {
            table: "BootServices".to_owned(),
            field: "output_string".to_owned(),
            storage: Err("this control observes only same-stack demand".into()),
        },
    ] {
        for (authored, expected) in [(4096, 4096), (64, 64), (0, SAME_STACK_BYTES)] {
            let plans = [leaf_plan(binding.clone(), authored)];
            let derived =
                prepare_source_evaluated_bindings(&plans, &demanded, &[], &identities).unwrap();
            let settlements = derived.settlements();
            let [row] = settlements.as_ref() else {
                panic!("expected one selected import")
            };
            let NativeBoundaryRealization::NormalizedForeignCall(stack) = row.realization else {
                panic!("expected a same-stack contribution");
            };
            assert_eq!(stack.bytes(), expected);
            let supplied = [SourceEvaluatedImportSettlement::new(
                row.provider_execution,
                stack,
            )];
            let replay =
                prepare_source_evaluated_bindings(&plans, &demanded, &supplied, &identities)
                    .unwrap();
            assert_eq!(replay.settlements().len(), 1);
            let competing = [plans[0].clone(), plans[0].clone()];
            let error =
                prepare_source_evaluated_bindings(&competing, &demanded, &supplied, &identities)
                    .unwrap_err();
            assert!(
                error[0]
                    .message
                    .contains("resolves to 2 selected import plans")
            );
        }
    }
}
