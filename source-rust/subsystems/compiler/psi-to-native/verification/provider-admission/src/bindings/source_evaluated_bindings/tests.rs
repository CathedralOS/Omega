use super::{SAME_STACK_BYTES, SourceEvaluatedImportSettlement, prepare_source_evaluated_bindings};
use crate::NativeBoundaryRealization;
use build_providers::plans::{
    EvaluatedBindingEvaluationDigest, EvaluatedBindingMaterializationDigest,
    EvaluatedBindingProducerClosureDigest, EvaluatedBindingReceipt, EvaluatedBindingUsage,
    EvaluatedForeignImport, ProviderBinding, ProviderIdentityTable, ProviderPlan, ProviderPlanRow,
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

fn import_binding() -> ProviderBinding {
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::PeByName {
            library: b"leaves.dll".to_vec(),
            export: b"output_string".to_vec(),
        },
        target::TargetProfile::WindowsX64,
    )
    .unwrap();
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let receipt = EvaluatedBindingReceipt::from_evaluation(
        None,
        "leaves::binding",
        &mut identities,
        EvaluatedBindingProducerClosureDigest::from_bytes([11; 32]).unwrap(),
        1,
        EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 1, 1, 1).unwrap(),
        EvaluatedBindingEvaluationDigest::from_bytes([12; 32]).unwrap(),
        1,
        EvaluatedBindingMaterializationDigest::from_bytes([13; 32]).unwrap(),
        locator.identity_digest(),
    )
    .unwrap();
    ProviderBinding::Import {
        evaluated: EvaluatedForeignImport::from_retained_evidence(locator, receipt).unwrap(),
    }
}

#[test]
fn authored_same_stack_bytes_replace_the_unmeasured_reserve() {
    let demanded = BTreeSet::from(["Leaves::output_string".to_owned()]);
    let identities = terminal_psi::TerminalIdentityTable::from(vec![
        String::new(),
        "Leaves::output_string".to_owned(),
    ]);
    let binding = import_binding();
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
            prepare_source_evaluated_bindings(&plans, &demanded, &supplied, &identities).unwrap();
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

#[test]
fn legacy_table_provider_bindings_are_refused() {
    let demanded = BTreeSet::from(["Leaves::output_string".to_owned()]);
    let identities = terminal_psi::TerminalIdentityTable::from(vec![
        String::new(),
        "Leaves::output_string".to_owned(),
    ]);
    for binding in [
        ProviderBinding::VtableField {
            table: "Protocol".to_owned(),
            field: "output_string".to_owned(),
            storage: Err("retired legacy vtable field".into()),
        },
        ProviderBinding::TableFunction {
            table: "BootServices".to_owned(),
            field: "output_string".to_owned(),
            storage: Err("retired legacy table function".into()),
        },
        ProviderBinding::VtableSlot { index: 1 },
    ] {
        let plans = [leaf_plan(binding, 0)];
        let error =
            prepare_source_evaluated_bindings(&plans, &demanded, &[], &identities).unwrap_err();
        assert!(
            error[0]
                .message
                .contains("legacy table binding for `Leaves::output_string` is retired"),
            "unexpected diagnostic: {}",
            error[0].message
        );
    }
}
