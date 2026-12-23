// Unit tests verifying that authored same-stack reserves override the 256 KiB
// default and that duplicate selected import plans reject.

use super::{SAME_STACK_BYTES, prepare_source_evaluated_bindings};
use crate::NativeBoundaryRealization;
use build_providers::plans::{
    EvaluatedBindingEvaluationDigest, EvaluatedBindingMaterializationDigest,
    EvaluatedBindingProducerClosureDigest, EvaluatedBindingReceipt, EvaluatedBindingUsage,
    EvaluatedForeignImport, ProviderBinding, ProviderIdentityTable, ProviderPlan, ProviderPlanRow,
    ServiceMethod,
};
use build_providers::selections::SelectedProviderPlanFacts;

fn leaf_plan(binding: ProviderBinding, bytes: u64) -> ProviderPlan {
    let mut identities = ProviderIdentityTable::default();
    let requirement_identity = identities.intern("Leaves::output_string");
    let mut plan = ProviderPlan {
        target: target::TargetProfile::WindowsX64.target_name().to_owned(),
        provider_type: "LeafWriter".into(),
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
    };
    let schema = std::sync::Arc::make_mut(&mut plan.schema.declaration);
    schema.trait_name = schema.identities.intern("Leaves");
    schema.methods.push(ServiceMethod {
        name: "output_string".into(),
        requirement_owner: "Leaves".into(),
        requirement_identity: schema.identities.intern("Leaves::output_string"),
        ..ServiceMethod::default()
    });
    plan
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
    let demanded = ["Leaves::output_string".to_owned()];
    let binding = import_binding();
    for (authored, expected) in [(4096, 4096), (64, 64), (0, SAME_STACK_BYTES)] {
        let selected = SelectedProviderPlanFacts::from_selected_plans(vec![leaf_plan(
            binding.clone(),
            authored,
        )])
        .unwrap();
        let derived = prepare_source_evaluated_bindings(&selected, &demanded).unwrap();
        let settlements = derived.settlements();
        let [row] = settlements.as_slice() else {
            panic!("expected one selected import")
        };
        let NativeBoundaryRealization::NormalizedForeignCall(stack) = row.realization else {
            panic!("expected a same-stack contribution");
        };
        assert_eq!(stack.bytes(), expected);
        let plan = &selected.plans()[0];
        assert!(std::ptr::eq(row.provider_plan, plan));
        assert_eq!(
            row.provider_execution.provider_plan_report_identity(),
            plan.report_fingerprint()
        );
        assert_eq!(
            stack.provider_plan_commitment().as_bytes(),
            *plan.identity_digest().as_bytes()
        );
        assert_eq!(
            Some(stack.requirement_identity()),
            selected.identities().index_of(&demanded[0])
        );
        let ProviderBinding::Import { evaluated } = &binding else {
            unreachable!()
        };
        let locator = evaluated.locator().identity_digest().as_bytes();
        assert_eq!(
            row.provider_execution
                .provider_execution_report_fingerprint(),
            super::nonzero(super::fnv1a(&[
                b"source-evaluated-import-fingerprint",
                demanded[0].as_bytes(),
                &locator
            ]))
        );
    }
}

#[test]
fn only_demanded_imports_are_prepared_and_duplicates_are_refused() {
    let selected =
        SelectedProviderPlanFacts::from_selected_plans(vec![leaf_plan(import_binding(), 64)])
            .unwrap();
    let ignored = prepare_source_evaluated_bindings(&selected, &["Leaves::other".into()]).unwrap();
    assert!(ignored.settlements().is_empty());
    let demanded = ["Leaves::output_string".to_owned()];
    let mut collected = super::collect_demanded_bindings(&selected, &demanded);
    collected
        .imports
        .extend(super::collect_demanded_bindings(&selected, &demanded).imports);
    let error = super::ensure_unique_demanded_imports(&collected.imports).unwrap_err();
    assert!(
        error[0]
            .message
            .contains("resolves to 2 selected import plans")
    );
}
