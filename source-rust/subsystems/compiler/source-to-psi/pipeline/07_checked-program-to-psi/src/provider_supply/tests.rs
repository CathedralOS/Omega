use super::validation::{names_requirement, unplanned_demands};
use super::*;
use crate::DeclaredRequirementApplication;
use provider_choice_inputs::{
    ProviderApplicationId, ProviderSelectionIdentity, ProviderSelectionSubject,
};
use semantic_vocabulary::BoundaryMachineId;
use symbols::SymbolHandle;
use terminal_psi::TerminalModule;

#[test]
fn a_provider_for_one_receiver_does_not_supply_another_receiver_or_the_template() {
    let slot = SymbolHandle::from_parts(1, 1);
    let template = SymbolHandle::from_parts(2, 1);
    let reached = |instance, application| ReachedBoundaryRequirement {
        boundary: BoundaryMachineId::new(1).unwrap(),
        requirement: SymbolHandle::from_parts(instance, 1),
        slot,
        name: "Reading::total".into(),
        application,
    };
    let closed = |receiver: &str, callable: &str| {
        Some(DeclaredRequirementApplication {
            template,
            receiving_trait: receiver.into(),
            callable: callable.into(),
        })
    };
    let first = reached(3, closed("Reading<17>", "Reading<17>::total"));
    let second = reached(4, closed("Reading<29>", "Reading<29>::total"));
    let open = reached(2, None);
    let applied = |symbol, identity: &str| ProviderSelectionIdentity {
        symbol,
        application: ProviderApplicationId::from_parts(1, 1),
        applied: true,
        application_identity: Some(identity.into()),
        package: None,
        canonical_path: String::new(),
        authored_path: String::new(),
    };
    for subject in [
        ProviderSelectionSubject::BoundaryTrait(applied(slot, "Reading<17>")),
        ProviderSelectionSubject::BoundaryRequirement(applied(template, "Reading<17>::total")),
    ] {
        assert!(names_requirement(&subject, &first));
        assert!(!names_requirement(&subject, &second));
        assert!(!names_requirement(&subject, &open));
    }
}

#[test]
fn only_scheduled_activations_need_a_runtime_provider() {
    use terminal_psi::{
        TerminalActivationOrigin, TerminalActivationStorage, TerminalPreparedActivationEntry,
        TerminalTaskActivationDemand, TerminalTaskRuntimeSelection, TerminalTaskSignatureValue,
        TerminalTaskStartOperation, TerminalTaskValueType,
    };

    let mut module = TerminalModule::declarations();
    let entry = terminal_psi::TerminalIdentityIndex(1);
    let mut demand = TerminalTaskActivationDemand {
        origin: TerminalActivationOrigin::Caller(TerminalPreparedActivationEntry {
            preparation: BoundaryMachineId::new(1).unwrap(),
            entry_machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            storage: TerminalActivationStorage::Fixed,
        }),
        entry,
        machine_callable_identity: entry,
        report_fingerprint: 1,
        entry_report_fingerprint: 1,
        contract_report_fingerprint: 1,
        specialization_report_fingerprint: 1,
        specialization_commitment: [0; 32],
        may_suspend: true,
        may_block: false,
        cancellation_required: false,
        signature_arguments: Vec::new(),
        signature_outcome: TerminalTaskSignatureValue {
            value_type: TerminalTaskValueType::Unit,
            normalized_identity: entry,
            is_mutable: false,
        },
        root_frame: 1,
        frames: Vec::new(),
        crossings: Vec::new(),
    };
    module
        .execution
        .task_activation_demands
        .push(demand.clone());
    assert!(unplanned_demands(&module).is_empty());

    demand.origin = TerminalActivationOrigin::TaskRuntime(TerminalTaskRuntimeSelection {
        operation: TerminalTaskStartOperation::Start,
        requirement_callable_identity: entry,
        requirement_owner_path: entry,
        requirement_owner_package: None,
        requirement_in_scope: true,
        authored_requirement_identity: entry,
        storage: TerminalActivationStorage::Fixed,
    });
    module.execution.task_activation_demands.push(demand);
    assert!(!unplanned_demands(&module).is_empty());
}
