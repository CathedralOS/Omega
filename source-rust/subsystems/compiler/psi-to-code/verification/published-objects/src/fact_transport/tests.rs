use super::backed_facts::{BackedNonExactFact, BackedNonExactKind};
use super::exact_tokens::{proof_key, reconcile_selected_exact_tokens};
use super::operands::{ExactDefinition, collect_field_reads};
use super::selected_tokens::{audit_selected_word, shifted_product, temporary_exact_result};
use super::*;
use legalized_operations::LegalizedScalarInstructionKind;
use operation_evidence::value_ranges::{MachineValueRanges, ValueOrder, ValueRange};
use selected_instructions::SelectedInstructionKind;
use semantic_vocabulary::{BlockId, ContractId, EdgeId, IntegerSign, IntegerType, ScalarType};
use semantic_vocabulary::{IntegerValue, Proposition, ScalarTerm};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{
    Block, BoundaryParameterKind, ContractClause, MachineContract, Operation,
    ProofEvidenceEnvelope, RegisterTargetApplicability, TerminalMachine, TerminalMachineResult,
    TerminalModule, Terminator, ValueDeclaration,
};
use terminal_psi::{OperationKind, StructuralPathSegment};

fn unsigned_u64() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
}

fn u64_scalar() -> ScalarType {
    ScalarType::Integer(unsigned_u64())
}

pub(super) fn sample_terminal_module_with_contract()
-> (TerminalModule, MachineId, ValueId, ValueId, ValueId) {
    let machine_id = MachineId::new(1).unwrap();
    let index_parameter = ValueId::new(1).unwrap();
    let length_parameter = ValueId::new(2).unwrap();
    let result_value = ValueId::new(3).unwrap();
    let entry_block = BlockId::new(1).unwrap();

    let index_term = ScalarTerm::Value {
        id: index_parameter,
        scalar_type: u64_scalar(),
    };
    let length_term = ScalarTerm::Value {
        id: length_parameter,
        scalar_type: u64_scalar(),
    };
    let bound_100 = ScalarTerm::Integer {
        value: IntegerValue::Unsigned(100),
        scalar_type: unsigned_u64(),
    };
    let result_term = ScalarTerm::Value {
        id: result_value,
        scalar_type: u64_scalar(),
    };

    let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
    contract.parameters = vec![
        ValueDeclaration {
            id: index_parameter,
            scalar_type: u64_scalar(),
            qualifications: Default::default(),
            secrecy: Default::default(),
        },
        ValueDeclaration {
            id: length_parameter,
            scalar_type: u64_scalar(),
            qualifications: Default::default(),
            secrecy: Default::default(),
        },
    ];
    contract.parameter_order = vec![BoundaryParameterKind::Scalar, BoundaryParameterKind::Scalar];
    contract.result = TerminalMachineResult::Scalar(ValueDeclaration {
        id: result_value,
        scalar_type: u64_scalar(),
        qualifications: Default::default(),
        secrecy: Default::default(),
    });
    contract.requires.push(Proposition::LessOrEqual(
        index_term.clone(),
        bound_100.clone(),
    ));
    contract
        .requires
        .push(Proposition::LessThan(index_term, length_term));
    contract.ensures.push(ContractClause {
        obligation: ObligationId::new(1).unwrap(),
        proposition: Proposition::LessOrEqual(result_term, bound_100),
    });

    let machine = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: machine_id,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: entry_block,
        blocks: vec![Block::plain(
            entry_block,
            Vec::new(),
            Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: index_parameter,
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into(),
        contract,
    };

    let mut module = TerminalModule::for_entry(machine_id);
    module.machines.push(machine);
    (
        module,
        machine_id,
        index_parameter,
        length_parameter,
        result_value,
    )
}

mod accounting;
mod backed_facts;
mod exact_tokens;
mod operands;
mod ranges;
