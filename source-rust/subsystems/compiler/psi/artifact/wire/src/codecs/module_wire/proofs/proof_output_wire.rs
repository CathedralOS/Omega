// Wire record and enum codecs for `ProofOutputCall`, evidence arguments, proof outputs, and
// runtime call/result descriptors.

pub(crate) use psi_callable_encoding::signatures::Dispatch;

use super::super::super::super::wire_fields::{
    Id, Index, InvocationSite, List, Optional, Scalar, Text, U32, wire_enum, wire_record,
};
use terminal_psi::{
    EvidenceCallableTarget, ProofOutput, ProofOutputCall, ProofOutputEvidenceArgument,
    ProofOutputRuntimeCall, ProofOutputRuntimeResult,
};

wire_record! {
    Call: ProofOutputCall {
        caller: Id,
        ordinal: U32,
        target_identity: Index,
        static_requirement_dispatch: Optional<Dispatch>,
        runtime_result: Optional<RuntimeResult>,
        runtime_call: Optional<RuntimeCall>,
        evidence_arguments: List<EvidenceArgument>,
        outputs: List<Output>,
    }
    RuntimeCall: ProofOutputRuntimeCall { site: InvocationSite, target: CallableTarget }
    EvidenceArgument: ProofOutputEvidenceArgument {
        input_position: U32,
        callee_proposition: Id,
        source: Id,
        instantiated_proposition: Id,
    }
    Output: ProofOutput {
        output_position: U32,
        output_field: Text,
        callee_proposition: Id,
        callee_output: Optional<Id>,
        instantiated_proposition: Id,
        forwarded_input_position: Optional<U32>,
        output: Optional<Id>,
    }
}

wire_enum! {
    CallableTarget: EvidenceCallableTarget, "EvidenceCallableTarget" {
        1 => Machine(machine: Id),
        2 => Runtime { contract: Id, callee: Id },
    }
    RuntimeResult: ProofOutputRuntimeResult, "ProofOutputRuntimeResult" {
        0 => Unit,
        1 => Scalar(scalar: Scalar),
        2 => NoNormal,
        3 => Structural(structural_type: Id),
    }
}
