// Wire record and enum codecs for `TerminalTaskActivationDemand` and its frame, crossing, and
// runtime-selection tables.

use super::super::super::super::wire_fields::{
    Digest, Flag, Id, Index, List, Scalar, TaskPackage, U32, U64, wire_enum, wire_record,
};
use terminal_psi::{
    TerminalActivationOrigin, TerminalActivationStorage, TerminalPreparedActivationEntry,
    TerminalTaskActivationDemand, TerminalTaskCarryStorage, TerminalTaskFrame,
    TerminalTaskFrameCall, TerminalTaskFrameState, TerminalTaskLiveCarry,
    TerminalTaskResidentValue, TerminalTaskRuntimeSelection, TerminalTaskSignatureValue,
    TerminalTaskStartOperation, TerminalTaskSuspensionCrossing, TerminalTaskUnresolvedCall,
    TerminalTaskUnresolvedCallKind, TerminalTaskValueType,
};

wire_record! {
    Demand: TerminalTaskActivationDemand {
        origin: ActivationOrigin,
        report_fingerprint: U64,
        machine_callable_identity: Index,
        entry: Index,
        entry_report_fingerprint: U64,
        contract_report_fingerprint: U64,
        specialization_commitment: Digest,
        specialization_report_fingerprint: U64,
        may_suspend: Flag,
        may_block: Flag,
        cancellation_required: Flag,
        signature_arguments: List<SignatureValue>,
        signature_outcome: SignatureValue,
        root_frame: U64,
        frames: List<Frame>,
        crossings: List<Crossing>,
    }
    SignatureValue: TerminalTaskSignatureValue {
        value_type: ValueType,
        normalized_identity: Index,
        is_mutable: Flag,
    }
    RuntimeSelection: TerminalTaskRuntimeSelection {
        operation: StartOperation,
        requirement_callable_identity: Index,
        requirement_owner_path: Index,
        requirement_owner_package: TaskPackage,
        requirement_in_scope: Flag,
        authored_requirement_identity: Index,
        storage: ActivationStorage,
    }
    PreparedEntry: TerminalPreparedActivationEntry {
        preparation: Id,
        entry_machine: Id,
        storage: ActivationStorage,
    }
    Resident: TerminalTaskResidentValue { value_type: ValueType, normalized_identity: Index }
    LiveCarry: TerminalTaskLiveCarry {
        place: U64,
        value_type: U64,
        storage: CarryStorage,
        claims: List<U64>,
    }
    Crossing: TerminalTaskSuspensionCrossing {
        identity: U64,
        live_carry: List<LiveCarry>,
    }
    Frame: TerminalTaskFrame {
        identity: U64,
        machine_callable_identity: Index,
        entry: Index,
        may_suspend: Flag,
        states: List<FrameState>,
        calls: List<FrameCall>,
        unresolved_calls: List<UnresolvedCall>,
    }
    FrameState: TerminalTaskFrameState {
        state: Index,
        resident: List<Resident>,
        crossing_arguments: List<List<Resident>>,
    }
    FrameCall: TerminalTaskFrameCall { callee: U64 }
    UnresolvedCall: TerminalTaskUnresolvedCall {
        state: Index,
        statement_index: U32,
        call_ordinal: U32,
        kind: UnresolvedCallKind,
    }
}

wire_enum! {
    ValueType: TerminalTaskValueType, "TerminalTaskValueType" {
        0 => Unit,
        1 => Scalar(scalar: Scalar),
        2 => Structural(identity: Id),
    }
    CarryStorage: TerminalTaskCarryStorage, "TerminalTaskCarryStorage" {
        1 => Persistent,
        2 => Parameter,
        3 => Local,
        4 => CallArgument,
    }
    UnresolvedCallKind: TerminalTaskUnresolvedCallKind, "TerminalTaskUnresolvedCallKind" {
        1 => UnresolvedTarget,
        2 => NonCheckedSupply,
    }
    StartOperation: TerminalTaskStartOperation, "TerminalTaskStartOperation" {
        1 => Start,
        2 => TryStart,
    }
    ActivationOrigin: TerminalActivationOrigin, "TerminalActivationOrigin" {
        1 => TaskRuntime(selection: RuntimeSelection),
        2 => Caller(selection: PreparedEntry),
    }
    ActivationStorage: TerminalActivationStorage, "TerminalActivationStorage" {
        1 => Fixed,
        2 => Split,
    }
}
