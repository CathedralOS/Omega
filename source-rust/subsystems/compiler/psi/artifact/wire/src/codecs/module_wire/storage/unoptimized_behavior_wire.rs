// Encodes and decodes unoptimized machine behavior records and their operation and crash-cause
// wire tags.

use super::super::super::super::wire_fields::{Id, InvocationSite, List, wire_enum, wire_record};
use semantic_vocabulary::CrashCause;
use terminal_psi::{UnoptimizedBehaviorOperation, UnoptimizedMachineBehavior};

// @Volatile: Unlike the 1-based tags in sibling storage codecs, `Operation` and `Cause` use
// 0-based discriminants; keep both tag tables synchronized with `encoding.md`.
wire_record! {
    Behavior: UnoptimizedMachineBehavior { machine: Id, operations: List<Operation> }
}

wire_enum! {
    Operation: UnoptimizedBehaviorOperation, "unoptimized semantic operation" {
        0 => Invocation { block: Id, site: InvocationSite, callee: Id },
        1 => BoundaryInvocation { block: Id, site: InvocationSite, boundary: Id },
        2 => InstructionService { block: Id, operation: Id, service: Id },
        3 => Crash { block: Id, cause: Cause },
        4 => NominalCleanup { block: Id, callee: Id },
    }
    Cause: CrashCause, "semantic crash cause" {
        0 => Trap,
        1 => Abort,
    }
}
