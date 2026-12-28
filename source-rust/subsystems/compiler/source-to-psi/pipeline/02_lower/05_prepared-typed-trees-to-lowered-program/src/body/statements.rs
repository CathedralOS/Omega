// We define Stage 05's closed `Body`, `Statement`, assembly-graph block, `ArmGuard`, and `Target` control-flow IR types.

use std::sync::Arc;

use super::{CaseSelector, Expression, ExpressionKind, ValueType};
use crate::SourceOrigin;
use semantic_vocabulary::{CrashCause, Proposition};

/// A machine body: slot types (formals first, then locals in binding order)
/// and its statements in authored order.
#[derive(Debug, Clone, PartialEq)]
pub struct Body {
    pub assembly_target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub assembly_verbatim: bool,
    pub slots: Arc<[ValueType]>,
    pub statements: Arc<[Statement]>,
    pub has_selected_call: bool,
}

impl Body {
    /// Split off a typed local match whose join has an identity continuation.
    /// All arms still supply the common result, including Unit. Only the exact
    /// result may be forwarded, with no intervening work, conversion or discard.
    /// Use the same decision for cycle discovery and for lowering backedges.
    pub(crate) fn split_forwarded_match(&self) -> (&[Statement], Option<&Expression>) {
        let all = self.statements.as_ref();
        let (prefix, value) = match all {
            [
                prefix @ ..,
                Statement::Bind { slot, value },
                Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Value(result),
                    ..
                },
            ] if matches!(result.kind, ExpressionKind::Slot(returned) if returned == *slot)
                && value.result.is_some()
                && result.result == value.result =>
            {
                (prefix, value)
            }
            [
                prefix @ ..,
                Statement::Evaluate {
                    expression,
                    discards_result: false,
                },
            ]
            | [
                prefix @ ..,
                Statement::Evaluate {
                    expression,
                    discards_result: false,
                },
                Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Unit,
                    ..
                },
            ] if expression.result.is_none() => (prefix, expression),
            _ => return (all, None),
        };
        if matches!(value.kind, ExpressionKind::Match { .. }) {
            (prefix, Some(value))
        } else {
            (all, None)
        }
    }
}

#[allow(dead_code)] // Some IR variants are lowered by `lower/` and awaiting `side_table_lowering` wiring.
#[derive(Debug, Clone, PartialEq)]
pub enum Statement {
    /// Reserve this region's private register slot. Its first write supplies its value.
    AssemblyRegister { slot: usize },
    /// The catalog supplies the operation's service authority (if any). Its
    /// source identity contributes to the caller's reach and the same applied
    /// service owns the published register/port/control operation.
    RegisterAccess {
        operation: language_core::inline_assembly::AsmRegisterOperation,
        inputs: Arc<[Expression]>,
        /// Compiler-sealed entry-stub machine targeted by `ModelSpecificEntryWrite` (`wrmsr` for `IA32_LSTAR`).
        entry_target: Option<semantic_vocabulary::MachineId>,
        source_service: Option<semantic_vocabulary::ServiceReachId>,
        service: Option<semantic_vocabulary::ServiceId>,
        source: SourceOrigin,
    },
    /// Load (`lgdt`) or store (`sgdt`) the 10-byte global descriptor table
    /// register through a checked `[u8; 10]` borrow under `MachineControl`.
    GlobalDescriptorTable {
        operation: language_core::inline_assembly::AsmGlobalDescriptorTableOperation,
        operand: Expression,
        access: language_core::ReferenceAccess,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
        source: SourceOrigin,
    },
    /// Save (`fxsave64`) or restore (`fxrstor64`) the 512-byte 16-byte-aligned
    /// x86-64 FPU/SSE/MXCSR state through a checked `[u8; 512]` borrow (`reaches none`).
    FxState {
        operation: language_core::inline_assembly::AsmFxStateOperation,
        operand: Expression,
        access: language_core::ReferenceAccess,
        source: SourceOrigin,
    },
    /// Non-local x86-64 privilege-transition exit (`iretq` or `sysret`/`sysretq`)
    /// under `MachineControl + InterruptControl`.
    PrivilegeExit {
        kind: language_core::inline_assembly::AsmPrivilegeExitKind,
        operands: Arc<[Expression]>,
        frame: Option<(Expression, language_core::ReferenceAccess)>,
        restored_registers: Option<(Expression, language_core::ReferenceAccess)>,
        source_machine_control: semantic_vocabulary::ServiceReachId,
        machine_control: semantic_vocabulary::ServiceId,
        source_interrupt_control: semantic_vocabulary::ServiceReachId,
        interrupt_control: semantic_vocabulary::ServiceId,
        source: SourceOrigin,
    },
    /// Transfer to the next assembly block. Its predicates refer to the
    /// incoming slots in order; lowering binds them to the actual edge.
    AssemblyAdjacent {
        slots: Arc<[(usize, language_core::inline_assembly::AsmRegisterView)]>,
        requires: Arc<[Proposition]>,
        label: std::sync::Arc<str>,
        source: SourceOrigin,
    },
    /// Checked assembly CFG (`asm machine`). Block
    /// `requires` and `ensures` propositions use `scalar_clause_slots`
    /// (`ValueId(k + 1)`) and `structural_clause_slots` (`PlaceId(k + 1)`).
    AssemblyGraph {
        hardware_entry: Option<language_core::inline_assembly::AssemblyHardwareEntry>,
        scratch_slots: Arc<[usize]>,
        hardware_registers: Arc<[(usize, language_core::inline_assembly::AsmRegisterView)]>,
        scalar_clause_slots: Arc<[usize]>,
        structural_clause_slots: Arc<[usize]>,
        result_type: Option<ValueType>,
        blocks: Arc<[AssemblyGraphBlock]>,
        source: SourceOrigin,
    },
    /// Evaluate `value` and bind `slot` to it: a local's initializer, or an
    /// assignment of a whole value, which rebinds the slot. A scalar slot
    /// names the value from then on; a record slot names the fresh root that
    /// holds the assigned value, which is how the current pipeline lowers
    /// `r = other;` on a record local. Every arm completes the machine, so
    /// the statements of a body lie on one spine and a slot has one binding
    /// at each of them.
    Bind { slot: usize, value: Expression },
    /// Save the address of a borrowed dispatch subject or captured borrow operand
    /// before later operands run. When borrowing a plain scalar slot directly,
    /// `home` carries the scalar's storage identity so lowering allocates a home.
    Observe {
        slot: usize,
        value: Expression,
        home: Option<std::sync::Arc<str>>,
    },
    /// Capture an existing reference binding without reading or copying its
    /// referent. Both slots retain the same storage and access authority.
    CaptureReference { slot: usize, original: usize },
    /// `let x [erased]: T = term;`: the slot names `term` and nothing is
    /// evaluated. contracts.md, "Explicit erased bindings": the binding "may
    /// supply proof computation or static authorization; it cannot determine
    /// runtime data or control." `term` is a literal or a slot, the forms
    /// with no formation condition of their own (contracts.md, "Total
    /// arithmetic": "Exact operations discharge representability before
    /// formation"); the reader refuses any other initializer.
    Witness { slot: usize, term: Expression },
    /// `let x: T;`: a local declared without an initializer.
    ///
    /// A data local is zero-established: its storage holds the zero
    /// representation, a record's scalar fields zero and a sum its first
    /// declared case with a zeroed payload
    /// (`wiki/spec/language/data_and_literals.md`: "The ordinary zero
    /// representation of a sum selects the first declared case and a
    /// recursively zeroed payload."). It is an established value when the
    /// zero satisfies the type's `requires`; otherwise the type is gated
    /// and the storage may not be observed before a store establishes it
    /// (`wiki/spec/language/dependent_values.md`: "If zero satisfies the
    /// default domain, the value is zero-constructible. Otherwise the type
    /// is gated: construction or checked qualification must establish the
    /// domain before observation.").
    ///
    /// A scalar local is zero-constructed by the same rule
    /// (`local-without-initializer`): its storage holds zero, which is an
    /// established value because every scalar type served here (`i8`..`u64`,
    /// `bool`) admits zero. A constrained scalar type is refused by the
    /// reader, so no gated scalar reaches lowering. A scalar slot declared
    /// this way is a storage home, not an SSA value: it is written by
    /// `Store` with an empty path and read through its place.
    ///
    /// `home` is, for a scalar slot, the text identity of its type as the
    /// typed trees render it. Terminal Psi declares the primitive type of
    /// such a home with an interned text identity, as it does a record's
    /// (`RecordType::identity`); lowering copies it there and nothing
    /// compares it. A record slot has `None`: its `RecordType` holds its own.
    Declare {
        slot: usize,
        home: Option<std::sync::Arc<str>>,
        source: SourceOrigin,
    },
    /// End the nominal wrapper at a complete consuming pattern. The following
    /// field bindings transfer its components under ordinary ownership rules.
    Decompose { subject: Expression },
    ProveCase {
        subject: Expression,
        case: usize,
        decompose: bool,
    },
    /// Capture the existing destination expression as a place, then evaluate
    /// `value` and store it there. Field and index expressions retain the
    /// same meaning as in a read or loan; no second destination path exists.
    /// `wiki/spec/language/state_contracts.md`: "Assignments first capture
    /// their destination place ... They then evaluate the right-hand side".
    /// A destination made of a slot and fields has nothing to evaluate.
    Store {
        /// The primitive storage identity when this use requires an owned scalar
        /// slot to occupy one place from its binding through a control-flow join.
        slot_home: Option<std::sync::Arc<str>>,
        destination: Expression,
        value: Expression,
        source: SourceOrigin,
    },
    /// Evaluate once for effect. The source marker permits discarding a normal
    /// result; a checked non-returning evaluation produces no result to discard.
    Evaluate {
        expression: Expression,
        discards_result: bool,
    },
    /// `transition subject { S::A { .. } -> x  S::B -> y  _ -> z }` over a
    /// sum: the subject is observed once and exactly the selected arm runs
    /// (`wiki/spec/language/patterns.md`: "A dispatch evaluates its subject
    /// once, tests alternatives in authored order, and executes only the
    /// selected arm."). Every arm completes the machine, so nothing follows
    /// the statement. `subject` names storage and is not copied. Each arm is
    /// a case position and its optional field test. Repeated cases retain
    /// authored order; `default` takes both unnamed tags and failed field
    /// tests. A case with no complete alternative or fallback is an error that
    /// lowering reports where it builds the terminator.
    Dispatch {
        subject: Expression,
        arms: Arc<[(CaseSelector, Target, SourceOrigin)]>,
        default: Option<(Target, SourceOrigin)>,
        source: SourceOrigin,
    },
    /// An arm that completes the current invocation.
    Arm {
        guard: ArmGuard,
        target: Target,
        source: SourceOrigin,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub struct AssemblyGraphBlock {
    pub label: std::sync::Arc<str>,
    pub requires: Arc<[Proposition]>,
    /// The register slot this block's `terminates by` clause ranks its loop by.
    pub ranking: Option<usize>,
    pub statements: Arc<[Statement]>,
    pub ensures: Arc<[Proposition]>,
    pub exit: AssemblyGraphExit,
    pub source: SourceOrigin,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssemblyGraphExit {
    Fallthrough,
    Jump(usize),
    ZeroFlag {
        zf_slot: usize,
        target: usize,
        when_set: bool,
    },
    Return,
    PrivilegeExit,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ArmGuard {
    Always,
    When(Expression),
    /// The checker must prove the condition on all remaining arrivals.
    Final(Expression),
}

impl ArmGuard {
    pub fn condition(&self) -> Option<&Expression> {
        match self {
            Self::Always => None,
            Self::When(condition) | Self::Final(condition) => Some(condition),
        }
    }

    pub fn closes_dispatch(&self) -> bool {
        !matches!(self, Self::When(_))
    }
}

/// What an arm completes the machine with.
#[derive(Debug, Clone, PartialEq)]
pub enum Target {
    /// Return the value established in an assembly register. Target admission
    /// checks that the selected calling plan returns its scalar in this view.
    #[allow(dead_code)] // Lowered by `lower/`; awaiting `side_table_lowering` wiring.
    AssemblyReturn(language_core::inline_assembly::AsmRegisterView, Expression),
    /// A value, or a terminal call whose result completes the machine.
    Value(Expression),
    /// Unit completion (`{}` arm).
    Unit,
    /// A crash with its cause: a no-successor exit, not a completion.
    /// `wiki/spec/terminal-psi/calls_and_outcomes.md`: "`Trap` and `Abort`
    /// are closed causes on distinct no-successor terminators."
    Crash(CrashCause),
}
