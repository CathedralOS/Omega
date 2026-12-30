// Opt-in diagnostic inventory for `aegraph` pass inputs and outputs. When the
// `dag-bytes` feature is enabled, we emit structured stderr trace lines
// (`DAGSTAGE1`, `DAGFUNC1`, `DAGPASS2`, `DAGFINAL1`, `DAGARGS2`) capturing the
// instruction roster, virtual-register census, operand reads/writes, and
// optional control-flow or call-contract evidence at stage entry, each function
// visit, and stage exit. Each visit allocates its own monotonic atomic serial
// and records its own instruction ordinals because instruction IDs can be
// renumbered between passes and independent functions can be optimized
// concurrently on different threads.

// Scope boundary: this module is pure observation — it never alters region
// admission, rewrite selection, or emitted instructions. Trace verification and
// cross-pass correspondence checks live offline in `byte_site_replay`, and
// call/execution-contract dumps are delegated to `invocations.rs`.
mod invocations;

use super::{
    Architecture, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    terminator_instruction,
};
use selected_instructions::{SelectedBlockId, SelectedInstructionPlan};
use std::fmt::Write;
use std::sync::atomic::{AtomicUsize, Ordering};

// Preserve the defining opcode even at an excluded site. This is only
// evidence for a later input. The roster still decides region admission.
fn record_opcode(site: u8, kind: &SelectedInstructionKind, calls: bool) -> bool {
    matches!(site, b'p' | b'c' | b'd' | b'r')
        || calls
            && (kind.call_target().is_some()
                || kind.is_indexed_load()
                || matches!(
                    kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                        | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
                        | SelectedInstructionKind::Load8 { .. }
                        | SelectedInstructionKind::Load16 { .. }
                        | SelectedInstructionKind::Load32 { .. }
                        | SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::SignExtendI8
                        | SelectedInstructionKind::SignExtendI16
                        | SelectedInstructionKind::SignExtendI32
                        | SelectedInstructionKind::Load8Frame { .. }
                        | SelectedInstructionKind::Load16Frame { .. }
                        | SelectedInstructionKind::Load32Frame { .. }
                        | SelectedInstructionKind::Load64Frame { .. }
                ))
        || matches!(
            kind,
            SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::BitwiseAndI64Mask { .. }
                | SelectedInstructionKind::ZeroExtendU8
                | SelectedInstructionKind::ZeroExtendU16
                | SelectedInstructionKind::ZeroExtendU32
        )
}

// Retain local addresses and outgoing frame opcodes and the slot geometry independently
// of the argument placement on the call contract.
fn frame_evidence(
    function: &SelectedFunction,
    kind: &SelectedInstructionKind,
    result: &mut String,
) -> bool {
    let Some(access) = kind.frame_slot_access() else {
        return false;
    };
    if let selected_instructions::FrameStorageSlotId::Local(id) = access.slot
        && (matches!(kind, SelectedInstructionKind::FrameAddress { .. })
            || matches!(
                id,
                selected_instructions::LocalStorageSlotId::Inlined { .. }
            ))
    {
        let mut slots = function
            .local_storage_slots
            .iter()
            .filter(|entry| entry.id == id);
        let entry = slots.next().expect("missing local slot");
        assert!(slots.next().is_none(), "duplicate local slot");
        write!(result, "{kind:?}#{}:{}", entry.byte_size, entry.alignment).unwrap();
        return true;
    }
    let selected_instructions::FrameStorageSlotId::Outgoing(id) = access.slot else {
        return false;
    };
    let mut slots = function
        .outgoing_arguments
        .iter()
        .filter(|entry| entry.id == id);
    let entry = slots.next().expect("missing outgoing slot");
    assert!(slots.next().is_none(), "duplicate outgoing slot");
    write!(
        result,
        "{kind:?}#{}:{}:{}",
        entry.abi_stack_byte_offset, entry.byte_size, entry.alignment
    )
    .unwrap();
    true
}

// Preserve the typed register census before any region rewrites. Include
// successor transfers, which are not instruction operands.
fn bindings(
    function: &SelectedFunction,
    sites: &str,
    ranges: Option<&super::MachineValueRanges>,
    calls: bool,
) -> String {
    use super::{EdgeRegister, successor_registers, terminator_successors};
    let control = std::env::var_os("OMEGA_DAG_CONTROL_FLOW").is_some()
        || std::env::var_os("OMEGA_DAG_CALLS").is_some();
    let mut result = String::new();
    for register in &function.virtual_registers {
        let interval = if let Some(ranges) = ranges
            && let super::VirtualRegisterOrigin::EntryParameter { source_value, .. } =
                register.origin
            && let Some(range) = ranges.parameter(source_value)
        {
            format!("{}:{}:{}", source_value.get(), range.min, range.max)
        } else {
            String::new()
        };
        write!(
            result,
            "{}~{}~{:?}~{:?}~{:?}~{:?}~{interval};",
            register.id.0,
            register.class.0,
            register.scalar_type,
            register.origin,
            register.definition_site,
            register.entry_fixed_view
        )
        .unwrap();
    }
    result.push('!');
    let mut roster = sites.split_terminator(',');
    for block in &function.blocks {
        for instruction in block
            .instructions
            .iter()
            .chain([terminator_instruction(&block.terminator)])
        {
            let site = roster.next().unwrap();
            let recorded = calls && frame_evidence(function, &instruction.kind, &mut result);
            if !recorded
                && (record_opcode(site.as_bytes()[0], &instruction.kind, calls)
                    || calls
                        && instruction.vreg_defs().any(|register| {
                            matches!(
                                function.virtual_registers[register.0 as usize].origin,
                                super::VirtualRegisterOrigin::AbiTransport { .. }
                            )
                        })
                    || matches!(
                        instruction.kind,
                        super::SelectedInstructionKind::CompareI64
                            | super::SelectedInstructionKind::CompareI64Zero
                            | super::SelectedInstructionKind::CompareI64Immediate { .. }
                            | super::SelectedInstructionKind::ConditionalBranchI64LessThan
                            | super::SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
                            | super::SelectedInstructionKind::ConditionalBranchU64LessThan
                            | super::SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                    ) && control)
            {
                write!(
                    result,
                    "{:?}",
                    super::byte_capture::Witness(instruction.kind, &function.payloads)
                )
                .unwrap();
            }
            result.push('~');
            for register in instruction.vreg_uses() {
                write!(result, "{},", register.0).unwrap();
            }
            result.push('~');
            for register in instruction.vreg_defs() {
                write!(result, "{},", register.0).unwrap();
            }
            result.push('~');
            for value in instruction.provenance.values_slice() {
                write!(result, "v{},", value.get()).unwrap();
            }
            for obligation in instruction.provenance.obligations_slice() {
                write!(result, "o{},", obligation.get()).unwrap();
            }
            result.push(';');
        }
    }
    result.push('!');
    let mut edges = String::new();
    for block in &function.blocks {
        if control {
            write!(
                edges,
                "{}~{}",
                block.id.0,
                terminator_instruction(&block.terminator).id.0
            )
            .unwrap();
        }
        for successor in terminator_successors(&block.terminator) {
            let start = result.len();
            successor_registers(successor, |role, register| {
                let access = match role {
                    EdgeRegister::Parameter | EdgeRegister::CaseParameter => 'd',
                    EdgeRegister::Argument | EdgeRegister::Case | EdgeRegister::Structural => 'u',
                };
                write!(result, "{access}{},", register.0).unwrap();
            });
            if control {
                // Frame the flat register walk by successor. Record ordinary
                // scalar transports independently of case and address reads.
                write!(
                    edges,
                    "~{}:{}:{}:",
                    successor.block.0,
                    successor.source_target.get(),
                    result.len() - start
                )
                .unwrap();
                for binding in &successor.bindings {
                    if let selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        write!(
                            edges,
                            "{},{},{},",
                            argument.0,
                            parameter.0,
                            binding.semantic.parameter.get()
                        )
                        .unwrap();
                    }
                }
            }
        }
        if control {
            edges.push(';');
        }
    }
    // Optional control-flow evidence is independent of region admission.
    // Emit all successors, including edges through settled blocks. A
    // conditional branch's first successor is its taken edge.
    if control {
        use selected_instructions::{SelectedSuccessor, SelectedTerminator as End};
        write!(
            result,
            "!flow2~{};",
            function.block_index(function.entry_block).unwrap()
        )
        .unwrap();
        let ordered = |sense: &str, less: &SelectedSuccessor, other: &SelectedSuccessor| {
            format!(
                "{sense},{},{}",
                function.block_index(less.block).unwrap(),
                function.block_index(other.block).unwrap()
            )
        };
        for block in &function.blocks {
            let branch = terminator_instruction(&block.terminator);
            // Read the terminator itself independently of the successor
            // walker. Keep targets in semantic (less, other) order.
            let shape = match &block.terminator {
                End::ConditionalBranchI64LessThan {
                    when_less,
                    when_not_less,
                    ..
                } => ordered("lt", when_less, when_not_less),
                End::ConditionalBranchI64GreaterOrEqual {
                    when_less,
                    when_not_less,
                    ..
                } => ordered("ge", when_less, when_not_less),
                End::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                } => ordered("ult", when_less, when_not_less),
                End::ConditionalBranchU64GreaterOrEqual {
                    when_less,
                    when_not_less,
                    ..
                } => ordered("uge", when_less, when_not_less),
                End::Jump { successor, .. } => {
                    format!("jump,{}", function.block_index(successor.block).unwrap())
                }
                End::ConditionalBranch {
                    when_nonzero: first,
                    when_zero: second,
                    ..
                }
                | End::ConditionalBranchZero {
                    when_zero: first,
                    when_nonzero: second,
                    ..
                }
                | End::ConditionalBranchU64LessOrEqual {
                    when_less_or_equal: first,
                    when_greater: second,
                    ..
                }
                | End::ConditionalBranchU64GreaterThan {
                    when_greater: first,
                    when_less_or_equal: second,
                    ..
                } => format!(
                    "pair,{},{}",
                    function.block_index(first.block).unwrap(),
                    function.block_index(second.block).unwrap()
                ),
                End::EliminateEmpty { .. }
                | End::InvokeNoNormal { .. }
                | End::OperationInvokeNoNormal { .. }
                | End::OperationTrap { .. }
                | End::Crash { .. }
                | End::PrivilegeExit { .. }
                | End::HostedExitProcess { .. }
                | End::Return { .. }
                | End::TailCall { .. } => "stop".into(),
            };
            write!(result, "{}~{shape}~", branch.id.0).unwrap();
            for successor in terminator_successors(&block.terminator) {
                write!(
                    result,
                    "{},",
                    function.block_index(successor.block).unwrap()
                )
                .unwrap();
            }
            if let Some(previous) = block.instructions.last() {
                write!(
                    result,
                    "~{}~{:?}~{:?}~{:?}",
                    previous.id.0,
                    previous.implicit_uses,
                    previous.implicit_defs,
                    previous.clobbers
                )
                .unwrap();
            } else {
                result.push_str("~~[]~[]~[]");
            }
            write!(
                result,
                "~{:?}~{:?}~{:?};",
                branch.implicit_uses, branch.implicit_defs, branch.clobbers
            )
            .unwrap();
        }
        result.push_str("!edges1;");
        result.push_str(&edges);
    }
    result.replace(' ', "")
}

fn next() -> usize {
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    SERIAL.fetch_add(1, Ordering::Relaxed)
}

#[test]
fn excluded_producers_supply_evidence_without_joining_the_region() {
    use super::byte_site_replay::Coverage;
    let registers = (0..3)
        .map(|index| format!("{index}~3~u64~ActivationOwner~None~None~;"))
        .collect::<String>();
    let read = |site: char, producer: &str, alternative: u64| {
        let mut coverage = Coverage::default();
        coverage.read(&format!(
            "DAGPASS2 1 X86_64 7 b0,{site}1,t2,p3,t4, {registers}!MaterializeI64{{value:Signed(0)}}~~0,~;{producer}~0,~1,~;~~~;CopyI64~1,~2,~;~~~;!u2,"
        ));
        coverage.read(&format!(
            "DAGBYTES5 X86_64 1 1 0 1 - 3![]!!3~CopyI64~1.3.Use,2.3.Def,~1~3~[]~[]~[]~;!1,!3~CopyI64~1.3.Use,2.3.Def,~0~3~[]~[]~[]~; rewrite 3 3 1/,0 0 Const({alternative})~1@5;input~0@0"
        ));
        assert_eq!(coverage.correspondence, [1, 0]);
    };
    for site in *b"bs" {
        for kind in [
            SelectedInstructionKind::CopyI64,
            SelectedInstructionKind::BitwiseAndI64Mask { width: 2 },
            SelectedInstructionKind::ZeroExtendU8,
            SelectedInstructionKind::ZeroExtendU16,
            SelectedInstructionKind::ZeroExtendU32,
        ] {
            assert!(record_opcode(site, &kind, false));
        }
        let site = char::from(site);
        read(site, "CopyI64", 0);
        assert!(std::panic::catch_unwind(|| read(site, "", 0)).is_err());
        assert!(std::panic::catch_unwind(|| read(site, "CopyI64", 1)).is_err());
    }
}

// In each function the terminator closes a block. Retain the stage-local
// instruction ID and all claimed operation IDs even for excluded sites.
fn roster(
    function: &SelectedFunction,
    classify: impl Fn(bool, SelectedBlockId, &SelectedInstruction) -> char,
) -> String {
    let mut sites = String::new();
    for block in &function.blocks {
        let settled = function
            .boundary_settlements
            .iter()
            .any(|row| row.block == block.id);
        let terminator = terminator_instruction(&block.terminator);
        for instruction in block.instructions.iter().chain([terminator]) {
            let kind = if std::ptr::eq(instruction, terminator) {
                't'
            } else {
                classify(settled, block.id, instruction)
            };
            write!(sites, "{kind}{}", instruction.id.0).unwrap();
            for operation in instruction.provenance.operations_slice() {
                write!(sites, ".{}", operation.get()).unwrap();
            }
            sites.push(',');
        }
    }
    sites
}

pub(crate) struct Stage(usize); // Serial number of the entry `DAGSTAGE1` snapshot, paired with `finish`.

impl Stage {
    pub(crate) fn begin(plan: &SelectedInstructionPlan) -> Self {
        Self(snapshot(plan, None))
    }

    pub(crate) fn finish(self, plan: &SelectedInstructionPlan) {
        snapshot(plan, Some(self.0));
    }
}

// Function-level optimizer tests have no enclosing program plan. Capture
// both real instruction rosters so their traces exercise the full audit.
#[cfg(test)]
pub(super) fn function_snapshot(
    architecture: Architecture,
    function: &SelectedFunction,
    input: Option<usize>,
) -> usize {
    let serial = next();
    let owner = input.unwrap_or(serial);
    let instructions: usize = function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    eprintln!("DAGSTAGE1 {serial} {owner} {architecture:?} {instructions} 1");
    record_function(serial, function);
    serial
}

fn record_function(serial: usize, function: &SelectedFunction) -> String {
    let machine = function.machine.get();
    let sites = roster(function, |_, _, _| 'i');
    eprintln!("DAGFUNC1 {serial} {machine} {sites}");
    sites
}

fn snapshot(plan: &SelectedInstructionPlan, input: Option<usize>) -> usize {
    let serial = next();
    let owner = input.unwrap_or(serial);
    let architecture = plan.target.architecture;
    let instructions = plan.instruction_count();
    let functions = plan.functions.len();
    eprintln!("DAGSTAGE1 {serial} {owner} {architecture:?} {instructions} {functions}");
    let calls = invocations::enabled();
    if input.is_none() && calls {
        invocations::input(plan, serial);
    }
    if input.is_none() && std::env::var_os("OMEGA_DAG_CALLS").is_some() {
        arguments(plan, serial);
    }
    // The final call declaration can refer to a reused register. Do
    // not try to find its writer by reusing the last visit's numbering.
    let final_operands = calls
        && input.is_some()
        && std::env::var_os("OMEGA_DAG_FINAL_OPERANDS").is_some_and(|value| value == "1");
    for function in &plan.functions {
        let sites = record_function(serial, function);
        if final_operands {
            let machine = function.machine.get();
            let operands = bindings(function, &sites, None, true);
            eprintln!("DAGFINAL1 {serial} {machine} {operands}");
        }
        if calls {
            invocations::selected(plan, serial, function);
        }
    }
    serial
}

pub(super) fn bypass(arch: Architecture, function: &SelectedFunction, reason: char) {
    let serial = next();
    let machine = function.machine.get();
    let sites = roster(function, |_, _, _| reason);
    if invocations::enabled() {
        invocations::visit(serial, function);
    }
    eprintln!("DAGPASS2 {serial} {arch:?} {machine} {sites} !!");
}

pub(super) fn inventory(
    arch: Architecture,
    function: &SelectedFunction,
    ranges: Option<&super::MachineValueRanges>,
    admitted: impl Fn(SelectedBlockId, &SelectedInstruction) -> bool,
) -> usize {
    let sites = roster(function, |settled, block, instruction| {
        if settled {
            return 's';
        }
        if !admitted(block, instruction) {
            return 'b';
        }
        let reads = matches!(instruction.kind, SelectedInstructionKind::SelectI64 { .. });
        match (reads, instruction.clobbers.is_empty()) {
            (true, true) => 'r',
            (true, false) => 'd',
            (false, true) => 'p',
            (false, false) => 'c',
        }
    });
    let serial = next();
    let machine = function.machine.get();
    let calls = invocations::enabled();
    if calls {
        invocations::visit(serial, function);
    }
    let operands = bindings(function, &sites, ranges, calls);
    eprintln!("DAGPASS2 {serial} {arch:?} {machine} {sites} {operands}");
    serial
}

// Use the execution contract before structural rewriting. In particular,
// recover the caller's parameter from the checked argument, not the
// register that an inline expansion subsequently chose to read.
fn arguments(plan: &SelectedInstructionPlan, serial: usize) {
    use terminal_psi::execution::callable_reach::CallableInvocationTarget;

    let mut total = 0;
    let mut recorded = 0;
    let mut rows = String::new();
    let Some(execution) = plan.contracts.execution() else {
        eprintln!("DAGARGS2 {serial} unavailable");
        return;
    };
    let calls = &execution.callable_invocations().invocations;
    for call in calls {
        let invocation = &call.invocation;
        total += invocation.scalar_arguments.len();
        let (Some(operation), CallableInvocationTarget::Machine(target)) =
            (invocation.operation, &invocation.target)
        else {
            continue;
        };
        let (Some(caller), Some(callee)) = (
            plan.contracts.function_abi(call.caller),
            plan.contracts.function_abi(*target),
        ) else {
            continue;
        };
        if !matches!(
            execution
                .callable_invocations()
                .operation(call.caller, operation),
            Ok(Some(_))
        ) || call.selected_machines != [*target]
            || invocation.scalar_arguments.len() != callee.scalar_parameters.len()
        {
            continue;
        }
        for (slot, (&actual, formal)) in invocation
            .scalar_arguments
            .iter()
            .zip(callee.scalar_parameters.iter())
            .enumerate()
        {
            let Some(parameter) = caller
                .scalar_parameters
                .iter()
                .position(|entry| entry.value == actual)
            else {
                continue;
            };
            if caller.scalar_parameters[parameter].scalar_type != formal.scalar_type {
                continue;
            }
            let anchor = if calls
                .binary_search_by_key(target, |call| call.caller)
                .is_err()
            {
                "leaf".to_owned()
            } else {
                plan.function(*target)
                    .and_then(|function| entry_use(function, formal.value.get()))
                    .unwrap_or_else(|| "nested".to_owned())
            };
            write!(
                rows,
                "{},{},{},{slot},{},{parameter},{},{anchor},{:?};",
                call.caller.get(),
                operation.get(),
                target.get(),
                formal.value.get(),
                actual.get(),
                formal.scalar_type
            )
            .unwrap();
            recorded += 1;
        }
    }
    eprintln!(
        "DAGARGS2 {serial} {total} {recorded} {}",
        rows.replace(' ', "")
    );
}

// A nested inline can have the same operation and formal position as
// its parent. Record an entry use before any possible inner invocation.
// Only a consecutive prefix of copies and its first comparison qualify.
fn entry_use(function: &SelectedFunction, formal: u64) -> Option<String> {
    let block = function
        .blocks
        .get(function.block_index(function.entry_block)?)?;
    let count = block
        .instructions
        .iter()
        .take_while(|row| matches!(row.kind, SelectedInstructionKind::CopyI64))
        .count();
    let compare = block.instructions.get(count)?;
    if !matches!(
        compare.kind,
        SelectedInstructionKind::CompareI64Immediate { .. }
            | SelectedInstructionKind::CompareI64Zero
    ) {
        return None;
    }
    let source = compare.vreg_uses().next()?;
    let ordinal = block.instructions[..count].iter().position(|row| {
        row.vreg_defs().eq([source])
            && row.provenance.operations_slice().is_empty()
            && matches!(row.provenance.values_slice(), [value] if value.get() == formal)
    })?;
    Some(format!("{count}:{ordinal}:{:?}", compare.kind))
}

#[test]
fn invocation_evidence_retains_calls_load_widths_and_guard_offsets_at_excluded_sites() {
    use selected_instructions::SelectedCallTarget;
    use semantic_vocabulary::MachineId;
    for site in *b"bst" {
        for kind in [
            SelectedInstructionKind::WrappingSubtractI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(48),
            },
            SelectedInstructionKind::Load8Indexed,
            SelectedInstructionKind::Load16Indexed,
            SelectedInstructionKind::Load32Indexed,
            SelectedInstructionKind::Load64Indexed,
            SelectedInstructionKind::LoadIndexed {
                byte_offset: 4,
                byte_size: 4,
                scale: 2,
                signed: true,
            },
            SelectedInstructionKind::Load32 { byte_offset: 4 },
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Machine(MachineId::new(1).unwrap()),
            },
        ] {
            assert!(!record_opcode(site, &kind, false));
            assert!(record_opcode(site, &kind, true));
        }
    }
}
