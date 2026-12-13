//! Opt-in inventory of the two selected plans and each graph invocation.
//! A visit names its own instruction ordinals. IDs can be renumbered between
//! passes, and independent functions can be optimized on different threads.
use super::{
    Architecture, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    terminator_instruction,
};
use selected_instructions::SelectedInstructionPlan;
use std::fmt::Write;
use std::sync::atomic::{AtomicUsize, Ordering};

// Preserve the defining opcode even at an excluded site. This is only
// evidence for a later input. The roster still decides region admission.
fn record_opcode(site: u8, kind: &SelectedInstructionKind) -> bool {
    matches!(site, b'p' | b'c' | b'd' | b'r')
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

// Preserve the typed register census before any region rewrites. Include
// successor transfers, which are not instruction operands.
fn bindings(
    function: &SelectedFunction,
    sites: &str,
    ranges: Option<&super::MachineValueRanges>,
) -> String {
    use super::{EdgeRegister, successor_registers, terminator_successors};
    let control = std::env::var_os("OMEGA_DAG_CONTROL_FLOW").is_some();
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
            if record_opcode(site.as_bytes()[0], &instruction.kind)
                || matches!(
                    instruction.kind,
                    super::SelectedInstructionKind::CompareI64Zero
                        | super::SelectedInstructionKind::CompareI64Immediate { .. }
                        | super::SelectedInstructionKind::ConditionalBranchI64LessThan
                        | super::SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
                ) && control
            {
                write!(result, "{:?}", instruction.kind).unwrap();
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
            for value in &instruction.provenance.values {
                write!(result, "v{},", value.get()).unwrap();
            }
            for obligation in &instruction.provenance.obligations {
                write!(result, "o{},", obligation.get()).unwrap();
            }
            result.push(';');
        }
    }
    result.push('!');
    for block in &function.blocks {
        for successor in terminator_successors(&block.terminator) {
            successor_registers(successor, |role, register| {
                let access = match role {
                    EdgeRegister::Parameter | EdgeRegister::CaseParameter => 'd',
                    EdgeRegister::Argument | EdgeRegister::Case | EdgeRegister::Structural => 'u',
                };
                write!(result, "{access}{},", register.0).unwrap();
            });
        }
    }
    // Optional control-flow evidence is independent of region admission.
    // Emit all successors, including edges through settled blocks. A
    // conditional branch's first successor is its taken edge.
    if control {
        use selected_instructions::SelectedTerminator as End;
        write!(
            result,
            "!flow2~{};",
            function.block_index(function.entry_block).unwrap()
        )
        .unwrap();
        for block in &function.blocks {
            let branch = terminator_instruction(&block.terminator);
            // Read the terminator itself independently of the successor
            // walker. Keep signed targets in semantic (less, other) order.
            let shape = match &block.terminator {
                End::ConditionalBranchI64LessThan {
                    when_less,
                    when_not_less,
                    ..
                }
                | End::ConditionalBranchI64GreaterOrEqual {
                    when_less,
                    when_not_less,
                    ..
                } => {
                    let test =
                        if matches!(block.terminator, End::ConditionalBranchI64LessThan { .. }) {
                            "lt"
                        } else {
                            "ge"
                        };
                    format!(
                        "{test},{},{}",
                        function.block_index(when_less.block).unwrap(),
                        function.block_index(when_not_less.block).unwrap()
                    )
                }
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
                | End::ConditionalBranchU64LessThan {
                    when_less: first,
                    when_not_less: second,
                    ..
                }
                | End::ConditionalBranchU64GreaterOrEqual {
                    when_not_less: first,
                    when_less: second,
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
            "DAGBYTES4 X86_64 1 1 0 1 3![]!!3~CopyI64~1.3.Use,2.3.Def,~1~3~[]~[]~[]~;!1,!3~CopyI64~1.3.Use,2.3.Def,~0~3~[]~[]~[]~; rewrite 3 3 1/,0 0 Const({alternative})~1@5;input~0@0"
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
            assert!(record_opcode(site, &kind));
        }
        let site = char::from(site);
        read(site, "CopyI64", 0);
        assert!(std::panic::catch_unwind(|| read(site, "", 0)).is_err());
        assert!(std::panic::catch_unwind(|| read(site, "CopyI64", 1)).is_err());
    }
}

fn enabled() -> bool {
    std::env::var_os("OMEGA_DAG_COVERAGE").is_some()
}

// In each function the terminator closes a block. Retain the stage-local
// instruction ID and all claimed operation IDs even for excluded sites.
fn roster(
    function: &SelectedFunction,
    classify: impl Fn(bool, &SelectedInstruction) -> char,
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
                classify(settled, instruction)
            };
            write!(sites, "{kind}{}", instruction.id.0).unwrap();
            for operation in &instruction.provenance.operations {
                write!(sites, ".{}", operation.get()).unwrap();
            }
            sites.push(',');
        }
    }
    sites
}

pub(crate) struct Stage(Option<usize>);

impl Stage {
    pub(crate) fn begin(plan: &SelectedInstructionPlan) -> Self {
        Self(enabled().then(|| snapshot(plan, None)))
    }

    pub(crate) fn finish(self, plan: &SelectedInstructionPlan) {
        if let Some(input) = self.0 {
            snapshot(plan, Some(input));
        }
    }
}

fn snapshot(plan: &SelectedInstructionPlan, input: Option<usize>) -> usize {
    let serial = next();
    let owner = input.unwrap_or(serial);
    let architecture = plan.target.architecture;
    let instructions = plan.instruction_count();
    let functions = plan.functions.len();
    eprintln!("DAGSTAGE1 {serial} {owner} {architecture:?} {instructions} {functions}");
    for function in &plan.functions {
        let machine = function.machine.get();
        let sites = roster(function, |_, _| 'i');
        eprintln!("DAGFUNC1 {serial} {machine} {sites}");
    }
    serial
}

fn visit(arch: Architecture, function: &SelectedFunction, sites: String) -> usize {
    let serial = next();
    let machine = function.machine.get();
    eprintln!("DAGPASS1 {serial} {arch:?} {machine} {sites}");
    serial
}

pub(super) fn bypass(arch: Architecture, function: &SelectedFunction, reason: char) {
    if enabled() {
        visit(arch, function, roster(function, |_, _| reason));
    }
}

pub(super) fn inventory(
    arch: Architecture,
    function: &SelectedFunction,
    ranges: Option<&super::MachineValueRanges>,
    admitted: impl Fn(&SelectedInstruction) -> bool,
) -> Option<usize> {
    enabled().then(|| {
        let sites = roster(function, |settled, instruction| {
            if settled {
                return 's';
            }
            if !admitted(instruction) {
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
        let operands = bindings(function, &sites, ranges);
        eprintln!("DAGPASS2 {serial} {arch:?} {machine} {sites} {operands}");
        serial
    })
}
