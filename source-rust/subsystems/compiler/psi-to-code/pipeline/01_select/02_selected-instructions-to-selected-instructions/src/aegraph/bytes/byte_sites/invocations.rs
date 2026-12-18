// Emits independent diagnostic rosters for execution-level callable reach and
// selected call contracts under `OMEGA_DAG_INVOCATIONS=1` so neither filters the other.
use super::{SelectedFunction, SelectedInstructionPlan, terminator_instruction};
use std::fmt::Write;

pub(super) fn input(plan: &SelectedInstructionPlan, serial: usize) {
    let Some(execution) = plan.contracts.execution() else {
        eprintln!("DAGEXEC1 {serial} unavailable");
        return;
    };
    // Keep the protection inputs separate from the inliner's decisions.
    // The consumer derives missing machines from the two stage rosters.
    let contracts = &plan.contracts;
    let mut bodies = format!("DAGBODY1 {serial} {}", plan.entry.get());
    for function in &plan.functions {
        let machine = function.machine;
        let abi = contracts.function_abi(machine);
        let described = contracts
            .publication()
            .code_catalogs()
            .callables()
            .descriptors
            .iter()
            .any(|descriptor| descriptor.machine == machine);
        write!(
            bodies,
            " {}:{}:{}:{}:{}:{}",
            machine.get(),
            u8::from(contracts.requires_entry_integer_normalization(machine)),
            u8::from(abi.is_some()),
            u8::from(abi.is_some_and(|row| row.assembly_return.is_some())),
            u8::from(abi.is_some_and(|row| row.assembly_hardware_entry.is_some())),
            u8::from(described)
        )
        .unwrap();
    }
    eprintln!("{bodies}");
    let entries = execution.entry_callable_invocations();
    // Include the sealed bytes as well as the searchable projection.
    // These are the optimized unit's execution facts, before selected rewrites.
    let mut bytes = Vec::new();
    execution.encode(&mut bytes);
    eprintln!(
        "DAGEXEC1 {serial} {} {}\t{:?}\t{:?}",
        entries.len(),
        bytes.len(),
        execution.identity_bytes(),
        plan.target
    );
    for (index, chunk) in bytes.chunks(4096).enumerate() {
        eprintln!("DAGSEALED1 {serial} {index} {}", hex_chunk(chunk));
    }
    drop(bytes);
    // The same invocation can be reachable from more than one entry.
    // Keep independent roots separate from the unit's main summary.
    let main = (None, execution.callable_invocations());
    for (entry, summary) in std::iter::once(main).chain(
        entries
            .iter()
            .map(|(entry, summary)| (Some(entry.get()), summary.as_ref())),
    ) {
        let scope = entry.map_or_else(|| "main".to_owned(), |entry| entry.to_string());
        let calls = &summary.invocations;
        let total = calls
            .iter()
            .map(|call| call.invocation.scalar_arguments.len())
            .sum::<usize>();
        eprintln!(
            "DAGREACH1 {serial} {scope} {} {total}\t{:?}\t{:?}",
            calls.len(),
            summary.roots,
            summary.reached_machines
        );
        for (index, call) in calls.iter().enumerate() {
            eprintln!("{}", invocation_row(serial, &scope, index, call));
        }
    }
}

fn hex_chunk(bytes: &[u8]) -> String {
    let mut encoded = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(encoded, "{byte:02x}").unwrap();
    }
    encoded
}

fn invocation_row(
    serial: usize,
    scope: &str,
    index: usize,
    call: &terminal_psi::execution::callable_reach::ReachableCallableInvocation,
) -> String {
    let invocation = &call.invocation;
    let mut arguments = String::new();
    for actual in &invocation.scalar_arguments {
        write!(arguments, "{},", actual.get()).unwrap();
    }
    format!(
        "DAGINVOKE1 {serial} {scope} {index} {} {} {arguments}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}",
        call.caller.get(),
        invocation.scalar_arguments.len(),
        invocation.site,
        invocation.operation,
        invocation.boundary,
        invocation.target,
        call.target,
        call.selected_machines,
        invocation.successor,
        invocation.position,
    )
}

pub(super) fn enabled() -> bool {
    std::env::var_os("OMEGA_DAG_INVOCATIONS").is_some_and(|value| value == "1")
}

pub(super) fn visit(serial: usize, function: &SelectedFunction) {
    let instructions = calls("DAGVISIT", serial, function);
    eprintln!(
        "DAGVISIT1 {serial} {} {instructions} {}",
        function.machine.get(),
        function.calls.len()
    );
}

pub(super) fn selected(plan: &SelectedInstructionPlan, serial: usize, function: &SelectedFunction) {
    let machine = function.machine.get();
    // Keep the provider's own declaration separate from the selected
    // target. Opaque execution edges have no selected machine to compare.
    for contract in &function.calls {
        if let target_vocabulary::NativeCallOrigin::InstalledProvider { provider, .. } =
            &contract.call.source
        {
            eprintln!(
                "DAGPROVIDER1 {serial} {machine} {} {} {}",
                contract.instruction.0,
                provider.boundary.get(),
                provider.candidate.get()
            );
        }
    }
    for (ordinal, record) in function.normalized_foreign_calls.iter().enumerate() {
        let mut arguments = String::new();
        for argument in &record.call.scalar_arguments {
            write!(
                arguments,
                "{}:{}:{:?};",
                argument.parameter_index,
                argument.source_value().get(),
                argument.scalar_type()
            )
            .unwrap();
        }
        eprintln!(
            "DAGFOREIGN1 {serial} {machine} {} {ordinal} {} {:?} {:?} {}",
            record.instruction.0,
            record.call.boundary.get(),
            record.invocation_site,
            record.call.suspension_crossing,
            arguments.replace(' ', "")
        );
    }
    let instructions = calls("DAG", serial, function);
    let formals = plan.contracts.function_abi(function.machine);
    eprintln!(
        "DAGABI1 {serial} {machine} {instructions} {}\t{:?}\t{:?}",
        function.calls.len(),
        formals.map(|abi| &abi.scalar_parameters),
        formals.map(|abi| &abi.call_plan.parameters),
    );
}

fn calls(prefix: &str, serial: usize, function: &SelectedFunction) -> usize {
    let machine = function.machine.get();
    let mut instructions = 0;
    for block in &function.blocks {
        let end = terminator_instruction(&block.terminator);
        for instruction in block.instructions.iter().chain([end]) {
            if instruction.kind.call_target().is_none() {
                continue;
            }
            let location = if std::ptr::eq(instruction, end) {
                use selected_instructions::SelectedTerminator;
                if let SelectedTerminator::InvokeNoNormal { psi_edge, .. } = &block.terminator {
                    format!("invoke:{}", psi_edge.get())
                } else if let SelectedTerminator::OperationInvokeNoNormal { operation, .. } =
                    &block.terminator
                {
                    format!("operation:{}", operation.get())
                } else if let SelectedTerminator::TailCall {
                    psi_return_edge, ..
                } = &block.terminator
                {
                    format!("tail:{}", psi_return_edge.get())
                } else {
                    "unexpected".to_owned()
                }
            } else {
                "body".to_owned()
            };
            let registers: Vec<_> = instruction
                .operands
                .iter()
                .map(|operand| function.virtual_register(operand.virtual_register))
                .collect();
            eprintln!(
                "{prefix}CALL1 {serial} {machine} {} {} {location}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}",
                block.id.0,
                instruction.id.0,
                instruction.kind,
                instruction.operands,
                instruction.implicit_uses,
                instruction.implicit_defs,
                instruction.clobbers,
                instruction.provenance,
                registers,
            );
            instructions += 1;
        }
    }
    // An orphan or duplicate contract is evidence too. Looking up a
    // contract from an instruction would hide both kinds of discrepancy.
    for (index, contract) in function.calls.iter().enumerate() {
        use target_vocabulary::NativeCallOrigin;

        let call = &contract.call;
        // Keep the origin without dumping provider signatures or receipts.
        let origin = match &call.source {
            NativeCallOrigin::Authored => "authored".to_owned(),
            NativeCallOrigin::ProgramEntry {
                boundary, entry, ..
            } => {
                format!("entry:{}:{}", boundary.get(), entry.get())
            }
            NativeCallOrigin::InstalledProvider { boundary, .. } => {
                format!("provider:{}", boundary.get())
            }
        };
        eprintln!(
            "{prefix}CONTRACT1 {serial} {machine} {index} {}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}",
            contract.instruction.0,
            contract.owner,
            contract.inline_path,
            origin,
            call.target,
            call.arguments,
            call.call_plan.parameters,
            call.requirement_obligations,
            contract.effect,
        );
    }
    instructions
}

#[cfg(test)]
mod tests {
    use super::{hex_chunk, invocation_row};

    #[test]
    fn sealed_bytes_preserve_leading_zeros_and_chunk_boundaries() {
        let mut bytes = vec![0; 4095];
        bytes.extend([15, 16, 255]);
        let chunks = bytes.chunks(4096).map(hex_chunk).collect::<Vec<_>>();
        assert_eq!(chunks.len(), 2);
        assert_eq!(chunks[0].len(), 8192);
        assert!(chunks[0].ends_with("000f"));
        assert_eq!(chunks[1], "10ff");
    }
    use semantic_vocabulary::{
        BlockId, CallableInvocationSite, InvocationSite, MachineId, OperationId, ValueId,
    };
    use terminal_psi::execution::callable_reach::{
        CallableInvocation, CallableInvocationTarget, ReachableCallableInvocation,
        ReachedCallableTarget,
    };

    #[test]
    fn scalar_occurrences_survive_without_a_parameter_forward_or_direct_target() {
        let caller = MachineId::new(6).unwrap();
        let operation = OperationId::new(11).unwrap();
        let first = ValueId::new(42).unwrap();
        let second = ValueId::new(37).unwrap();
        let mut call = ReachableCallableInvocation {
            caller,
            invocation: CallableInvocation {
                site: CallableInvocationSite::Invocation(InvocationSite::Operation(operation)),
                operation: Some(operation),
                boundary: None,
                position: (BlockId::new(1).unwrap(), 0),
                successor: None,
                target: CallableInvocationTarget::Opaque,
                scalar_arguments: vec![first, second, first],
                structural_arguments: Vec::new(),
                structural_actual_types: Vec::new(),
            },
            target: ReachedCallableTarget::Opaque,
            selected_machines: Vec::new(),
        };
        let original = invocation_row(3, "main", 9, &call);
        assert_eq!(
            original.split_once('\t').unwrap().0,
            "DAGINVOKE1 3 main 9 6 3 42,37,42,"
        );
        assert_ne!(invocation_row(3, "6", 9, &call), original);
        call.invocation.scalar_arguments.swap(0, 1);
        assert_ne!(invocation_row(3, "main", 9, &call), original);
        call.invocation.scalar_arguments = vec![first, second];
        assert_ne!(invocation_row(3, "main", 9, &call), original);
        call.invocation.scalar_arguments.clear();
        let empty = invocation_row(3, "main", 9, &call);
        assert_eq!(
            empty.split_once('\t').unwrap().0,
            "DAGINVOKE1 3 main 9 6 0 "
        );
        let callee = MachineId::new(12).unwrap();
        call.invocation.target = CallableInvocationTarget::Machine(callee);
        call.target = ReachedCallableTarget::Declaration(callee);
        call.selected_machines.push(callee);
        let direct = invocation_row(3, "main", 9, &call);
        assert_ne!(direct, empty);
        call.selected_machines.clear();
        assert_ne!(invocation_row(3, "main", 9, &call), direct);
    }
}
