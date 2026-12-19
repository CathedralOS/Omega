// We expand straight-line checked call wrappers in source order and verify that
// nested acyclic inlining preserves every call site's incoming arguments, ABI
// placement, effect chain, and local call origin across all six hosted targets
// (with register-unit replay in `placement.rs` and negative mutations in
// `mutations.rs`).

// We check incoming arguments and local call requirements only; the large match
// keeps the shared leaf out of line and its scalar results are unused, so we do
// not test leaf computation or machine-code decoding here.

// The checked-in Psi fixture (`checked.psi`, SHA-256
// `e3807a59ba5d3b2c5e844ca98557d8ace20fd34caf182ce02b3f63b0fea6fa2c`) was captured
// from the Linux debug CLI at `4822ad21edabe6264a70808b7ef639af0ae011da`. To
// reproduce from the worktree root with `OMEGA_LIBRARY_ROOT=source/library`, run
// `omega --emit-psi build/calls.psi source-rust/subsystems/compiler/psi-to-code/tests/fixtures/physical_publication/positive/call_paths/main.omg`
// and set `OMEGA_CHECKED_CALL_PSI` to the output path for an additional replay.

mod mutations;
mod placement;

use super::*;
use calling_conventions::{MachineRegister, ValueLocation, ValuePlacement, ValueShape};
use machine_code::call_origins::PhysicalInternalCallOrigin;
use optimization_core::{Optimization, OptimizationSelections, PostTerminalOptimizationSelections};
use post_allocation_machine::{PostAllocationMachineInstruction, PostAllocationMachineProgram};
use selected_instructions::{
    MachineAlternativeFamily as Family, SelectedCallTarget, SelectedFunction,
    SelectedInstructionId, SelectedInstructionKind as Kind,
};
use semantic_vocabulary::ObligationId;
use target::TargetProfile;
use target_vocabulary::{
    CallSiteOwner, LegalizedScalarArgument, NativeCallOrigin, NativeCallTarget,
};
use terminal_semantics::callable_values::{
    reachable_callable_invocations, terminal_callable_values,
};

#[derive(Debug)]
struct ExpectedCall {
    path: Vec<(MachineId, OperationId)>, // Inline chain from root wrapper to innermost call site.
    target: MachineId,                   // Out-of-line leaf machine invoked at this site.
    local: Vec<ValueId>,                 // Formal argument value IDs in the innermost wrapper.
    inputs: Vec<ValueId>,                // Root-level literal value IDs flowing into `local`.
    effect_input: u64, // Expected sequential effect index in the one-block wrapper.
    obligations: Vec<ObligationId>, // Requirement obligation IDs owned by the innermost call.
}

fn call_abi(profile: TargetProfile) -> [(&'static str, MachineRegister); 3] {
    use MachineRegister::*;
    use TargetProfile::*;
    match profile {
        LinuxArm64 | WindowsArm64 | MacosArm64 => [
            ("x0", Aarch64X(0)),
            ("x1", Aarch64X(1)),
            ("x0", Aarch64X(0)),
        ],
        LinuxX64 | MacosX64 => [("rdi", X86Rdi), ("rsi", X86Rsi), ("rax", X86Rax)],
        WindowsX64 => [("rcx", X86Rcx), ("rdx", X86Rdx), ("rax", X86Rax)],
        UefiX64 | CrossPlatformCli | LocalUnchecked | AlphaBootstrap | Wasm32Wasi
        | Wasm32Freestanding | Wasm32WasiP2 | Wasm64Wasi | Wasm64Freestanding | LinuxRiscv64 => {
            panic!("unsupported target")
        }
    }
}

struct Expected {
    placements: [ValuePlacement; 3], // `[arg0, arg1, result]` ABI placements for the target profile.
    calls: Vec<ExpectedCall>,        // Flattened leaf calls in source execution order.
    arguments: Vec<(ValueId, ValueId)>, // `(consumer_value_id, shared_literal_id)` per root call argument.
    literals: Vec<(OperationId, ValueId, IntegerValue)>, // Root block integer constants.
}

impl Expected {
    fn from_psi(
        artifact: &CanonicalTerminalArtifact,
        entry: MachineId,
        profile: TargetProfile,
    ) -> Self {
        let module = artifact.semantic_module();
        let program = terminal_callable_values(module).unwrap();
        let reached = reachable_callable_invocations(&program, [entry]).unwrap();
        let placements = call_abi(profile).map(|(_, register)| ValuePlacement {
            shape: ValueShape::integer(8, 8),
            locations: vec![ValueLocation::register(register, 0, 8)],
        });
        let mut expected = Self {
            placements,
            calls: Vec::new(),
            arguments: Vec::new(),
            literals: Vec::new(),
        };
        let authenticate = |caller, operation, target, arguments: &[ValueId]| {
            let checked = program
                .checked_operation(&reached, caller, operation)
                .unwrap()
                .expect("unreachable source call");
            assert_eq!(checked.selected_machines, [target]);
            assert_eq!(checked.invocation.scalar_arguments, arguments);
        };
        expected.expand(module, entry, &[], &mut Vec::new(), &authenticate);
        expected
    }

    fn expand(
        &mut self,
        module: &TerminalModule,
        caller: MachineId,
        inputs: &[ValueId],
        path: &mut Vec<(MachineId, OperationId)>,
        authenticate: &impl Fn(MachineId, OperationId, MachineId, &[ValueId]),
    ) {
        let lookup = |id| {
            module
                .machines
                .iter()
                .find(|machine| machine.id == id)
                .unwrap()
        };
        let machine = lookup(caller);
        assert_eq!(machine.parameters.len(), inputs.len());
        let [block] = machine.blocks.as_slice() else {
            panic!("expected straight-line wrapper")
        };
        assert_eq!(block.id, machine.entry);
        assert!(
            matches!(&block.terminator, Terminator::ReturnUnit { cleanup_actions, .. } if cleanup_actions.is_empty())
        );
        for (index, operation) in block.operations.iter().enumerate() {
            if let OperationKind::IntegerConstant { value } = operation.kind {
                assert!(path.is_empty());
                let result = operation.result.as_scalar().unwrap();
                assert_eq!(result.scalar_type, word());
                self.literals.push((operation.id, result.id, value));
                continue;
            }
            let call = operation
                .module_invocation()
                .expect("unsupported operation in wrapper");
            assert!(
                operation.static_reach_binding.is_none()
                    && operation.suspension_crossing.is_none()
                    && call.required_contract.is_none()
                    && call.erased_arguments.is_empty()
                    && call.erased_proof_arguments.is_empty()
                    && call.structural_arguments.is_empty()
                    && call.claim_transfers.is_empty()
                    && call.completion_receipts.is_empty()
                    && call.crash_continuations.is_empty()
            );
            if path.is_empty() {
                // Selection shares identical inputs of this invocation only.
                // Keep the first definition and each distinct consumer ID.
                let literal = |id| self.literals.iter().find(|row| row.1 == id).unwrap().2;
                for &actual in call.arguments {
                    let first = call
                        .arguments
                        .iter()
                        .copied()
                        .find(|&id| literal(id) == literal(actual))
                        .unwrap();
                    self.arguments.push((actual, first));
                }
            }
            let target = lookup(call.callee);
            authenticate(caller, operation.id, target.id, call.arguments);
            assert_eq!(call.arguments.len(), target.parameters.len());
            assert!(
                target
                    .parameters
                    .iter()
                    .all(|formal| formal.scalar_type == word())
            );
            let actuals: Vec<_> = call
                .arguments
                .iter()
                .map(|&actual| {
                    if path.is_empty() {
                        assert!(self.literals.iter().any(|&(_, id, _)| id == actual));
                        actual
                    } else {
                        inputs[machine
                            .parameters
                            .iter()
                            .position(|parameter| parameter.id == actual)
                            .unwrap()]
                    }
                })
                .collect();
            assert!(!path.iter().any(|&(ancestor, _)| ancestor == caller));
            path.push((caller, operation.id));
            if let Some(result) = operation.result.as_scalar() {
                assert_eq!(result.scalar_type, word());
                self.calls.push(ExpectedCall {
                    path: path.clone(),
                    target: target.id,
                    local: call.arguments.to_vec(),
                    inputs: actuals,
                    effect_input: index as u64,
                    obligations: call.requirement_obligations.to_vec(),
                });
            } else {
                self.expand(module, target.id, &actuals, path, authenticate);
            }
            path.pop();
        }
    }
}

fn word() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

impl ExpectedCall {
    fn verify_origin(
        &self,
        origin: &PhysicalInternalCallOrigin,
        selected: &SelectedFunction,
        placements: &[ValuePlacement; 3],
    ) -> Result<(), &'static str> {
        let Some(site) = &origin.occurrence else {
            return Err("missing instruction");
        };
        let (_, root) = self.path[0];
        if origin.owner != CallSiteOwner::Operation(root)
            || !origin.inline_path.iter().eq(self.path[1..].iter().copied())
            || site.block != selected.entry_block
            || site.operations != [root]
            || !site.edges.is_empty()
            || site.target != Some(SelectedCallTarget::Machine(self.target))
            || site.callee != Some(self.target)
        {
            return Err("invocation path");
        }
        let call = &origin.call;
        if call.target != NativeCallTarget::Machine(self.target) || !matches!(call.source, NativeCallOrigin::Authored)
            || call.arguments.len() != self.local.len()
            || !call.arguments.iter().zip(&self.local).all(|(argument, id)| matches!(argument,
                LegalizedScalarArgument::Scalar{source,..} if source.value == *id && source.scalar_type == word()))
        {return Err("local arguments")}
        if call.call_plan.parameters != placements[..2]
            || call.call_plan.result.as_ref() != Some(&placements[2])
            || call.result_placement != call.call_plan.result
            || !call.call_plan.callback_materializations.is_empty()
            || !call
                .arguments
                .iter()
                .zip(placements)
                .all(|(argument, expected)| {
                    matches!(argument,
                LegalizedScalarArgument::Scalar{placement,..} if placement==expected)
                })
        {
            return Err("call placement");
        }
        // The effect chain in these one-block machines starts at zero.
        // Obligation IDs here name requirements in the innermost machine.
        // They are not proof fingerprints.
        if origin.effect.input != self.effect_input
            || origin.effect.output != self.effect_input + 1
            || call.structural_result.is_some()
            || call.suspension_crossing.is_some()
            || !call.access_bindings.is_empty()
            || !call.descriptor_origins.is_empty()
            || !origin.ownership.is_empty()
            || call.requirement_obligations != self.obligations
            || !call.claim_transfers.is_empty()
            || !call.crash_continuations.is_empty()
        {
            return Err("local evidence");
        }
        let mut contracts = selected
            .calls
            .iter()
            .filter(|row| row.instruction == origin.instruction);
        let Some(contract) = contracts.next() else {
            return Err("missing contract");
        };
        if contracts.next().is_some()
            || contract.call != *call
            || contract.owner != origin.owner
            || contract.inline_path != origin.inline_path
            || contract.effect != origin.effect
            || contract.ownership != origin.ownership
        {
            return Err("contract handoff");
        }
        Ok(())
    }
}

impl Expected {
    fn verify_object(
        &self,
        selected: &SelectedFunction,
        sites: &[SelectedInstructionId],
        rows: &[PhysicalInternalCallOrigin],
    ) -> Result<(), &'static str> {
        if rows.len() != sites.len()
            || selected.calls.len() != sites.len()
            || self.calls.len() != sites.len()
        {
            return Err("call count");
        }
        // Contract order need not be instruction order. Join on the unique
        // instruction, never on a target or a shared outer operation.
        for (index, (expected, id)) in self.calls.iter().zip(sites).enumerate() {
            let mut matching = rows.iter().filter(|row| row.instruction == *id);
            let Some(origin) = matching.next() else {
                return Err("missing origin");
            };
            if sites[..index].contains(id) || matching.next().is_some() {
                return Err("duplicate origin");
            }
            expected.verify_origin(origin, selected, &self.placements)?;
        }
        Ok(())
    }
}

#[test]
fn checked_calls_after_nested_inlining() {
    check_calls(include_bytes!(
        "../fixtures/physical_publication/positive/call_paths/checked.psi"
    ));
    if let Some(path) = std::env::var_os("OMEGA_CHECKED_CALL_PSI") {
        check_calls(&std::fs::read(path).unwrap());
    }
}

fn check_calls(bytes: &[u8]) {
    let artifact = CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    assert!(artifact.publication_metadata().is_some());
    let selections = PostTerminalOptimizationSelections::new(
        // The equal arguments share a materialization but keep distinct call-site identities.
        OptimizationSelections::new([
            Optimization::SelectedAcyclicCallInlining,
            Optimization::TargetScalarCleanup,
        ])
        .unwrap(),
    )
    .unwrap();
    use TargetProfile::*;
    for profile in [
        LinuxX64,
        LinuxArm64,
        MacosX64,
        MacosArm64,
        WindowsX64,
        WindowsArm64,
    ] {
        let (entry, _, _, mut admitted) = admit_fixture(&artifact, false, profile);
        let evidence = artifact
            .published_evidence()
            .expect("missing checked source seals");
        admitted
            .input
            .attach_shared_evidence(evidence.clone())
            .unwrap();
        let expected = Expected::from_psi(&artifact, entry, profile);
        assert_eq!(
            expected
                .calls
                .iter()
                .map(|row| row.path.len())
                .collect::<Vec<_>>(),
            [3, 3, 3, 3, 1]
        );
        let mut observed = None;
        let (body, _) = emit_body_with_target(
            admitted,
            profile,
            true,
            &selections,
            50000,
            |_| {},
            |physical| {
                let program = &physical.stage.program().frame.instructions;
                assert_eq!(program.psi, artifact.manifest().semantic());
                let selected = program.machine.selected.functions.function(entry).unwrap();
                let placed = program.machine.function(entry).unwrap();
                assert_eq!(program.target, profile.native_target());
                assert_eq!(program.entry, entry);
                assert_eq!(program.function(entry).unwrap(), selected);
                assert_eq!(placed.blocks.len(), 1);
                assert_eq!(placed.blocks[0].block, selected.entry_block);
                let bindings = &placed.blocks[0].instructions;
                let sites = expected
                    .trace(profile, program, selected, bindings)
                    .unwrap();
                expected.challenge_trace(profile, program, selected, bindings);
                observed = Some((selected.clone(), sites, program.identity));
            },
        );
        let (selected, sites, identity) = observed.unwrap();
        let object = body.projection.object();
        let origins = object.call_origins();
        assert_eq!(origins.psi, artifact.manifest().semantic());
        assert_eq!(origins.physical_identity, identity);
        assert_eq!(origins.target, profile.native_target());
        let rows = &origins.function(entry).unwrap().calls;
        expected.verify_object(&selected, &sites, rows).unwrap();
        expected.challenge_object(&selected, &sites, rows);
        eprintln!(
            "{profile:?} verified {} ordered call sites and rejected 12 mutations",
            sites.len()
        );
    }
}
