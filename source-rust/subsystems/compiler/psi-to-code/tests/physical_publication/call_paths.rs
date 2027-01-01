// We expand straight-line checked call wrappers in source order and verify that
// nested acyclic inlining preserves every call site's incoming arguments, ABI
// placement, effect chain, and local call origin across the hosted targets
// (with register-unit replay in `placement.rs` and negative mutations in
// `mutations.rs`).

// We check incoming arguments and local call requirements only; the large match
// keeps the shared leaf out of line and its scalar results are unused, so we do
// not test leaf computation or machine-code decoding here.

// The checked-in Psi fixture (`checked.psi`, SHA-256
// `853466650557d4882bd6add3cdd21f752fc9585e496f39118a48749c5ca9525a`) was captured
// with the release CLI at format marker 341 (PSIOEVD format marker 3). From the worktree root with
// `OMEGA_LIBRARY_ROOT="$PWD/source/library"`, run
// `omega --emit-psi build/calls.psi source-rust/subsystems/compiler/psi-to-code/tests/fixtures/physical_publication/positive/call_paths/main.omg`
// and set `OMEGA_CHECKED_CALL_PSI` to the output path for an additional replay.

mod mutations;
mod placement;

use super::scalar::ScalarTarget;
use super::*;
use abstract_operations::InlinedProvenanceOrigins;
use calling_conventions::{ValueLocation, ValuePlacement, ValueShape};
use machine_code::call_origins::PhysicalInternalCallOrigin;
use optimization_core::{Optimization, OptimizationSelections, PostTerminalOptimizationSelections};
use post_allocation_machine::PostAllocationMachineProgram;
use post_allocation_machine::editable::EditableInstruction;
use selected_instructions::{
    MachineAlternativeFamily as Family, SelectedCallTarget, SelectedFunction,
    SelectedInstructionId, SelectedInstructionKind as Kind,
};
use semantic_vocabulary::ObligationId;
use target_vocabulary::{
    AbstractCallTarget, CallSiteOwner, LegalizedScalarArgument, NativeCallOrigin,
};
use terminal_semantics::callable_values::{
    reachable_callable_invocations, terminal_callable_values,
};

#[derive(Debug)]
struct ExpectedCall {
    path: Vec<(MachineId, OperationId)>, // Inline chain from root wrapper to innermost call site.
    target: MachineId,                   // Out-of-line leaf machine invoked at this site.
    inputs: Vec<ValueId>,                // Root-level literal value IDs flowing into the call.
    obligations: Vec<ObligationId>,      // Requirement obligation IDs owned by the innermost call.
}

struct Expected {
    placements: [ValuePlacement; 3], // `[arg0, arg1, result]` ABI placements for the target profile.
    calls: Vec<ExpectedCall>,        // Flattened leaf calls in source execution order.
    literals: Vec<(OperationId, ValueId, IntegerValue)>, // Root block integer constants.
}

impl Expected {
    fn from_psi(
        artifact: &CanonicalTerminalArtifact,
        entry: MachineId,
        target: ScalarTarget,
    ) -> Self {
        let module = artifact.semantic_module();
        let program = terminal_callable_values(module).unwrap();
        let reached = reachable_callable_invocations(&program, [entry]).unwrap();
        let placements = target.registers.map(|(_, register)| ValuePlacement {
            shape: ValueShape::integer(8, 8),
            locations: vec![ValueLocation::register(register, 0, 8)],
        });
        let mut expected = Self {
            placements,
            calls: Vec::new(),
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
        for operation in &block.operations {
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
                // Both pick requirements must survive publication, even for equal arguments.
                let [count_requirement, answer_requirement] = call.requirement_obligations else {
                    panic!("expected both checked pick requirements");
                };
                assert_ne!(count_requirement, answer_requirement);
                self.calls.push(ExpectedCall {
                    path: path.clone(),
                    target: target.id,
                    inputs: actuals,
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
        entry: MachineId,
        op_id: OperationId,
        inlined_origins: &InlinedProvenanceOrigins,
        previous_effect_output: Option<u64>,
        origin: &PhysicalInternalCallOrigin,
        selected: &SelectedFunction,
        placements: &[ValuePlacement; 3],
    ) -> Result<u64, &'static str> {
        let Some(site) = &origin.occurrence else {
            return Err("missing instruction");
        };
        let innermost = *self.path.last().unwrap();
        if origin.owner != CallSiteOwner::Operation(op_id)
            || !origin.inline_path.is_empty()
            || inlined_origins.resolve_operation(entry, op_id) != innermost
            || (self.path.len() == 1 && op_id != innermost.1)
            || (self.path.len() > 1 && op_id == innermost.1)
            || site.block != selected.entry_block
            || site.operations != [op_id]
            || !site.edges.is_empty()
            || site.target != Some(SelectedCallTarget::Machine(self.target))
            || site.callee != Some(self.target)
        {
            return Err("invocation path");
        }
        let call = &origin.call;
        if call.target != AbstractCallTarget::Machine(self.target)
            || !matches!(call.source, NativeCallOrigin::Authored)
            || call.arguments.len() != self.inputs.len()
            || !call
                .arguments
                .iter()
                .zip(&self.inputs)
                .all(|(argument, id)| {
                    matches!(
                        argument,
                        LegalizedScalarArgument::Scalar { source, .. }
                            if source.value == *id && source.scalar_type == word()
                    )
                })
        {
            return Err("local arguments");
        }
        if call.call_plan.parameters != placements[..2]
            || call.call_plan.result.as_ref() != Some(&placements[2])
            || call.result_placement != call.call_plan.result
            || !call.call_plan.callback_materializations.is_empty()
            || !call
                .arguments
                .iter()
                .zip(placements)
                .all(|(argument, expected)| {
                    matches!(
                        argument,
                        LegalizedScalarArgument::Scalar { placement, .. }
                            if placement == expected
                    )
                })
        {
            return Err("call placement");
        }
        // Inlined calls advance sequentially along the flattened entry block's
        // effect chain, and their requirement obligations resolve back to the
        // innermost call's sealed obligation IDs via `inlined_origins`.
        let resolved_obligations: Vec<_> = call
            .requirement_obligations
            .iter()
            .map(|&ob| inlined_origins.resolve_obligation(entry, op_id, ob))
            .collect();
        let expected_obligations: Vec<_> = self
            .obligations
            .iter()
            .map(|&ob| (innermost.0, innermost.1, ob))
            .collect();
        if origin.effect.output != origin.effect.input + 1
            || previous_effect_output.is_some_and(|prev| origin.effect.input < prev)
            || call.structural_result.is_some()
            || call.suspension_crossing.is_some()
            || !call.access_bindings.is_empty()
            || !call.descriptor_origins.is_empty()
            || !origin.ownership.is_empty()
            || resolved_obligations != expected_obligations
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
        Ok(origin.effect.output)
    }
}

impl Expected {
    fn verify_object(
        &self,
        entry: MachineId,
        inlined_origins: &InlinedProvenanceOrigins,
        selected: &SelectedFunction,
        sites: &[(SelectedInstructionId, OperationId)],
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
        let mut previous_effect_output = None;
        for (index, (expected, &(id, op_id))) in self.calls.iter().zip(sites).enumerate() {
            let mut matching = rows.iter().filter(|row| row.instruction == id);
            let Some(origin) = matching.next() else {
                return Err("missing origin");
            };
            if sites[..index]
                .iter()
                .any(|&(prev_id, prev_op)| prev_id == id || prev_op == op_id)
                || matching.next().is_some()
            {
                return Err("duplicate origin");
            }
            let next_output = expected.verify_origin(
                entry,
                op_id,
                inlined_origins,
                previous_effect_output,
                origin,
                selected,
                &self.placements,
            )?;
            previous_effect_output = Some(next_output);
        }
        Ok(())
    }
}

#[test]
fn hosted_ranges_preserve_checked_calls_and_object_layout_across_worker_counts() {
    let bytes = include_bytes!("../fixtures/physical_publication/positive/call_paths/checked.psi");
    let ipra = PostTerminalOptimizationSelections::new(
        OptimizationSelections::new([Optimization::InterproceduralRegisterAllocation]).unwrap(),
    )
    .unwrap();
    for target in super::scalar::TARGETS {
        let profile = target.profile;
        let emit = |workers, retain, selections: &PostTerminalOptimizationSelections| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let artifact = CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
                    let (_, _, _, mut admitted) = admit_fixture(&artifact, false, profile);
                    admitted
                        .input
                        .attach_shared_evidence(artifact.published_evidence().unwrap().clone())
                        .unwrap();
                    let (body, _) = emit_body_with_target(
                        admitted,
                        profile,
                        retain,
                        selections,
                        50000,
                        |_| {},
                        |physical| {
                            assert!(physical.stage.program().frame.instructions.functions.len() > 1)
                        },
                    );
                    let object = body.projection.object();
                    if retain {
                        published_object_verification::verify_body_fixed_frame(
                            object,
                            body.originals.as_ref().unwrap(),
                        )
                        .unwrap();
                    }
                    (
                        object.object().clone(),
                        object.text_bytes().to_vec(),
                        object.data_bytes().to_vec(),
                        object.relocations().clone(),
                    )
                })
        };
        // The chain of checked calls spans multiple waves with IPRA. Each
        // wave must see only completed callee facts, including during audits.
        for selections in [&PostTerminalOptimizationSelections::default(), &ipra] {
            let serial = emit(1, false, selections);
            assert_eq!(serial, emit(2, false, selections), "{profile:?}");
            assert_eq!(serial, emit(4, true, selections), "{profile:?} with audit");
            assert_eq!(
                serial,
                emit(16, false, selections),
                "{profile:?} with 16 workers"
            );
        }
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
    for target in super::scalar::TARGETS {
        let profile = target.profile;
        let (entry, _, _, mut admitted) = admit_fixture(&artifact, false, profile);
        let evidence = artifact
            .published_evidence()
            .expect("missing checked source seals");
        admitted
            .input
            .attach_shared_evidence(evidence.clone())
            .unwrap();
        let expected = Expected::from_psi(&artifact, entry, target);
        assert_eq!(
            expected
                .calls
                .iter()
                .map(|row| row.path.len())
                .collect::<Vec<_>>(),
            [3, 3, 3, 3, 1]
        );
        let inlined_origins = std::cell::RefCell::new(InlinedProvenanceOrigins::default());
        let mut observed = None;
        let (body, _) = emit_body_with_target(
            admitted,
            profile,
            true,
            &selections,
            50000,
            |target_output| {
                *inlined_origins.borrow_mut() = target_output
                    .plan
                    .execution_plan()
                    .plan()
                    .inlined_origins_for(entry)
                    .cloned()
                    .unwrap_or_default();
            },
            |physical| {
                let origins_ref = inlined_origins.borrow();
                let program = &physical.stage.program().frame.instructions;
                assert_eq!(program.psi, artifact.manifest().semantic());
                let selected = program.machine.selected.functions.function(entry).unwrap();
                let placed = program.machine.function(entry).unwrap();
                assert_eq!(program.target, profile.native_target());
                assert_eq!(program.entry, entry);
                assert_eq!(program.function(entry).unwrap(), selected);
                assert_eq!(placed.blocks.len(), 1);
                let block = placed.blocks.at(0);
                assert_eq!(block.block, selected.entry_block);
                let bindings: Vec<EditableInstruction> = block
                    .instructions
                    .iter()
                    .map(EditableInstruction::from)
                    .collect();
                let sites = expected
                    .trace(entry, &origins_ref, target, program, selected, &bindings)
                    .unwrap();
                expected.challenge_trace(entry, &origins_ref, target, program, selected, &bindings);
                observed = Some((
                    selected.clone(),
                    sites,
                    post_allocation_machine::PostAllocationMachinePlanHandle::of(&program.machine),
                ));
            },
        );
        let inlined_origins = inlined_origins.into_inner();
        let (selected, sites, post_allocation_machine) = observed.unwrap();
        let object = body.projection.object();
        let origins = object.call_origins();
        assert_eq!(origins.psi, artifact.manifest().semantic());
        assert_eq!(origins.post_allocation_machine, post_allocation_machine);
        assert_eq!(origins.target, profile.native_target());
        let rows = &origins.function(entry).unwrap().calls;
        expected
            .verify_object(entry, &inlined_origins, &selected, &sites, rows)
            .unwrap();
        expected.challenge_object(entry, &inlined_origins, &selected, &sites, rows);
        eprintln!(
            "{profile:?} verified {} ordered call sites and rejected negative mutations",
            sites.len()
        );
    }
}
