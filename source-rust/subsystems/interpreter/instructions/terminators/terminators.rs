// Block terminator settlement for the Terminal Psi engine: jumps, conditional
// branches, structural case dispatch, scalar/unit/structural returns, crashes,
// no-normal invocations, and external completions.
//
// Every outgoing edge follows the same staging discipline: we capture outgoing
// scalar and structural operands and preflight the edge's nominal cleanup
// schedule before charging the work meter. If preflight or metering fails, the
// frame's live tables and affine/claim frontiers remain intact. Once charged,
// we commit projected operand transfers, run any `InvokeOwned` cleanup calls
// through `CleanupContinuation`, and finally install the successor block's
// simultaneous bindings or restore the caller frame.
//
// Submodules split the settlement pipeline: `block_bindings` owns simultaneous
// edge-argument capture and cleanup preflight, `cleanup_delta` provides
// non-mutating preflight overlays, `completion` drives cleanup continuations
// and caller restoration, and `structural_return` handles `ReturnStructural`.

// Scope boundary: this module settles control-flow transfers out of a block.
// Straight-line operation dispatch lives in `instructions/execution`, call
// setup lives in `instructions/calls`, and the fast-path VM edge/return
// shortcuts live in `instructions/vm.rs`.

mod cleanup_delta;
#[cfg(test)]
mod tests;

pub(crate) mod completion;
pub(crate) mod structural_return;

#[path = "block_bindings/block_bindings.rs"]
pub(crate) mod block_bindings;

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::meter_status;
use crate::boundary::results::{
    TerminalCrash, TerminalCrashSite, TerminalExecutionResult, TerminalExecutionStatus,
    TerminalScalarCaseResult, TerminalStructuralResult,
};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::custody::{commit_cleanup_action, rebind_structural_result_claims};
use crate::engine::execution::{
    CleanupContinuation, CompletedReturn, SuspendedCall, SuspendedCallResult, TerminalExecution,
    TerminatorFlow,
};
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::{BlockId, ClaimId, EdgeId, PlaceId, ValueId};
use terminal_psi::{
    StructuralAccess, StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity,
    StructuralPathSegment, TerminalMachineResult, Terminator,
};
use terminal_work::ExecutionMeter;

struct SelectedSuccessor<'edge> {
    edge: EdgeId, // Outgoing edge identity charged to the meter and used to look up arrival casts.
    target: BlockId, // Destination block receiving the simultaneous parameter bindings.
    arguments: &'edge [ValueId], // Scalar operand IDs evaluated in the predecessor frame before rebinding.
    structural_arguments: &'edge [StructuralArgument], // Structural operands captured before cleanup runs.
    cleanup_actions: &'edge [terminal_psi::TerminalAffineCleanupAction], // Nominal cleanup schedule to run after capture and before installing `target`.
}

impl TerminalExecution<'_> {
    pub(crate) fn settle_invoke_no_normal(
        &mut self,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let Terminator::InvokeNoNormal {
            edge,
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            ..
        } = terminator
        else {
            return Err(malformed());
        };
        let scalar_arguments = arguments
            .iter()
            .map(|argument| self.scalar_value(*argument))
            .collect::<Result<Vec<_>, _>>()?;
        if let Err(error) = meter.charge_terminator(terminator) {
            return meter_status(error).map(TerminatorFlow::Yield);
        }
        self.begin_no_normal_call(
            *callee,
            *edge,
            &scalar_arguments,
            structural_arguments,
            claim_transfers,
        )?;
        Ok(TerminatorFlow::Continue)
    }

    fn live_claim_paths_at(
        &self,
        place: PlaceId,
    ) -> impl Iterator<Item = &[StructuralPathSegment]> + '_ {
        self.live_claims
            .values()
            .filter(move |claim| claim.place == Some(place))
            .map(|claim| claim.path.as_slice())
    }

    fn stored_case_at_discard(
        &self,
        structural_values: &crate::storage::runtime_rows::DensePlaceRows<
            crate::boundary::values::TerminalStructuralValue,
        >,
        discard: &StructuralAffineDiscard,
    ) -> Option<semantic_vocabulary::StructuralCaseId> {
        crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
            &self.structural_types(),
            structural_values.get(&discard.place)?,
            &self.array_initialization.cases(&self.structural_cases),
            &discard.path,
        )
    }

    pub(crate) fn settle_jump(
        &mut self,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let Terminator::Jump {
            edge,
            target,
            arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } = terminator
        else {
            unreachable!("dispatched settle_jump")
        };
        self.settle_successor(
            SelectedSuccessor {
                edge: *edge,
                target: *target,
                arguments,
                structural_arguments,
                cleanup_actions,
            },
            terminator,
            meter,
        )
    }

    fn settle_successor(
        &mut self,
        successor: SelectedSuccessor<'_>,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let target_fields = self
            .program
            .verified_block_fields(self.current_machine, successor.target)?;
        if target_fields.parameters.len() != successor.arguments.len() {
            return Err(malformed());
        }
        for (argument, parameter) in successor.arguments.iter().zip(target_fields.parameters) {
            if self.values.secrecy(*argument) != parameter.secrecy {
                return Err(malformed());
            }
        }
        self.with_scalar_arguments(successor.arguments, |execution, scalars| {
            execution.settle_successor_with_scalars(successor, scalars?, terminator, meter)
        })
    }

    fn settle_successor_with_scalars(
        &mut self,
        successor: SelectedSuccessor<'_>,
        scalars: &[TerminalScalarValue],
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let SelectedSuccessor {
            edge,
            target,
            arguments: _,
            structural_arguments,
            cleanup_actions,
        } = successor;
        let mut selected_arguments;
        let structural_arguments = if structural_arguments
            .iter()
            .any(|declared| self.needs_index_selection(&declared.path))
        {
            selected_arguments = structural_arguments.to_vec();
            for (declared, selected) in structural_arguments.iter().zip(&mut selected_arguments) {
                if self.needs_index_selection(&declared.path) {
                    self.select_runtime_projection(
                        declared.place,
                        self.live_structural_type(declared.place)?,
                        &declared.path,
                        &mut selected.path,
                    )?;
                }
            }
            selected_arguments.as_slice()
        } else {
            structural_arguments
        };
        let bindings = self
            .prepare_block_bindings(edge, target, scalars, structural_arguments)
            .map_err(|error| {
                error.in_argument_preparation("state arrival storage and memberships")
            })?;
        let (cleanup_actions, transfers) = bindings.prepare_cleanup_actions(
            self,
            structural_arguments,
            cleanup_actions,
            block_bindings::CleanupExit::Successor,
        )?;
        if let Err(error) = meter.charge_edge(edge, terminator) {
            return meter_status(error).map(TerminatorFlow::Yield);
        }
        bindings.reserve_identities(self);
        transfers.commit(self);
        let remaining = cleanup_actions;
        self.continue_cleanup_actions(
            remaining.into_iter(),
            CleanupContinuation::Successor { target, bindings },
        )
    }

    pub(crate) fn settle_conditional(
        &mut self,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = terminator
        else {
            unreachable!("dispatched settle_conditional")
        };
        if self.values.is_secret(*condition) {
            return Err(malformed());
        }
        let condition = self
            .values
            .get(condition)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(*condition))?;
        let Some(condition) = condition.boolean_value() else {
            return Err(malformed());
        };
        let successor = if condition { when_true } else { when_false };
        self.settle_successor(
            SelectedSuccessor {
                edge: successor.edge,
                target: successor.target,
                arguments: &successor.arguments,
                structural_arguments: &successor.structural_arguments,
                cleanup_actions: &successor.cleanup_actions,
            },
            terminator,
            meter,
        )
    }

    pub(crate) fn settle_structural_case(
        &mut self,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let Terminator::StructuralCase {
            source,
            path,
            cases,
        } = terminator
        else {
            unreachable!("dispatched settle_structural_case")
        };
        // Resolve each selector once at the common read, before a case chooses
        // an edge. Use the same checked runtime projection as ordinary reads;
        // the retained terminator and its obligation coordinates stay unchanged.
        let mut selected_path;
        let path = if self.needs_index_selection(path) {
            selected_path = path.clone();
            self.select_runtime_projection(
                *source,
                self.live_structural_type(*source)?,
                path,
                &mut selected_path,
            )?;
            selected_path.as_slice()
        } else {
            path.as_slice()
        };
        for (position, segment) in path.iter().enumerate() {
            if let StructuralPathSegment::Case(case) = segment
                && self.observe_structural_case(*source, &path[..position])? != *case
            {
                return Err(malformed());
            }
        }
        let active_case = self.observe_structural_case(*source, path)?;
        let projected =
            self.resolve_live_projection(*source, path, StructuralAccess::SharedBorrow)?;
        let payload_root = crate::boundary::values::StructuralRuntimePlace::from(&projected);
        let successor = cases
            .iter()
            .find(|successor| successor.case == active_case)
            .ok_or(malformed())?;
        let target = self
            .program
            .verified_block_fields(self.current_machine, successor.target)?;
        if target.parameters.len() != successor.payload_fields.len() {
            return Err(malformed());
        }
        let mut bindings = Vec::with_capacity(target.parameters.len());
        for (parameter, field) in target.parameters.iter().zip(&successor.payload_fields) {
            let cell = crate::boundary::values::StructuralScalarRuntimeField::case_payload(
                payload_root.clone(),
                *field,
            );
            let scalar = self.scalar_field_contents(&cell)?.ok_or(malformed())?;
            if scalar.scalar_type() != parameter.scalar_type {
                return Err(malformed());
            }
            bindings.push(scalar);
        }
        self.settle_successor_with_scalars(
            SelectedSuccessor {
                edge: successor.edge,
                target: successor.target,
                arguments: &[],
                structural_arguments: &successor.structural_arguments,
                cleanup_actions: &successor.cleanup_actions,
            },
            &bindings,
            terminator,
            meter,
        )
    }

    pub(crate) fn settle_return(
        &mut self,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        self.reject_no_normal_return()?;
        let machine = self.program.verified_machine(self.current_machine)?;
        let (result, secrecy, cleanup_actions) = match (terminator, &machine.result) {
            (
                Terminator::Return {
                    value,
                    cleanup_actions,
                    ..
                },
                TerminalMachineResult::Scalar(expected),
            ) => {
                if self.values.secrecy(*value) != expected.secrecy {
                    return Err(malformed());
                }
                let scalar =
                    validate_scalar_return_value(self.scalar_value(*value)?, expected.scalar_type)?;
                (
                    TerminalExecutionResult::Scalar(scalar),
                    expected.secrecy,
                    cleanup_actions,
                )
            }
            (
                Terminator::ReturnUnit {
                    cleanup_actions, ..
                },
                TerminalMachineResult::Unit,
            ) => (
                TerminalExecutionResult::Unit,
                semantic_vocabulary::ScalarSecrecy::Public,
                cleanup_actions,
            ),
            _ => return Err(malformed()),
        };
        let (cleanup_actions, _) = block_bindings::BlockBindings::default()
            .prepare_cleanup_actions(
                self,
                &[],
                cleanup_actions,
                block_bindings::CleanupExit::Return,
            )?;
        if let Err(error) = meter.charge_terminator(terminator) {
            return meter_status(error).map(TerminatorFlow::Yield);
        }
        self.continue_cleanup_actions(
            cleanup_actions.into_iter(),
            CleanupContinuation::Return(CompletedReturn::scalar(result, secrecy)),
        )
    }

    fn holds_frontier_lower_bound(&self, lower_bound: &[ClaimId]) -> bool {
        lower_bound.windows(2).all(|claims| claims[0] < claims[1])
            && lower_bound
                .iter()
                .all(|claim| self.live_claims.contains_key(claim))
    }

    pub(crate) fn settle_crash(
        &mut self,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let Terminator::Crash {
            edge,
            cause,
            site_guard,
            frontier_lower_bound,
            ..
        } = terminator
        else {
            unreachable!("dispatched settle_crash")
        };
        if !self.holds_frontier_lower_bound(frontier_lower_bound) {
            return Err(malformed());
        }
        if let Err(error) = meter.charge_terminator(terminator) {
            return meter_status(error).map(TerminatorFlow::Yield);
        }
        let crash = TerminalCrash {
            site: TerminalCrashSite::Edge(*edge),
            cause: *cause,
            site_guard: site_guard.clone(),
            frontier_lower_bound: frontier_lower_bound.clone(),
        };
        self.crash = Some(crash.clone());
        Ok(TerminatorFlow::Yield(TerminalExecutionStatus::Crashed(
            crash,
        )))
    }

    pub(crate) fn settle_external_completion(
        &mut self,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let Terminator::ExternalCompletion {
            edge,
            boundary,
            kind,
            arguments,
            structural_arguments,
            frontier_lower_bound,
            ..
        } = terminator
        else {
            return Err(malformed());
        };
        let declaration = self.program.verified_boundary_machine(boundary)?;
        if declaration.completion != terminal_psi::BoundaryCompletion::External(*kind)
            || arguments.len() != 1
            || !structural_arguments.is_empty()
            || !self.holds_frontier_lower_bound(frontier_lower_bound)
        {
            return Err(malformed());
        }
        let actual = self.scalar_value(arguments[0])?;
        crate::engine::custody::bind_boundary_arguments(
            &declaration.scalar_parameters,
            std::slice::from_ref(&actual),
        )?;
        crate::engine::custody::validate_boundary_requirements(declaration, |_| None)?;
        if let Some(callee) = crate::engine::calls::boundary_calls::completion_callee(
            &self.program,
            self.boundary_supplies.get(boundary).copied(),
            *boundary,
        )? {
            if let Err(error) = meter.charge_terminator(terminator) {
                return meter_status(error).map(TerminatorFlow::Yield);
            }
            self.begin_external_completion_call(
                callee,
                *boundary,
                *edge,
                std::slice::from_ref(&actual),
                structural_arguments,
            )?;
            return Ok(TerminatorFlow::Continue);
        }
        let requirement = declaration.external_completion_requirement();
        let demand = crate::engine::capabilities::TerminalExternalCompletionDemand {
            boundary: requirement,
            kind: *kind,
        };
        if !self.admits_external_completion(demand) {
            return Err(TerminalInterpretError::UnboundExternalCompletions {
                missing: vec![demand],
            });
        }
        let TerminalScalarValue::Integer {
            scalar_type,
            value: semantic_vocabulary::IntegerValue::Signed(value),
        } = actual
        else {
            return Err(malformed());
        };
        if scalar_type
            != semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
                .map_err(|_| malformed())?
        {
            return Err(malformed());
        }
        let return_code = i32::try_from(value).map_err(|_| malformed())?;
        match kind {
            semantic_vocabulary::ExternalCompletionKind::ProcessExit => {}
        }
        if let Err(error) = meter.charge_terminator(terminator) {
            return meter_status(error).map(TerminatorFlow::Yield);
        }
        let completion = crate::boundary::results::TerminalExternalCompletion {
            machine: self.current_machine,
            block: self.current,
            edge: *edge,
            boundary: requirement,
            kind: *kind,
            return_code,
            frontier_lower_bound: frontier_lower_bound.to_vec(),
        };
        self.external_completion = Some(completion.clone());
        Ok(TerminatorFlow::Yield(
            TerminalExecutionStatus::ExternalCompletion(completion),
        ))
    }
}

fn validate_scalar_return_value(
    scalar: TerminalScalarValue,
    expected_type: semantic_vocabulary::ScalarType,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    if scalar.scalar_type() != expected_type {
        return Err(malformed());
    }
    Ok(scalar)
}

#[cfg(test)]
mod return_validation_tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};

    #[test]
    fn scalar_return_validation_rejects_mismatched_scalar_type() {
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        let integer = TerminalScalarValue::Integer {
            scalar_type: u64_type,
            value: IntegerValue::Unsigned(9),
        };
        assert_eq!(
            validate_scalar_return_value(integer.clone(), ScalarType::Integer(u64_type)),
            Ok(integer.clone())
        );
        assert!(matches!(
            validate_scalar_return_value(
                integer,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
            ),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }
}
