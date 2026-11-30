/*
    Block terminators, simultaneous edge bindings, nominal cleanup schedules,
    and structural return transport in the Terminal Psi engine.

    We capture outgoing edge operands before running disposal schedules, install
    successor block parameters simultaneously, and validate return preflight
    before restoring caller frames.
*/

mod cleanup_delta;

pub(crate) mod completion;
pub(crate) mod structural_return;

pub(crate) mod block_bindings {
    mod execution;
    #[cfg(test)]
    mod tests;

    use super::cleanup_delta::{CleanupFrontier, CleanupHomes, ProjectedTransfers};
    use crate::boundary::structural_inputs::case_membership::{
        case_projection_with_checked_membership_is_active, stored_case_at_projection,
    };
    use crate::engine::custody::{
        AffineFrontier, StructuralHomes, bind_active_retained_arguments,
        bind_active_structural_arguments, bind_affine_frontier, bind_arguments,
        projected_ownership_claims, resolve_single_structural_argument, verified_structural_place,
        whole_path_discard,
    };
    use crate::storage::runtime_rows::RuntimeRows;
    use crate::storage::scalar_storage::ScalarCell;
    use std::collections::{BTreeMap, BTreeSet};

    use semantic_vocabulary::{
        BlockId, ClaimId, EdgeId, PlaceId, StructuralPlaceKind, StructuralTypeId, ValueId,
    };
    use terminal_psi::{
        StructuralAccess, StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralTypeShape,
    };

    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
    use crate::engine::execution::{LiveClaim, TerminalExecution};
    use crate::storage::byte_sequences::binding::ByteSequenceBinding;
    use terminal_semantics::{borrowed_storage_parameter, view_descriptor_parameter};

    pub(super) enum CleanupExit<'a> {
        Successor,
        Return,
        ReturnStructural(PlaceId, &'a [terminal_psi::StructuralResultClaimBinding]),
    }

    pub(crate) struct BlockBindings {
        scalars: RuntimeRows<ValueId, TerminalScalarValue>,
        structural: RuntimeRows<PlaceId, TerminalStructuralValue>,
        aggregate_backings: RuntimeRows<PlaceId, crate::storage::reference::AggregateBacking>,
        byte_sequences: RuntimeRows<PlaceId, ByteSequenceBinding>,
        primitive_loans: RuntimeRows<PlaceId, crate::storage::primitive_storage::PrimitiveLoan>,
        element_views: RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
        owned_sources: BTreeSet<PlaceId>,
        claims: BTreeMap<ClaimId, LiveClaim>,
        pub(crate) projected_sources: BTreeSet<PlaceId>,
        affine_destinations: BTreeSet<StructuralAffineDiscard>,
        aggregate_payload: crate::storage::record::storage::ConstructorStorage,
        identity_cursor: Option<u64>,
    }

    impl Default for BlockBindings {
        fn default() -> Self {
            Self {
                scalars: RuntimeRows::new(None),
                structural: RuntimeRows::new(None),
                aggregate_backings: RuntimeRows::new(None),
                byte_sequences: RuntimeRows::new(None),
                primitive_loans: RuntimeRows::new(None),
                element_views: RuntimeRows::new(None),
                owned_sources: BTreeSet::new(),
                claims: BTreeMap::new(),
                projected_sources: BTreeSet::new(),
                affine_destinations: BTreeSet::new(),
                aggregate_payload: crate::storage::record::storage::ConstructorStorage::new(None),
                identity_cursor: None,
            }
        }
    }
}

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
use semantic_vocabulary::{BlockId, EdgeId, PlaceId, ValueId};
use terminal_psi::{
    StructuralAccess, StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity,
    StructuralPathSegment, TerminalMachineResult, Terminator,
};
use terminal_work::ExecutionMeter;

struct SelectedSuccessor<'edge> {
    edge: EdgeId,
    target: BlockId,
    arguments: &'edge [ValueId],
    structural_arguments: &'edge [StructuralArgument],
    cleanup_actions: &'edge [terminal_psi::TerminalAffineCleanupAction],
}

impl TerminalExecution<'_> {
    pub(crate) fn settle_invoke_no_normal(
        &mut self,
        terminator: &Terminator,
        meter: &mut dyn ExecutionMeter,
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
        structural_values: &RuntimeRows<PlaceId, crate::boundary::values::TerminalStructuralValue>,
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
        meter: &mut dyn ExecutionMeter,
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
        meter: &mut dyn ExecutionMeter,
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let scalars = self.scalar_values_at(successor.arguments)?;
        self.settle_successor_with_scalars(successor, &scalars, terminator, meter)
    }

    fn settle_successor_with_scalars(
        &mut self,
        successor: SelectedSuccessor<'_>,
        scalars: &[TerminalScalarValue],
        terminator: &Terminator,
        meter: &mut dyn ExecutionMeter,
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let SelectedSuccessor {
            edge,
            target,
            arguments: _,
            structural_arguments,
            cleanup_actions,
        } = successor;
        let mut selected_arguments = structural_arguments.to_vec();
        for (declared, selected) in structural_arguments.iter().zip(&mut selected_arguments) {
            if declared
                .path
                .iter()
                .any(|segment| segment.runtime_index().is_some())
            {
                self.select_runtime_projection(
                    declared.place,
                    self.live_structural_type(declared.place)?,
                    &declared.path,
                    &mut selected.path,
                )?;
            }
        }
        let structural_arguments = selected_arguments.as_slice();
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
        meter: &mut dyn ExecutionMeter,
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = terminator
        else {
            unreachable!("dispatched settle_conditional")
        };
        let condition = self.scalar_value(*condition)?;
        let TerminalScalarValue::Boolean(condition) = condition else {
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
        meter: &mut dyn ExecutionMeter,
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
        let path = if path.iter().any(|segment| segment.runtime_index().is_some()) {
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
            .verified_machine(self.current_machine)?
            .block(&successor.target)
            .ok_or(malformed())?;
        if target.parameters.len() != successor.payload_fields.len() {
            return Err(malformed());
        }
        let mut bindings = Vec::with_capacity(target.parameters.len());
        for (parameter, field) in target.parameters.iter().zip(&successor.payload_fields) {
            let scalar = self
                .structural_scalar_fields
                .get(
                    &crate::boundary::values::StructuralScalarRuntimeField::case_payload(
                        payload_root.clone(),
                        *field,
                    ),
                )
                .ok_or(malformed())?
                .read()?;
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
        meter: &mut dyn ExecutionMeter,
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        self.reject_no_normal_return()?;
        let machine = self.program.verified_machine(self.current_machine)?;
        let (value, cleanup_actions) = match (terminator, &machine.result) {
            (
                Terminator::Return {
                    value,
                    cleanup_actions,
                    ..
                },
                TerminalMachineResult::Scalar(_),
            ) => (Some(*value), cleanup_actions),
            (
                Terminator::ReturnUnit {
                    cleanup_actions, ..
                },
                TerminalMachineResult::Unit,
            ) => (None, cleanup_actions),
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
        let result = match value {
            Some(value) => TerminalExecutionResult::Scalar(self.scalar_value(value)?),
            None => TerminalExecutionResult::Unit,
        };
        self.continue_cleanup_actions(
            cleanup_actions.into_iter(),
            CleanupContinuation::Return(CompletedReturn::plain(result)),
        )
    }

    pub(crate) fn settle_crash(
        &mut self,
        terminator: &Terminator,
        meter: &mut dyn ExecutionMeter,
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
        if frontier_lower_bound.iter().ne(self.live_claims.keys()) {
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
        meter: &mut dyn ExecutionMeter,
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
            || frontier_lower_bound
                .windows(2)
                .any(|claims| claims[0] >= claims[1])
            || frontier_lower_bound
                .iter()
                .any(|claim| !self.live_claims.contains_key(claim))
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
        if !self
            .external_bindings
            .get(&requirement)
            .is_some_and(|admission| {
                admission.answers(
                    self.program.identity.semantic(),
                    self.process_domain.as_ref(),
                    demand,
                )
            })
        {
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
            frontier_lower_bound: frontier_lower_bound.clone(),
        };
        self.external_completion = Some(completion.clone());
        Ok(TerminatorFlow::Yield(
            TerminalExecutionStatus::ExternalCompletion(completion),
        ))
    }
}
