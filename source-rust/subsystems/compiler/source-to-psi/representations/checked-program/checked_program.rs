//! Checker-accepted lowered programs and proof seals.
//! Stage 06 creates these records and Stage 07 publishes Psi from them.
#![forbid(unsafe_code)]

#[path = "issuer/issuer.rs"]
pub mod issuer;

use crate::issuer::CheckerIssuer;
use semantic_vocabulary::MachineId;
use std::sync::Arc;
use terminal_check_tables::compilation::CompilationForPublication;
use terminal_check_tables::program::Elaboration;
use terminal_codec::{EvidenceSealList, ObligationEvidenceSeal};

/// Root lowered program accepted by Stage 06, paired with one proof seal per
/// checked operation and any rechecked optimization record.
///
/// Only Stage 06 can construct one; downstream stages have read-only access.
#[derive(Debug)]
pub struct CheckedProgram {
    elaboration: Elaboration,
    seals: EvidenceSealList,
    optimization: Option<terminal_codec::PsiOptimizationExecutionRecord>,
}

impl CheckedProgram {
    /// Wraps a checker-accepted program. Only Stage 06 can supply `CheckerIssuer`,
    /// enforced by `mbx xtask check-boundary`.
    pub fn from_judgment(
        _issuer: CheckerIssuer,
        elaboration: Elaboration,
        seals: Vec<ObligationEvidenceSeal>,
        optimization: Option<terminal_codec::PsiOptimizationExecutionRecord>,
    ) -> Self {
        Self {
            elaboration,
            seals: EvidenceSealList::new(seals),
            optimization,
        }
    }

    pub fn elaboration(&self) -> &Elaboration {
        &self.elaboration
    }

    pub fn seal_count(&self) -> usize {
        self.seals.len()
    }

    pub fn optimization(&self) -> Option<&terminal_codec::PsiOptimizationExecutionRecord> {
        self.optimization.as_ref()
    }

    pub fn prepare_publication(&self) -> Result<CheckedPublicationModule, PublicationError> {
        prepare(
            &self.elaboration,
            self.seals.clone(),
            self.optimization.as_ref(),
        )
    }

    pub fn publish(&self) -> Result<RoutePublication, PublicationError> {
        self.prepare_publication()?.publish()
    }
}

/// Builds a publication module directly from Stage 06's checked closure and
/// seals. Used by checker tests; other callers use `CheckedProgram`.
pub fn prepare_accepted_publication(
    _issuer: CheckerIssuer,
    elaboration: &Elaboration,
    seals: &[ObligationEvidenceSeal],
    optimization: Option<&terminal_codec::PsiOptimizationExecutionRecord>,
) -> Result<CheckedPublicationModule, PublicationError> {
    prepare(
        elaboration,
        EvidenceSealList::new(seals.to_vec()),
        optimization,
    )
}

/// Stage 06's verdict for one lowered compilation, typed by `Input` so results
/// from different lowering pipelines cannot be mixed.
pub struct CheckedPublication<Input: CompilationForPublication> {
    source: Input::Source,
    program: Arc<CheckedProgram>,
    // Checked generic templates and conformance proofs; not directly executable.
    further_forms: Vec<Arc<Elaboration>>,
}

impl<Input: CompilationForPublication> CheckedPublication<Input> {
    /// Pairs `Input::Source` with its accepted `CheckedProgram` and checked
    /// generic/conformance forms (`further_forms`). Restricted to Stage 06.
    pub fn from_judgment(
        _issuer: CheckerIssuer,
        source: Input::Source,
        program: Arc<CheckedProgram>,
        further_forms: Vec<Arc<Elaboration>>,
    ) -> Self {
        Self {
            source,
            program,
            further_forms,
        }
    }

    /// Unpacks the source, accepted root program, and auxiliary checked forms.
    pub fn into_source_and_program(
        self,
    ) -> (Input::Source, Arc<CheckedProgram>, Vec<Arc<Elaboration>>) {
        (self.source, self.program, self.further_forms)
    }

    pub fn checked_instruction_count(&self) -> u64 {
        let mut total = self.program.elaboration.lowered_instruction_count();
        for form in &self.further_forms {
            total = total.saturating_add(form.lowered_instruction_count());
        }
        total
    }

    pub fn obligation_count(&self) -> u64 {
        let mut total = self.program.elaboration.obligation_count();
        for form in &self.further_forms {
            total = total.saturating_add(form.obligation_count());
        }
        total
    }
}

/// Published Terminal Psi artifact paired with its in-memory proof seals for
/// downstream checking.
#[derive(Debug)]
pub struct RoutePublication<Artifact = terminal_codec::CanonicalTerminalArtifact> {
    pub artifact: Artifact,
    pub seals: terminal_codec::EvidenceSeals,
}

/// Why an accepted closure could not be published.
#[derive(Debug)]
pub enum PublicationError {
    /// Conditional installation refinement is a proof check, not runnable code.
    InstallationReachRefinement,
    /// Closure still contains unspecialized generic or abstract items and cannot
    /// be published as an executable program.
    GenericCheckForm(String),
    /// Machine lacks a declaration identity (`Elaboration::undeclared`).
    /// product.md: "Source-produced machine bodies retain a portable checked declaration identity".
    Undeclared(MachineId, &'static str),
    /// Module fails a Terminal Psi semantic validation check.
    Semantic(String),
    Artifact(terminal_codec::CanonicalTerminalArtifactError),
    Seals(terminal_codec::CodecError),
}

/// Closed Terminal Psi module and proof seals ready for publication, with no
/// retained typed trees or checker tables.
pub struct CheckedPublicationModule {
    module: terminal_codec::ClosedTerminalModule,
    optimization: Option<terminal_codec::PsiOptimizationExecutionRecord>,
    seals: terminal_codec::EvidenceSeals,
    lowered_instructions: u64,
}

impl CheckedPublicationModule {
    pub fn module(&self) -> &terminal_psi::TerminalModule {
        self.module.module()
    }

    pub fn lowered_instruction_count(&self) -> u64 {
        self.lowered_instructions
    }

    pub fn publish(self) -> Result<RoutePublication, PublicationError> {
        let Self {
            module,
            seals,
            optimization,
            ..
        } = self;
        let identity = module.identity();
        let record = match optimization {
            Some(record) => record,
            None => terminal_codec::PsiOptimizationExecutionRecord::new(
                optimization::PsiOptimizationSelections::default(),
                identity,
                identity,
            )
            .map_err(|error| PublicationError::Semantic(error.to_string()))?,
        };
        let artifact =
            terminal_codec::CanonicalTerminalArtifact::from_closed_parts(module, record, None)
                .map_err(PublicationError::Artifact)?;
        Ok(RoutePublication { artifact, seals })
    }

    pub fn publish_invocation(
        self,
    ) -> Result<RoutePublication<terminal_codec::InvocationTerminalCode>, PublicationError> {
        let Self {
            module,
            seals,
            optimization,
            ..
        } = self;
        if optimization.is_some() {
            return Err(PublicationError::Semantic(
                "executed Psi optimizations require their portable publication record".into(),
            ));
        }
        let artifact = terminal_codec::InvocationTerminalCode::from_closed_module(module)
            .map_err(PublicationError::Seals)?;
        Ok(RoutePublication { artifact, seals })
    }
}

fn prepare(
    elaboration: &Elaboration,
    seals: EvidenceSealList,
    optimization: Option<&terminal_codec::PsiOptimizationExecutionRecord>,
) -> Result<CheckedPublicationModule, PublicationError> {
    validate(elaboration)?;
    let lowered_instructions = elaboration.lowered_instruction_count();
    let mut module = elaboration.module.clone();
    withhold_unpublishable_guarantees(&mut module);
    let module =
        terminal_codec::ClosedTerminalModule::new(module).map_err(PublicationError::Seals)?;
    let seals = terminal_codec::EvidenceSeals {
        module: module.identity(),
        seals,
    };
    Ok(CheckedPublicationModule {
        module,
        seals,
        optimization: optimization.cloned(),
        lowered_instructions,
    })
}

/// A guarantee that equates a call with a value built from earlier values,
/// such as `Identity(decode(frame), Ok { value: pair })`, was checked in this
/// program, and its callers here used it. A Psi module never publishes a
/// built value (`ClauseOperand::Construction`), so the published header keeps
/// the rest of the contract without it: dropping a guarantee only publishes
/// less. An entry requirement is never dropped, because a consumer must still
/// establish it.
fn withhold_unpublishable_guarantees(module: &mut terminal_psi::TerminalModule) {
    fn publishable(proposition: &semantic_vocabulary::Proposition) -> bool {
        use semantic_vocabulary::Proposition;
        match proposition {
            Proposition::DeclarationIdentity(identity) => identity.is_portable(),
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                parts.iter().all(publishable)
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => publishable(premise) && publishable(conclusion),
            _ => true,
        }
    }
    let contracts = module
        .machines
        .iter_mut()
        .map(|machine| &mut machine.contract)
        .chain(module.execution.declaration_contracts.iter_mut());
    for contract in contracts {
        contract
            .ensures
            .retain(|clause| publishable(&clause.proposition));
    }
}

fn validate(elaboration: &Elaboration) -> Result<(), PublicationError> {
    if elaboration.installation_bound_refinement.is_some() {
        return Err(PublicationError::InstallationReachRefinement);
    }
    let mut first_static = None;
    let mut static_count = 0usize;
    for (machine, count) in elaboration.value_parameters.iter() {
        if *count != 0 {
            if first_static.is_none() {
                first_static = Some((machine, count));
            }
            static_count += 1;
        }
    }
    let mut first_rigid = None;
    let mut rigid_count = 0usize;
    for (machine, row) in elaboration.tables.machines.iter() {
        for (value, value_row) in row.values.iter() {
            if let Some(rigid) = value_row.rigid {
                if first_rigid.is_none() {
                    first_rigid = Some((machine, value, rigid));
                }
                rigid_count += 1;
            }
        }
    }
    if !elaboration.requirements.is_empty()
        || !elaboration.static_reach_parameters.is_empty()
        || !elaboration.static_reach_applications.is_empty()
        || !elaboration.static_reach_summaries.is_empty()
        || !elaboration.generic_callable_declarations.is_empty()
        || !elaboration.check_form_envelopes.is_empty()
        || !elaboration.generic_binders.is_empty()
        || !elaboration.generic_storage.is_empty()
        || !elaboration.nominal_calls.is_empty()
        || !elaboration.nominal_types.is_empty()
        || elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|row| matches!(row.shape, terminal_psi::StructuralTypeShape::TypeParameter))
        || static_count != 0
        || rigid_count != 0
    {
        return Err(PublicationError::GenericCheckForm(format!(
            "abstract requirements: {} (first {:?}); check-form envelopes: {} (first {:?}); open source binders: {} (first {:?}); static-value machines: {} (first {:?}); rigid values: {} (first {:?})",
            elaboration.requirements.len(),
            elaboration.requirements.first(),
            elaboration.check_form_envelopes.len(),
            elaboration
                .check_form_envelopes
                .first()
                .map(|row| row.machine),
            elaboration.generic_binders.len(),
            elaboration.generic_binders.first(),
            static_count,
            first_static,
            rigid_count,
            first_rigid,
        )));
    }
    if let Some((machine, reason)) = elaboration.undeclared.first() {
        return Err(PublicationError::Undeclared(*machine, reason));
    }
    terminal_semantics::activation_storage::validate_module(&elaboration.module)
        .map_err(|reason| PublicationError::Semantic(reason.to_owned()))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, ContractId, ObligationId,
        Proposition, ScalarTerm, ScalarType, StructuralTypeId,
    };
    use terminal_psi::ContractClause;

    fn identity_clause(id: u64, values: Vec<ClauseValue>) -> ContractClause {
        ContractClause {
            obligation: ObligationId::new(id).unwrap(),
            proposition: Proposition::DeclarationIdentity(ClauseIdentity {
                values,
                left: 0,
                right: 0,
            }),
        }
    }

    #[test]
    fn withhold_drops_unpublishable_ensures_but_never_drops_requires() {
        let mut module = terminal_psi::TerminalModule::declarations();
        let portable_val = ClauseValue {
            carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
            operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
        };
        let non_portable_val = ClauseValue {
            carrier: ClauseCarrier::Structural(StructuralTypeId::new(1).unwrap()),
            operand: ClauseOperand::Construction {
                case: None,
                arguments: Vec::new(),
            },
        };
        let portable = identity_clause(1, vec![portable_val]);
        let unpublishable = identity_clause(2, vec![non_portable_val]);
        let conj_unpublishable = ContractClause {
            obligation: ObligationId::new(3).unwrap(),
            proposition: Proposition::Conjunction(vec![
                portable.proposition.clone(),
                unpublishable.proposition.clone(),
            ]),
        };
        let impl_publishable = ContractClause {
            obligation: ObligationId::new(4).unwrap(),
            proposition: Proposition::Implication {
                premise: Box::new(Proposition::Truth),
                conclusion: Box::new(portable.proposition.clone()),
            },
        };
        let impl_unpublishable_premise = ContractClause {
            obligation: ObligationId::new(5).unwrap(),
            proposition: Proposition::Implication {
                premise: Box::new(unpublishable.proposition.clone()),
                conclusion: Box::new(Proposition::Truth),
            },
        };

        let mut contract = terminal_psi::MachineContract::empty(ContractId::new(1).unwrap());
        contract.requires.push(unpublishable.proposition.clone());
        contract.ensures.push(portable.clone());
        contract.ensures.push(unpublishable);
        contract.ensures.push(conj_unpublishable);
        contract.ensures.push(impl_publishable.clone());
        contract.ensures.push(impl_unpublishable_premise);
        module.execution.declaration_contracts.push(contract);

        withhold_unpublishable_guarantees(&mut module);

        let retained = &module.execution.declaration_contracts[0];
        assert_eq!(retained.requires.len(), 1);
        assert_eq!(retained.ensures.len(), 2);
        assert_eq!(retained.ensures[0], portable);
        assert_eq!(retained.ensures[1], impl_publishable);
    }
}
