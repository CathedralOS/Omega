// Prepares and discharges prerequisite range and predicate checks (`ScalarEntryPrerequisites` / `ScalarEntryChecks`) before and during constant scalar entry evaluation.

use super::ScalarApplicationObservations;
use bignum::BigInt;
use numerics::integer_bounds::IntegerBoundStep;
use numerics::scalar_predicates::{PredicateNode, ScalarValue};
use semantic_vocabulary::ScalarAddressModel;
use semantic_vocabulary::{
    IntegerValue, MachineId, ScalarApplicationId, ScalarConditionRole, ScalarType, ValueId,
};
use terminal_psi::{
    ScalarConditionSubject, ScalarConditions, ScalarPredicateCondition, ScalarRangeCondition,
    ScalarRangeObservation, ScalarRangeRequirement, TargetMachineCallable,
};
use terminal_semantics::entry_values::TerminalScalarValue;

#[derive(Clone, Copy)]
pub(crate) enum ConditionId {
    Range(usize),
    Predicate(usize),
}

pub struct ScalarEntryPrerequisites<'artifact> {
    conditions: &'artifact ScalarConditions,
    application: ScalarApplicationId,
    entry: MachineId,
    target: Option<std::sync::Arc<str>>,
    providers: psi_provider_selections::AdmittedProviderSelections,
    rows: Vec<ConditionId>,
}

pub struct AdmittedScalarEntry<'input, 'artifact> {
    observations: &'input ScalarApplicationObservations<'artifact>,
    application: ScalarApplicationId,
    checks: ScalarEntryChecks,
}

impl<'input, 'artifact> AdmittedScalarEntry<'input, 'artifact> {
    pub fn observations(&self) -> &'input ScalarApplicationObservations<'artifact> {
        self.observations
    }
    pub fn application(&self) -> ScalarApplicationId {
        self.application
    }
    pub fn checks(&self) -> ScalarEntryChecks {
        self.checks.clone()
    }
}

impl<'artifact> ScalarEntryPrerequisites<'artifact> {
    pub fn prepare(
        observations: &ScalarApplicationObservations<'artifact>,
        application: ScalarApplicationId,
    ) -> Result<Self, String> {
        let catalog = &observations.artifact().module().scalars.scalar_applications;
        let conditions = &catalog.conditions;
        let scope = &catalog.proof_scope;
        let entry = observations.entry(application)?;
        let mut rows = Vec::new();
        for (position, condition) in conditions.ranges().iter().enumerate() {
            if matches!(
                condition,
                ScalarRangeCondition::Range {
                    role: ScalarConditionRole::Prerequisite,
                    subject: ScalarConditionSubject::Declaration(_)
                        | ScalarConditionSubject::Application(_),
                    ..
                }
            ) {
                rows.push(ConditionId::Range(position));
            }
        }
        for (position, condition) in conditions.predicates().iter().enumerate() {
            if condition.role == ScalarConditionRole::Prerequisite
                && !matches!(condition.subject, ScalarConditionSubject::Module)
            {
                rows.push(ConditionId::Predicate(position));
            }
        }
        if !rows.is_empty() || observations.providers().providers().next().is_some() {
            let root = scope
                .callable_declaration(TargetMachineCallable::Machine(entry))
                .ok_or("scalar prerequisite entry has no checked declaration")?;
            let invocation = terminal_semantics::evaluation_scope::compiler_invocation_scope(
                scope,
                observations.target(),
                observations.providers().providers(),
                root,
            )?;
            if invocation
                .closure
                .invocations
                .iter()
                .any(|edge| edge.provider)
            {
                let facts =
                    terminal_semantics::evaluation_scope::evaluation_declaration(scope, root)?;
                invocation.require_hermetic(scope, &facts.name, None)?;
            }
            let dependencies_lookup = super::conditions::LookupSlice::new(&invocation.dependencies);
            let applies = |subject| -> Result<bool, String> {
                Ok(match subject {
                    ScalarConditionSubject::Declaration(owner) => {
                        dependencies_lookup.contains(&owner)
                    }
                    ScalarConditionSubject::Application(owner) if owner == application => true,
                    ScalarConditionSubject::Application(owner) => {
                        match catalog.declaration(owner) {
                            Some(terminal_psi::ScalarApplication::Evaluate { .. }) => {
                                let owner = scope.callable_declaration(TargetMachineCallable::Machine(observations.entry(owner)?))
                        .ok_or("scalar prerequisite owner has no checked entry declaration")?;
                                dependencies_lookup.contains(&owner)
                            }
                            Some(terminal_psi::ScalarApplication::LayoutObservation { .. }) => {
                                false
                            }
                            _ => {
                                return Err(
                                    "scalar prerequisite owner application is absent".into()
                                );
                            }
                        }
                    }
                    ScalarConditionSubject::Module => false,
                })
            };
            let mut write = 0usize;
            for read in 0..rows.len() {
                let row = rows[read];
                let subject = match row {
                    ConditionId::Range(position) => match conditions.ranges()[position] {
                        ScalarRangeCondition::Range { subject, .. } => subject,
                        _ => return Err("scalar prerequisite range is absent".into()),
                    },
                    ConditionId::Predicate(position) => conditions.predicates()[position].subject,
                };
                if applies(subject)? {
                    rows[write] = row;
                    write += 1;
                }
            }
            rows.truncate(write);
        }
        Ok(Self {
            conditions,
            application,
            entry,
            target: observations.target().map(std::sync::Arc::from),
            providers: observations.providers().clone(),
            rows,
        })
    }

    fn local(&self, observation: &ScalarRangeObservation) -> bool {
        matches!(observation, ScalarRangeObservation::EntryResult { application, machine, .. } if *application == self.application && *machine == self.entry)
    }

    fn visit(
        &self,
        row: ConditionId,
        mut visit: impl FnMut(&ScalarRangeObservation) -> Result<(), String>,
    ) -> Result<(), String> {
        match row {
            ConditionId::Range(position) => {
                for step in self.conditions.steps(&self.conditions.ranges()[position])? {
                    if let IntegerBoundStep::Observation(observation) = step {
                        visit(observation)?;
                    }
                }
            }
            ConditionId::Predicate(position) => {
                for (_, node) in self.conditions.predicates()[position].nodes().iter() {
                    if let PredicateNode::Leaf(observation) = &node.0 {
                        visit(observation)?;
                    }
                }
            }
        }
        Ok(())
    }

    pub fn applications(&self) -> Result<Vec<ScalarApplicationId>, String> {
        let mut unique = super::conditions::UniqueScalarApplications::default();
        for &row in &self.rows {
            self.visit(row, |observation| {
                if !self.local(observation)
                    && let ScalarRangeObservation::Application(application)
                    | ScalarRangeObservation::EntryResult { application, .. } = observation
                {
                    unique.push(*application);
                }
                Ok(())
            })?;
        }
        Ok(unique.into_vec())
    }

    pub fn dependency_reason(
        &self,
        dependency: ScalarApplicationId,
    ) -> Result<Option<String>, String> {
        for &row in &self.rows {
            let mut needs_value = false;
            self.visit(row, |observation| {
            needs_value |= !self.local(observation)
                && matches!(observation, ScalarRangeObservation::Application(application)
                    | ScalarRangeObservation::EntryResult { application, .. } if *application == dependency);
            Ok(())
        })?;
            if needs_value {
                return Ok(Some(match row {
                    ConditionId::Range(position) => format!("range condition {position}"),
                    ConditionId::Predicate(position) => self.conditions.predicates()[position]
                        .description
                        .to_string(),
                }));
            }
        }
        Ok(None)
    }

    pub fn admit<'input>(
        &self,
        observations: &'input ScalarApplicationObservations<'artifact>,
        address_model: Option<&ScalarAddressModel>,
    ) -> Result<AdmittedScalarEntry<'input, 'artifact>, String> {
        observations.require_completed_address_model(address_model)?;
        if !std::ptr::eq(
            self.conditions,
            &observations
                .artifact()
                .module()
                .scalars
                .scalar_applications
                .conditions,
        ) || self.target.as_deref() != observations.target()
            || self.providers != *observations.providers()
            || self.entry != observations.entry(self.application)?
        {
            return Err("scalar prerequisites name a different artifact, invocation, target or provider selection".into());
        }
        let scope = &observations
            .artifact()
            .module()
            .scalars
            .scalar_applications
            .proof_scope;
        let root = scope
            .callable_declaration(TargetMachineCallable::Machine(self.entry))
            .ok_or("scalar prerequisite entry has no checked declaration")?;
        terminal_semantics::evaluation_crashes::require_crash_free_evaluation(
            observations.artifact().module(),
            root,
        )?;
        let mut checks = ScalarEntryChecks::default();
        let mut address_bounds: Option<(BigInt, BigInt)> = None;
        for &row in &self.rows {
            let mut inputs = Vec::new();
            let mut has_local = false;
            self.visit(row, |observation| {
                if inputs.iter().any(|(existing, _)| existing == observation) {
                    return Ok(());
                }
                let value = if self.local(observation) {
                    has_local = true;
                    if let ScalarRangeObservation::EntryResult {
                        result,
                        scalar_type,
                        ..
                    } = observation
                    {
                        let capture = (*result, *scalar_type);
                        if !checks.results.contains(&capture) {
                            checks.results.push(capture);
                        }
                    }
                    None
                } else {
                    Some(observations.integer(observation)?)
                };
                inputs.push((observation.clone(), value));
                Ok(())
            })?;
            match row {
                ConditionId::Range(position) => {
                    let range = &self.conditions.ranges()[position];
                    let ScalarRangeCondition::Range { requirement, .. } = range else {
                        return Err("scalar prerequisite range is absent".into());
                    };
                    let steps = self.conditions.steps(range)?;
                    let (minimum, maximum): (&BigInt, &BigInt) = match requirement {
                        ScalarRangeRequirement::Fixed { minimum, maximum } => (minimum, maximum),
                        ScalarRangeRequirement::AddressModel => {
                            let (min, max) = match &address_bounds {
                                Some(bounds) => bounds,
                                None => {
                                    let model = address_model.ok_or(
                                        "scalar prerequisite needs an admitted address model",
                                    )?;
                                    if Some(model.target.as_ref()) != self.target.as_deref()
                                        || !model.carrier.is_address()
                                        || model.semantics_version == 0
                                    {
                                        return Err("scalar prerequisite address model differs from the selected target".into());
                                    }
                                    address_bounds.insert((
                                        BigInt::zero(),
                                        BigInt::from_u64(1)
                                            .shl_bits(usize::from(model.carrier.bits()))
                                            .sub(&BigInt::from_u64(1)),
                                    ))
                                }
                            };
                            (min, max)
                        }
                    };
                    if !has_local {
                        evaluate_range(position, steps, minimum, maximum, &inputs)?;
                    } else {
                        checks.pending.push(EntryCheck {
                            condition: EntryCondition::Range {
                                position,
                                steps: steps.to_vec(),
                                minimum: minimum.clone(),
                                maximum: maximum.clone(),
                            },
                            inputs,
                            complete: false,
                        });
                    }
                }
                ConditionId::Predicate(position) => {
                    let predicate = &self.conditions.predicates()[position];
                    if !has_local {
                        evaluate_predicate(predicate, &inputs)?;
                    } else {
                        checks.pending.push(EntryCheck {
                            condition: EntryCondition::Predicate(predicate.clone()),
                            inputs,
                            complete: false,
                        });
                    }
                }
            }
        }
        Ok(AdmittedScalarEntry {
            observations,
            application: self.application,
            checks,
        })
    }
}

fn lookup_input_integer(
    inputs: &[(ScalarRangeObservation, Option<BigInt>)],
    observation: &ScalarRangeObservation,
) -> Result<BigInt, String> {
    inputs
        .iter()
        .find(|(input, _)| input == observation)
        .and_then(|(_, value)| value.clone())
        .ok_or_else(|| "scalar prerequisite lost its captured operand".to_owned())
}

fn evaluate_range(
    position: usize,
    steps: &[IntegerBoundStep<ScalarRangeObservation>],
    minimum: &BigInt,
    maximum: &BigInt,
    inputs: &[(ScalarRangeObservation, Option<BigInt>)],
) -> Result<(), String> {
    if minimum > maximum {
        return Err("scalar range condition has inverted required bounds".into());
    }
    let (low, high) = numerics::integer_bounds::evaluate(steps, &mut |observation| {
        lookup_input_integer(inputs, observation)
    })?;
    if low < *minimum || high > *maximum {
        return Err(format!(
            "constant invocation prerequisite: scalar range condition {position}: bounds [{low}, {high}] lie outside [{minimum}, {maximum}]"
        ));
    }
    Ok(())
}

fn evaluate_predicate(
    condition: &ScalarPredicateCondition,
    inputs: &[(ScalarRangeObservation, Option<BigInt>)],
) -> Result<(), String> {
    match condition.evaluate(&mut |observation| {
        lookup_input_integer(inputs, &observation)
            .ok()
            .map(ScalarValue::Integer)
    }) {
        Some(ScalarValue::Boolean(true)) => Ok(()),
        Some(ScalarValue::Boolean(false)) => Err(format!(
            "constant invocation prerequisite: scalar predicate is false: {}",
            condition.description
        )),
        _ => Err(format!(
            "constant invocation prerequisite could not be established: {}",
            condition.description
        )),
    }
}

#[derive(Clone, Default)]
pub struct ScalarEntryChecks {
    results: Vec<(ValueId, ScalarType)>, // Local `EntryResult` operands that the evaluator must capture during execution.
    pending: Vec<EntryCheck>, // Prerequisite checks that depend on at least one local `EntryResult`.
}

#[derive(Clone)]
pub(crate) struct EntryCheck {
    condition: EntryCondition,
    inputs: Vec<(ScalarRangeObservation, Option<BigInt>)>, // `Some` for pre-observed inputs; `None` until local `EntryResult` is captured.
    complete: bool,
}

#[derive(Clone)]
pub(crate) enum EntryCondition {
    Range {
        position: usize,
        steps: Vec<IntegerBoundStep<ScalarRangeObservation>>,
        minimum: BigInt,
        maximum: BigInt,
    },
    Predicate(ScalarPredicateCondition),
}

impl ScalarEntryChecks {
    pub fn results(&self) -> &[(ValueId, ScalarType)] {
        &self.results
    }

    pub fn discharge_ready(
        &mut self,
        mut observe: impl FnMut(ValueId, ScalarType) -> Result<Option<TerminalScalarValue>, String>,
    ) -> Result<(), String> {
        for check in &mut self.pending {
            if !check.complete {
                check.discharge_ready(&mut observe)?;
            }
        }
        Ok(())
    }

    pub fn require_complete(&self) -> Result<(), String> {
        if self.pending.iter().any(|check| !check.complete) {
            return Err("constant entry returned without establishing every prerequisite from its exact operand occurrences".into());
        }
        Ok(())
    }
}

impl EntryCheck {
    fn discharge_ready(
        &mut self,
        observe: &mut impl FnMut(ValueId, ScalarType) -> Result<Option<TerminalScalarValue>, String>,
    ) -> Result<(), String> {
        let mut missing = false;
        for (observation, value) in &mut self.inputs {
            if value.is_some() {
                continue;
            }
            let ScalarRangeObservation::EntryResult {
                result,
                scalar_type,
                ..
            } = observation
            else {
                return Err("scalar prerequisite is missing an independent observation".into());
            };
            if let Some(observed) = observe(*result, *scalar_type)? {
                if observed.scalar_type() != *scalar_type {
                    return Err("scalar prerequisite operand changed its carrier".into());
                }
                *value = Some(match observed {
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(value),
                        ..
                    } => BigInt::from_i128(value),
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(value),
                        ..
                    } => BigInt::from_u128(value),
                    TerminalScalarValue::UnsizedBoolean(_)
                    | TerminalScalarValue::BooleanBits(_, _)
                    | TerminalScalarValue::WideInteger { .. }
                    | TerminalScalarValue::IeeeFloat(_)
                    | TerminalScalarValue::UndeterminedNaN(_)
                    | TerminalScalarValue::HostAddress { .. }
                    | TerminalScalarValue::Callable { .. } => {
                        return Err("scalar prerequisite operand is not an integer".into());
                    }
                });
            } else {
                missing = true;
            }
        }
        if missing {
            return Ok(());
        }
        match &self.condition {
            EntryCondition::Range {
                position,
                steps,
                minimum,
                maximum,
            } => evaluate_range(*position, steps, minimum, maximum, &self.inputs)?,
            EntryCondition::Predicate(condition) => evaluate_predicate(condition, &self.inputs)?,
        }
        self.complete = true;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evaluate_range_rejects_inverted_required_bounds() {
        let steps = [IntegerBoundStep::Bounds {
            low: BigInt::from_u64(7),
            high: BigInt::from_u64(7),
        }];
        let err = evaluate_range(0, &steps, &BigInt::from_u64(10), &BigInt::from_u64(5), &[])
            .unwrap_err();
        assert!(err.contains("inverted required bounds"), "{err}");
    }
}
