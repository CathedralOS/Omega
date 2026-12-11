//! Symbolic observation scope (`Scope`), logical facts, and local requirement
//! proving used to form declaration clauses.

use std::borrow::Cow;

use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ContentPlaceVersion as Version, MachineId,
    ObligationId, PlaceId, Proposition, PropositionContext, ScalarTerm, ScalarType,
    StructuralTypeId, ValueId,
};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{StructuralAccess, TerminalModule, ValueDeclaration};
use terminal_semantics::substitution::clauses::{ClauseBindings, substitute_clause};

use super::checking::{owes, roots};

#[derive(Clone, Copy)]
pub(super) struct Root {
    pub(super) place: PlaceId,
    pub(super) ty: StructuralTypeId,
    pub(super) access: StructuralAccess,
    pub(super) result: bool,
    pub(super) parameter_position: Option<u32>,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Observation {
    Input(ValueId),
    Field(Version, usize, Vec<Segment>),
    Indexed(
        Version,
        usize,
        Vec<semantic_vocabulary::ScalarReadProjection>,
    ),
    Extent(Version, usize, Vec<Segment>),
    BytePredicate(
        Version,
        usize,
        Vec<Segment>,
        semantic_vocabulary::ByteSequencePredicate,
    ),
    Case(
        Version,
        usize,
        Vec<Segment>,
        semantic_vocabulary::StructuralCaseId,
    ),
    Computed(ScalarTerm),
}

#[derive(Clone)]
pub(super) struct Value {
    pub(super) observation: Observation,
    pub(super) ty: ScalarType,
}

#[derive(Clone, Default)]
pub(super) struct ProvedGoals(Vec<Proposition>);

impl ProvedGoals {
    pub(super) fn contains(&self, goal: &Proposition) -> bool {
        self.0.binary_search(goal).is_ok()
    }

    pub(super) fn insert(&mut self, goal: Proposition) -> bool {
        match self.0.binary_search(&goal) {
            Ok(_) => false,
            Err(index) => {
                self.0.insert(index, goal);
                true
            }
        }
    }

    pub(super) fn remove(&mut self, goal: &Proposition) -> bool {
        match self.0.binary_search(goal) {
            Ok(index) => {
                self.0.remove(index);
                true
            }
            Err(_) => false,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Facts {
    pub(super) values: Vec<Value>,
    pub(super) premises: Vec<Proposition>,
    pub(super) equations: Vec<Proposition>,
    /// Goals already proved and kernel-verified under an active prefix of this
    /// scope's append-only values, premises, and equations. Each entry records
    /// `premises.len()` when proved so `pop_implication_premise` discards any
    /// goal that could have depended on popped temporary premises.
    pub(super) proved_goals: ProvedGoals,
    pub(super) proved_log: Vec<(usize, Proposition)>,
}

impl crate::known::ProofValues for Facts {
    fn count(&self) -> usize {
        self.values.len()
    }
    fn identity(&self, position: usize) -> Option<ValueId> {
        self.values.get(position)?;
        ValueId::new(position as u64 + 1)
    }
    fn scalar_type(&self, value: ValueId) -> Option<ScalarType> {
        usize::try_from(value.get().checked_sub(1)?)
            .ok()
            .and_then(|index| self.values.get(index))
            .map(|value| value.ty)
    }
}

pub(super) enum BindingError {
    Malformed(&'static str),
    Violation(&'static str),
    Unsupported(&'static str),
    Unproved {
        error: Refusal,
        requirement: &'static str,
    },
}

impl From<&'static str> for BindingError {
    fn from(value: &'static str) -> Self {
        Self::Unsupported(value)
    }
}

pub(super) struct Scope<'a, 'activity> {
    pub(super) module: &'a TerminalModule,
    pub(super) type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
    pub(super) diagnostic: MachineId,
    pub(super) inputs: Vec<ValueDeclaration>,
    pub(super) result: Option<ValueDeclaration>,
    pub(super) roots: Vec<Root>,
    pub(super) subject_root: Option<(PlaceId, usize)>,
    pub(super) subject_prefix: Vec<Segment>,
    pub(super) completion: bool,
    pub(super) connective_premises: bool,
    pub(super) facts: Facts,
    pub(super) activity: &'activity mut crate::ProofSearchActivity,
}

impl<'a, 'activity> Scope<'a, 'activity> {
    pub(super) fn for_signature(
        module: &'a TerminalModule,
        type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
        diagnostic: MachineId,
        inputs: Vec<ValueDeclaration>,
        structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
        result: &terminal_psi::TerminalMachineResult,
        activity: &'activity mut crate::ProofSearchActivity,
    ) -> Self {
        let mut roots = roots(structural_parameters);
        if let Some(result) = result.structural() {
            roots.push(Root {
                place: result.place,
                ty: result.structural_type,
                access: StructuralAccess::Owned,
                result: true,
                parameter_position: None,
            });
        }
        Self {
            module,
            type_index,
            diagnostic,
            inputs,
            result: result.scalar(),
            roots,
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
            connective_premises: true,
            facts: Facts::default(),
            activity,
        }
    }

    pub(super) fn data_subject(
        module: &'a TerminalModule,
        type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
        diagnostic: MachineId,
        subject: PlaceId,
        carrier: StructuralTypeId,
        activity: &'activity mut crate::ProofSearchActivity,
    ) -> Self {
        Self {
            module,
            type_index,
            diagnostic,
            inputs: Vec::new(),
            result: None,
            roots: vec![Root {
                place: subject,
                ty: carrier,
                access: StructuralAccess::Owned,
                result: false,
                parameter_position: None,
            }],
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
            connective_premises: true,
            facts: Facts::default(),
            activity,
        }
    }
}

impl Scope<'_, '_> {
    pub(super) fn subject_path<'path>(&self, path: &'path [Segment]) -> Cow<'path, [Segment]> {
        if self.subject_prefix.is_empty() {
            Cow::Borrowed(path)
        } else {
            Cow::Owned([self.subject_prefix.as_slice(), path].concat())
        }
    }

    pub(super) fn descriptor_extent(
        &mut self,
        index: usize,
        root: Root,
        path: Vec<Segment>,
        ty: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, BindingError> {
        let selected =
            terminal_semantics::canonical_structural_path_tip(self.type_index, root.ty, &path)
                .ok_or(BindingError::Malformed(
                    "contract extent has no exact declared descriptor",
                ))?;
        // A borrowed byte view is a descriptor with a count, exactly as an
        // element view is (byte_views.md, "Collection view establishment"):
        // `out.length` of a `@mutable [u8]` formal is that count.
        if !matches!(
            selected.shape,
            terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                )
        ) {
            return Err(BindingError::Malformed(
                "contract extent is not a borrowed view",
            ));
        }
        // A shared loan keeps its descriptor count through completion.
        // A replaceable descriptor needs a fact about its current count
        // before a completion clause can use it as an index bound.
        let stable = root.access == StructuralAccess::SharedBorrow
            || (root.access == StructuralAccess::Owned && !path.contains(&Segment::Referent));
        let version = if root.parameter_position.is_some() && (!self.completion || stable) {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(
            Observation::Extent(version, index, path),
            ScalarType::Integer(ty),
        )
    }

    pub(super) fn observe(
        &mut self,
        observation: Observation,
        ty: ScalarType,
    ) -> Result<ScalarTerm, BindingError> {
        if let Some(index) = self
            .facts
            .values
            .iter()
            .position(|value| value.observation == observation)
        {
            if self.facts.values[index].ty != ty {
                return Err(BindingError::Malformed(
                    "contract observation has inconsistent scalar types",
                ));
            }
            return Ok(ScalarTerm::value(
                ValueId::new(index as u64 + 1).expect("nonzero"),
                ty,
            ));
        }
        let id = ValueId::new(self.facts.values.len() as u64 + 1).ok_or(
            BindingError::Malformed("contract logical value identity overflow"),
        )?;
        let subject = ScalarTerm::value(id, ty);
        if let Observation::Indexed(_, root_index, path) = &observation {
            if let Some(bound) = terminal_semantics::structural_observation_bound(path, &subject) {
                self.facts.equations.push(bound);
            }
            if let Some(root) = self.roots.get(*root_index)
                && let Some(upper) = terminal_semantics::structural_observation_upper_bound(
                    &self.module.types.structural_types,
                    root.ty,
                    path,
                    &subject,
                )
            {
                self.facts.equations.push(upper);
            }
        }
        self.facts.values.push(Value { observation, ty });
        Ok(subject)
    }

    pub(super) fn prove(&mut self, goal: &Proposition) -> Result<(), BindingError> {
        self.prove_requirement(
            goal,
            "contract arithmetic is not proved total before its condition",
        )
    }

    pub(super) fn prove_requirement(
        &mut self,
        goal: &Proposition,
        requirement: &'static str,
    ) -> Result<(), BindingError> {
        if self.facts.proved_goals.contains(goal) {
            return Ok(());
        }
        let unproved = |error| BindingError::Unproved { error, requirement };
        let context =
            PropositionContext::from_value_types_and_places(
                self.facts.values.iter().enumerate().map(|(index, value)| {
                    (ValueId::new(index as u64 + 1).expect("nonzero"), value.ty)
                }),
                self.roots.iter().filter_map(|root| {
                    use semantic_vocabulary::StructuralPlaceKind;
                    let kind = if let Some(position) = root.parameter_position {
                        StructuralPlaceKind::Parameter { position }
                    } else if root.result && self.completion {
                        StructuralPlaceKind::Result
                    } else {
                        return None;
                    };
                    Some((root.place, kind))
                }),
            )
            .map_err(|_| {
                BindingError::Malformed(
                    "contract logical inputs have conflicting value or place declarations",
                )
            })?;
        let probe = ObligationId::new(1).expect("nonzero");
        let proof_evidence = crate::search_proof_evidence(
            &context,
            &self.facts,
            self.diagnostic,
            probe,
            goal,
            &self.facts.premises,
            &self.facts.equations,
            &[],
            self.activity,
            None,
            true,
        )
        .map_err(unproved)?;
        crate::verify_proof_evidence(
            &context,
            self.diagnostic,
            probe,
            goal,
            &self.facts.premises,
            &self.facts.equations,
            &proof_evidence,
        )
        .map_err(unproved)?;
        if self.facts.proved_goals.insert(goal.clone()) {
            self.facts
                .proved_log
                .push((self.facts.premises.len(), goal.clone()));
        }
        Ok(())
    }

    pub(super) fn root(&self, place: PlaceId) -> Result<(usize, Root), BindingError> {
        if let Some((expected, index)) = self.subject_root
            && place == expected
        {
            let root = *self.roots.get(index).ok_or(BindingError::Malformed(
                "contract field has no declared root",
            ))?;
            if root.result && !self.completion {
                return Err(BindingError::Malformed(
                    "contract field has an ambiguous or unavailable root",
                ));
            }
            return Ok((index, root));
        }
        let mut roots = self
            .roots
            .iter()
            .copied()
            .enumerate()
            .filter(|(_, root)| root.place == place);
        let (index, root) = roots.next().ok_or(BindingError::Malformed(
            "contract field has no declared root",
        ))?;
        if roots.next().is_some() || (root.result && !self.completion) {
            return Err(BindingError::Malformed(
                "contract field has an ambiguous or unavailable root",
            ));
        }
        Ok((index, root))
    }

    pub(super) fn error(&self, error: BindingError, owner: &str) -> Refusal {
        match error {
            BindingError::Malformed(detail) => crate::refusal(
                RefusalReason::ForeignIdentity,
                self.diagnostic,
                Construct::Machine,
                &format!("{owner}: contract term formation: {detail}"),
            ),
            BindingError::Violation(detail) => crate::refusal(
                RefusalReason::Violation,
                self.diagnostic,
                Construct::Machine,
                &format!("{owner}: contract term formation: {detail}"),
            ),
            BindingError::Unsupported(detail) => crate::refusal(
                RefusalReason::Unsupported,
                self.diagnostic,
                Construct::Machine,
                &format!("{owner}: contract term formation: {detail}"),
            ),
            BindingError::Unproved { error, requirement } => {
                let reason = match error.reason {
                    RefusalReason::Unproved(
                        terminal_check_tables::UnprovedCause::NoRuleForGoalForm,
                    ) => RefusalReason::Unsupported,
                    _ => RefusalReason::Violation,
                };
                crate::refusal(
                    reason,
                    self.diagnostic,
                    Construct::Machine,
                    &format!("{owner}: {requirement}: {}", error.detail),
                )
            }
        }
    }

    /// A clause joins the premises only after all its terms form. Retrying
    /// pending clauses permits independent bounds in either authored order;
    /// a mutually pending cycle supplies no facts and cannot make progress.
    pub(super) fn clauses<'clause>(
        &mut self,
        clauses: impl IntoIterator<Item = &'clause Proposition>,
        owner: &str,
    ) -> Checked<()> {
        self.clauses_complete(clauses, owner).map(|_| ())
    }

    /// Forms `clauses` into this scope and reports whether every conjunct
    /// bound without skipping an unserved non-owing clause.
    pub(super) fn clauses_complete<'clause>(
        &mut self,
        clauses: impl IntoIterator<Item = &'clause Proposition>,
        owner: &str,
    ) -> Checked<bool> {
        let mut pending = Vec::new();
        for clause in clauses {
            conjuncts(clause, &mut pending);
        }
        let mut complete = true;
        while !pending.is_empty() {
            let mut rest = Vec::new();
            let mut failure = None;
            let previous = pending.len();
            for clause in pending {
                let checkpoint = self.facts.clone();
                match substitute_clause(clause, self) {
                    Ok(formed) => self.facts.premises.push(formed),
                    Err(error) => {
                        self.facts = checkpoint;
                        // Other total clauses this scalar binding does not
                        // serve supply no premise here. Arithmetic and byte
                        // observations must bind completely in this phase;
                        // byte carrier/path errors cannot be skipped.
                        if owes([clause]) {
                            failure = Some(self.error(error, owner));
                            rest.push(clause);
                        } else {
                            complete = false;
                        }
                    }
                }
            }
            if rest.len() == previous {
                return Err(failure.expect("pending clause has a refusal"));
            }
            pending = rest;
        }
        Ok(complete)
    }

    pub(super) fn remap_integer_type(
        &mut self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<semantic_vocabulary::IntegerType, BindingError> {
        let Some(semantic_vocabulary::IntegerWidth::Parameter(mut parameter)) = integer.width()
        else {
            return Ok(integer);
        };
        let width_ty = ScalarType::Integer(semantic_vocabulary::IntegerType::width_binder());
        let ScalarTerm::Value { id, .. } = self.value(parameter.value, width_ty)? else {
            return Err(BindingError::Malformed(
                "contract width parameter is not a scalar input",
            ));
        };
        parameter.value = id;
        Ok(semantic_vocabulary::IntegerType::parameterized(
            integer.sign(),
            parameter,
        ))
    }

    pub(super) fn remap_scalar_type(&mut self, ty: ScalarType) -> Result<ScalarType, BindingError> {
        match ty {
            ScalarType::Integer(integer) => {
                Ok(ScalarType::Integer(self.remap_integer_type(integer)?))
            }
            other => Ok(other),
        }
    }
}

pub(super) fn conjuncts<'a>(clause: &'a Proposition, out: &mut Vec<&'a Proposition>) {
    let mut pending = vec![clause];
    while let Some(clause) = pending.pop() {
        if let Proposition::Conjunction(parts) = clause {
            pending.extend(parts.iter().rev());
        } else {
            out.push(clause);
        }
    }
}
