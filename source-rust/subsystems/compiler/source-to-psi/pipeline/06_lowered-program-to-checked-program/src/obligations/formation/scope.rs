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

use super::checking::{add_contract_root_defaults, owes, roots};

#[derive(Clone, Copy)]
pub(super) struct Root {
    pub(super) place: PlaceId,
    pub(super) ty: StructuralTypeId,
    pub(super) access: StructuralAccess,
    pub(super) result: bool,
    pub(super) has_entry: bool,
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
    Computed(ScalarTerm),
}

#[derive(Clone)]
pub(super) struct Value {
    pub(super) observation: Observation,
    pub(super) ty: ScalarType,
}

#[derive(Clone, Default)]
pub(super) struct Facts {
    pub(super) values: Vec<Value>,
    pub(super) premises: Vec<Proposition>,
    pub(super) equations: Vec<Proposition>,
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
    pub(super) diagnostic: MachineId,
    pub(super) inputs: Vec<ValueDeclaration>,
    pub(super) result: Option<ValueDeclaration>,
    pub(super) roots: Vec<Root>,
    pub(super) subject_root: Option<(PlaceId, usize)>,
    pub(super) subject_prefix: Vec<Segment>,
    pub(super) completion: bool,
    pub(super) facts: Facts,
    pub(super) activity: &'activity mut crate::ProofSearchActivity,
}

impl<'a, 'activity> Scope<'a, 'activity> {
    pub(super) fn for_signature(
        module: &'a TerminalModule,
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
                has_entry: false,
            });
        }
        Self {
            module,
            diagnostic,
            inputs,
            result: result.scalar(),
            roots,
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
            facts: Facts::default(),
            activity,
        }
    }

    pub(super) fn data_subject(
        module: &'a TerminalModule,
        diagnostic: MachineId,
        subject: PlaceId,
        carrier: StructuralTypeId,
        activity: &'activity mut crate::ProofSearchActivity,
    ) -> Self {
        Self {
            module,
            diagnostic,
            inputs: Vec::new(),
            result: None,
            roots: vec![Root {
                place: subject,
                ty: carrier,
                access: StructuralAccess::Owned,
                result: false,
                has_entry: false,
            }],
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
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
        let selected = terminal_semantics::canonical_structural_path_tip(
            self.module.types.structural_types.iter(),
            root.ty,
            &path,
        )
        .ok_or("contract extent has no exact declared descriptor")?;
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
            return Err("contract extent is not a borrowed view".into());
        }
        // A shared loan keeps its descriptor count through completion.
        // A replaceable descriptor needs a fact about its current count
        // before a completion clause can use it as an index bound.
        let stable = root.access == StructuralAccess::SharedBorrow
            || (root.access == StructuralAccess::Owned && !path.contains(&Segment::Referent));
        let version = if root.has_entry && (!self.completion || stable) {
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
                return Err("contract observation has inconsistent scalar types".into());
            }
            return Ok(ScalarTerm::value(
                ValueId::new(index as u64 + 1).expect("nonzero"),
                ty,
            ));
        }
        let id = ValueId::new(self.facts.values.len() as u64 + 1)
            .ok_or("contract logical value identity overflow")?;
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
        let unproved = |error| BindingError::Unproved { error, requirement };
        let context =
            PropositionContext::from_value_types(self.facts.values.iter().enumerate().map(
                |(index, value)| (ValueId::new(index as u64 + 1).expect("nonzero"), value.ty),
            ))
            .map_err(|_| {
                BindingError::Unsupported("contract logical inputs have unsupported scalar types")
            })?;
        let probe = ObligationId::new(1).expect("nonzero");
        let certificate = crate::search_certificate(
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
        crate::verify_certificate(
            &context,
            self.diagnostic,
            probe,
            goal,
            &self.facts.premises,
            &self.facts.equations,
            &certificate,
        )
        .map_err(unproved)?;
        Ok(())
    }

    pub(super) fn root(&self, place: PlaceId) -> Result<(usize, Root), BindingError> {
        if let Some((expected, index)) = self.subject_root
            && place == expected
        {
            let root = *self
                .roots
                .get(index)
                .ok_or("contract field has no declared root")?;
            if root.result && !self.completion {
                return Err("contract field has an ambiguous or unavailable root".into());
            }
            return Ok((index, root));
        }
        let mut roots = self
            .roots
            .iter()
            .copied()
            .enumerate()
            .filter(|(_, root)| root.place == place);
        let (index, root) = roots.next().ok_or("contract field has no declared root")?;
        if roots.next().is_some() || (root.result && !self.completion) {
            return Err("contract field has an ambiguous or unavailable root".into());
        }
        Ok((index, root))
    }

    pub(super) fn error(&self, error: BindingError, owner: &str) -> Refusal {
        match error {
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

    fn form_premise(&mut self, clause: &Proposition, owner: &str) -> Checked<()> {
        if let Proposition::Universal {
            carrier,
            binder,
            body,
        } = clause
            && owes([clause])
        {
            // Check totality at an arbitrary inhabitant of the declared carrier.
            // The binder's observations may justify reads inside this body only.
            // The operational obligation retains the original quantified clause.
            if self.roots.iter().any(|root| root.place == *binder) {
                return Err(self.error(
                    "quantified place collides with an enclosing root".into(),
                    owner,
                ));
            }
            if self
                .module
                .types
                .structural_types
                .iter()
                .filter(|row| row.id == *carrier)
                .count()
                != 1
            {
                return Err(self.error(
                    "quantified place has no unique declared carrier".into(),
                    owner,
                ));
            }
            let mut inner = Scope {
                module: self.module,
                diagnostic: self.diagnostic,
                inputs: self.inputs.clone(),
                result: self.result,
                roots: self.roots.clone(),
                subject_root: self.subject_root,
                subject_prefix: self.subject_prefix.clone(),
                completion: self.completion,
                facts: self.facts.clone(),
                activity: self.activity,
            };
            let index = inner.roots.len();
            inner.roots.push(Root {
                place: *binder,
                ty: *carrier,
                access: StructuralAccess::Owned,
                result: false,
                has_entry: false,
            });
            add_contract_root_defaults(
                &mut inner,
                &Default::default(),
                index,
                std::slice::from_ref(body),
            )?;
            inner.subject_root = self.subject_root;
            inner.subject_prefix.clone_from(&self.subject_prefix);
            return inner.form_premise(body, owner);
        }
        let formed = substitute_clause(clause, self).map_err(|error| self.error(error, owner))?;
        self.facts.premises.push(formed);
        Ok(())
    }

    /// A clause joins the premises only after all its terms form. Retrying
    /// pending clauses permits independent bounds in either authored order;
    /// a mutually pending cycle supplies no facts and cannot make progress.
    pub(super) fn clauses<'clause>(
        &mut self,
        clauses: impl IntoIterator<Item = &'clause Proposition>,
        owner: &str,
    ) -> Checked<()> {
        let mut pending = Vec::new();
        for clause in clauses {
            conjuncts(clause, &mut pending);
        }
        while !pending.is_empty() {
            let mut rest = Vec::new();
            let mut failure = None;
            let previous = pending.len();
            for clause in pending {
                let checkpoint = self.facts.clone();
                match self.form_premise(clause, owner) {
                    Ok(()) => {}
                    Err(error) => {
                        self.facts = checkpoint;
                        // Other total clauses this scalar binding does not
                        // serve supply no premise here. Arithmetic and byte
                        // observations must bind completely in this phase;
                        // byte carrier/path errors cannot be skipped.
                        if owes([clause]) {
                            failure = Some(error);
                            rest.push(clause);
                        }
                    }
                }
            }
            if rest.len() == previous {
                return Err(failure.expect("pending clause has a refusal"));
            }
            pending = rest;
        }
        Ok(())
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
            return Err("contract width parameter is not a scalar input".into());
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
