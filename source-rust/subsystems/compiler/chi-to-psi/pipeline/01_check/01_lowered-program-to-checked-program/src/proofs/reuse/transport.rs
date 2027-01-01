// Re-verifies saved proof evidence against a consumer's own goal and hypotheses, and transports proof DAGs across value/hypothesis renamings.

use super::*;

/// Re-verifies saved evidence for `obligation` of `machine`: the goal and
/// hypotheses are this consumer's own, the proof evidence is the saved one.
#[cfg(any(test, feature = "test-support"))]
pub fn reverify(
    scope: &mut crate::ContractCheckingScope<'_>,
    machine: MachineId,
    obligation: ObligationId,
    saved: &ProofEvidenceEnvelope,
    _activity: &mut crate::ProofSearchActivity,
) -> Checked<Evidence> {
    crate::minted::width_questions_are_minted(scope.source())?;
    let (formed, checking, _, _) = scope.checking();
    let module = formed.source();
    let tables = checking.machines.get_mut(machine).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            "no such machine",
        )
    })?;
    let inhabitation = crate::discharge::prepare_inhabitation(module, machine)?;
    crate::discharge::with_prepared_machine(
        formed,
        None,
        None,
        None,
        false,
        machine,
        tables,
        &inhabitation,
        crate::minted::ClaimRows::Alone,
        |prepared, tables| {
            let row = *terminal_check_tables::row(
                &tables.obligations,
                obligation,
                machine,
                Construct::Obligation(obligation),
            )?;
            let goal = {
                let mut goal_ctx = crate::discharge::GoalBuildContext {
                    module: prepared.module,
                    lowered: prepared.lowered,
                    storage: prepared.storage,
                    references: prepared.references,
                    id: machine,
                    tables,
                    types: prepared.types,
                    ranking_bindings: prepared.ranking_bindings,
                    join_predicates: None,
                };
                crate::goal(&mut goal_ctx, obligation, &row.kind)?
            };
            let hypotheses =
                crate::hypotheses(prepared.graph, tables, machine, obligation, row.created_at)?;
            // `decide_indexed` tries the goal's backward cone first (`narrowed_cone`),
            // while undirected paths narrow to the goal's connected component
            // (`connected`) and fallbacks use the full context. Reconstruct the same
            // premise view from the consumer's available rows.
            let mut knowledge = crate::KnowledgeIndex::new(prepared.graph, tables)?;
            if let crate::NarrowedKnowledge::Narrowed(cone) = knowledge.narrowed_cone(
                prepared.graph,
                tables,
                machine,
                Construct::Obligation(obligation),
                row.created_at,
                &goal,
            )? && let Ok(evidence) = crate::verify(
                prepared.context,
                machine,
                obligation,
                goal.clone(),
                cone,
                saved.clone(),
            ) {
                return Ok(evidence);
            }
            if let Some(narrowed) = crate::connected(&goal, &hypotheses)
                && let Ok(evidence) = crate::verify(
                    prepared.context,
                    machine,
                    obligation,
                    goal.clone(),
                    narrowed,
                    saved.clone(),
                )
            {
                return Ok(evidence);
            }
            crate::verify(
                prepared.context,
                machine,
                obligation,
                goal,
                hypotheses,
                saved.clone(),
            )
        },
    )
    .map(|(_, evidence, _)| evidence)
}

/// A guarantee proved once over a callee's formals, re-verified at one call.
///
/// The consumer forms the instance itself from its own module: the callee's
/// `ensures` clause and every `requires` clause with each formal replaced by
/// this call's actual, and the saved proof evidence with the same replacement.
/// The kernel decides that instance; no search runs. The instance holds only
/// under the callee's `requires`, so the call's own requirement obligations
/// must already be discharged at this site (`discharge`); otherwise the call
/// is refused here.
///
/// This is substitution of actuals for formals, not type-parameter
/// instantiation: the subset has no generics. A proof evidence record that names any
/// callee value other than a formal (a local, a constant's result) cannot be
/// moved to the caller and is refused.
#[cfg(any(test, feature = "test-support"))]
pub fn reverify_at_call(
    scope: &crate::ContractCheckingScope<'_>,
    discharge: &Discharge,
    caller: MachineId,
    invocation: InvocationId,
    clause: u32,
    saved: &ProofEvidenceEnvelope,
    _activity: &mut crate::ProofSearchActivity,
) -> Checked<AcceptedFact> {
    let elaboration = scope.source();
    crate::minted::width_questions_are_minted(elaboration)?;
    let concerns = Construct::Invocation(invocation);
    let refuse = |reason, detail| refusal(reason, caller, concerns, detail);
    let tables = terminal_check_tables::row(
        &elaboration.tables.machines,
        caller,
        caller,
        Construct::Machine,
    )?;
    let row = terminal_check_tables::row(&tables.invocations, invocation, caller, concerns)?;
    let lowered = crate::terminal_machine(&elaboration.module.machines, caller, caller)?;
    let call =
        crate::call_contracts::invocation(&elaboration.module, lowered, tables, invocation, row)?;
    let actuals = crate::scalar_actuals(&row.actuals);
    let verdicts =
        &terminal_check_tables::row(&discharge.machines, caller, caller, Construct::Machine)?
            .verdicts;
    for requirement in &row.requirements {
        if !matches!(verdicts.get(*requirement), Some(Ok(_))) {
            return Err(refuse(
                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                "the call's requirement is not discharged at this site",
            ));
        }
    }
    let contract = &call.contract;
    let ensures = usize::try_from(clause)
        .ok()
        .and_then(|clause| contract.ensures.clause(clause))
        .ok_or_else(|| {
            refuse(
                RefusalReason::ForeignIdentity,
                "callee has no such ensures clause",
            )
        })?;
    let foreign = |detail| refuse(RefusalReason::ForeignIdentity, detail);
    // Scalar formals only: a clause over a field of a record formal is
    // refused by these bindings, not partly stated.
    let instance = |clause: &Proposition| {
        crate::substitute(
            clause,
            &mut ScalarActuals {
                actuals: &actuals,
                result: None,
                tables,
            },
        )
        .map_err(|unbound| unbound.refusal(caller, concerns))
    };
    let goal = instance(&ensures.proposition)?;
    let assumptions = contract
        .requires
        .iter()
        .map(instance)
        .collect::<Checked<Vec<_>>>()?;
    // Formals become this call's actuals; the hypotheses the proof evidence
    // cites keep their positions, because the assumptions given to the
    // kernel below are the callee's `requires` in clause order.
    let proof = Transport {
        scalar_type: &Some,
        value: &|value, scalar_type| {
            formal_actual(&actuals, tables, value, scalar_type).map(Moved::Value)
        },
        assumption: &|index, _| Ok(Cited::Index(index)),
        axiom: &|index| Ok(index),
    }
    .proof_evidence(&saved.proof)
    .map_err(|refused| {
        refused.unwrap_or_else(|| {
            foreign("the proof evidence names a callee value that is not a formal")
        })
    })?;
    let context = PropositionContext::from_value_types(
        tables
            .values
            .iter()
            .map(|(value, row)| (value, row.scalar_type)),
    )
    .map_err(|_| foreign("value types do not form a proposition context"))?;
    artifacts::compile_timings::counters::record_kernel_verification();
    verify_obligation(
        &context,
        &Obligation {
            id: ensures.obligation,
            proposition: goal,
            class: ObligationClass::Derivable,
        },
        &assumptions,
        &[],
        EvidenceRoute::ProofEvidenceDerived(ProofEvidenceEnvelope {
            identity: saved.identity,
            proof_system_marker: saved.proof_system_marker,
            proof: &proof,
        }),
    )
    .map_err(|error| {
        refusal(
            RefusalReason::Unproved(UnprovedCause::KernelRefused),
            caller,
            concerns,
            &format!("kernel {error}"),
        )
    })
}

/// The caller's actual for callee formal `value` (callee value `i + 1` is
/// actual `i`), when the actual has the formal's type.
#[cfg(any(test, feature = "test-support"))]
pub(super) fn formal_actual(
    actuals: &[ValueId],
    tables: &MachineTables,
    value: ValueId,
    scalar_type: ScalarType,
) -> Option<ValueId> {
    let actual = *actuals.get(usize::try_from(value.get() - 1).ok()?)?;
    (tables.values.get(actual)?.scalar_type == scalar_type).then_some(actual)
}

/// What a value a proof evidence record names becomes where the proof evidence is moved
/// to: the destination's value, or, for a value parameter the destination
/// has bound, the literal it is bound to.
pub(super) enum Moved {
    Value(ValueId),
    Literal(semantic_vocabulary::IntegerValue),
}

/// What a hypothesis a proof evidence record cites becomes where the proof evidence is
/// moved to: the position of the same hypothesis there, or, where the
/// destination does not assume it, a proof of it from what the destination
/// does assume.
pub(super) enum Cited {
    Index(usize),
    Proof(ProofNode),
}

/// Moves a proof evidence record into another program: every value it names becomes
/// the destination's value, and every hypothesis it cites the destination's.
/// The result is only a candidate; the kernel decides it against the
/// destination's own goal and hypotheses. A value with no counterpart, or a
/// term or rule form this does not list, makes the whole move fail: a
/// partial rename would leave the proof evidence naming the source's values.
pub(super) struct Transport<
    'a,
    FSt: Fn(ScalarType) -> Option<ScalarType>,
    FV: Fn(ValueId, ScalarType) -> Option<Moved>,
    FA: Fn(usize, &Proposition) -> Checked<Cited>,
    FX: Fn(usize) -> Checked<usize>,
> {
    pub(super) scalar_type: &'a FSt, // Maps source scalar types; returning `None` aborts the whole transport.
    pub(super) value: &'a FV, // Maps each source value to a destination value or bound integer literal.
    /// A cited assumption's position at the source, with what it concludes
    /// once moved.
    pub(super) assumption: &'a FA, // Re-indexes or splices a subproof for each cited source assumption.
    pub(super) axiom: &'a FX, // Re-indexes each cited semantic axiom in the destination's axiom table.
}

const EMPTY_TRANSPORT_BUCKET: u32 = u32::MAX;

// Open-addressed memo table keyed by source `Arc<ProofNode>` address so shared
// subproofs stay shared in the transported DAG instead of expanding exponentially.
#[derive(Default)]
pub(super) struct TransportedProofIndex {
    entries: Vec<(usize, std::sync::Arc<ProofNode>)>, // Dense storage of `(source_ptr, transported_node)` pairs.
    buckets: Vec<u32>, // Power-of-two linear-probing table of indices into `entries`, or `EMPTY_TRANSPORT_BUCKET`.
}

impl TransportedProofIndex {
    fn hash_address(node_address: usize) -> usize {
        let mixed = (node_address as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn get(&self, node_address: usize) -> Option<&std::sync::Arc<ProofNode>> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_address(node_address) & bucket_mask;
        for _ in 0..self.buckets.len() {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_TRANSPORT_BUCKET {
                return None;
            }
            let (entry_address, entry_node) = &self.entries[entry_slot as usize];
            if *entry_address == node_address {
                return Some(entry_node);
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
        None
    }

    fn insert(&mut self, node_address: usize, transported: std::sync::Arc<ProofNode>) {
        let next_entry_count = self.entries.len() + 1;
        // Integer cross-multiplication checks the 70% load-factor ceiling without division or floats.
        if self.buckets.is_empty() || next_entry_count * 10 > self.buckets.len() * 7 {
            let next_capacity = if self.buckets.is_empty() {
                16
            } else {
                self.buckets.len() * 2
            };
            let mut next_buckets = vec![EMPTY_TRANSPORT_BUCKET; next_capacity];
            let bucket_mask = next_capacity - 1;
            for (entry_index, (entry_address, _)) in self.entries.iter().enumerate() {
                let mut bucket_index = Self::hash_address(*entry_address) & bucket_mask;
                while next_buckets[bucket_index] != EMPTY_TRANSPORT_BUCKET {
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
                next_buckets[bucket_index] =
                    u32::try_from(entry_index).expect("TransportedProofIndex index overflow");
            }
            self.buckets = next_buckets;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_address(node_address) & bucket_mask;
        loop {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_TRANSPORT_BUCKET {
                let next_entry_slot = u32::try_from(self.entries.len())
                    .expect("TransportedProofIndex entry overflow");
                self.entries.push((node_address, transported));
                self.buckets[bucket_index] = next_entry_slot;
                return;
            }
            let (entry_address, entry_node) = &mut self.entries[entry_slot as usize];
            if *entry_address == node_address {
                *entry_node = transported;
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }
}

impl<'a, FSt, FV, FA, FX> Transport<'a, FSt, FV, FA, FX>
where
    FSt: Fn(ScalarType) -> Option<ScalarType>,
    FV: Fn(ValueId, ScalarType) -> Option<Moved>,
    FA: Fn(usize, &Proposition) -> Checked<Cited>,
    FX: Fn(usize) -> Checked<usize>,
{
    #[cfg(test)]
    pub(super) fn with_scalar_type<'b, FSt2: Fn(ScalarType) -> Option<ScalarType>>(
        &self,
        scalar_type: &'b FSt2,
    ) -> Transport<'b, FSt2, FV, FA, FX>
    where
        'a: 'b,
    {
        Transport {
            scalar_type,
            value: self.value,
            assumption: self.assumption,
            axiom: self.axiom,
        }
    }

    /// The moved proof evidence, or the refusal of a hypothesis it cites;
    /// `None` when a value, term or rule form has no counterpart.
    pub(super) fn proof_evidence(&self, node: &ProofNode) -> Result<ProofNode, Option<Refusal>> {
        let mut shared = TransportedProofIndex::default();
        self.node(node, &mut shared)
    }

    pub(super) fn value(&self, value: ValueId, scalar_type: ScalarType) -> Option<Moved> {
        (self.value)(value, scalar_type)
    }

    pub(super) fn scalar_type(&self, scalar: ScalarType) -> Option<ScalarType> {
        (self.scalar_type)(scalar)
    }

    pub(super) fn integer_type(
        &self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Option<semantic_vocabulary::IntegerType> {
        self.scalar_type(ScalarType::Integer(integer))?.as_integer()
    }

    pub(super) fn cited_axiom(&self, index: usize) -> Result<usize, Option<Refusal>> {
        (self.axiom)(index).map_err(Some)
    }

    pub(super) fn term(&self, term: &ScalarTerm) -> Option<ScalarTerm> {
        Some(match term {
            ScalarTerm::Value { id, scalar_type } => match self.value(*id, *scalar_type)? {
                Moved::Value(value) => ScalarTerm::value(value, self.scalar_type(*scalar_type)?),
                Moved::Literal(value) => ScalarTerm::Integer {
                    scalar_type: self.scalar_type(*scalar_type)?.as_integer()?,
                    value,
                },
            },
            ScalarTerm::Integer { scalar_type, value } => {
                ScalarTerm::integer(self.integer_type(*scalar_type)?, *value).ok()?
            }
            ScalarTerm::Boolean(_) => term.clone(),
            ScalarTerm::IeeeFloatLiteral(value) => {
                (self.scalar_type(ScalarType::IeeeFloat(value.format()))?
                    == ScalarType::IeeeFloat(value.format()))
                .then_some(())?;
                term.clone()
            }
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } => ScalarTerm::ExactIntegerAdd {
                scalar_type: self.integer_type(*scalar_type)?,
                left: Box::new(self.term(left)?),
                right: Box::new(self.term(right)?),
            },
            ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } => ScalarTerm::ExactIntegerSubtract {
                scalar_type: self.integer_type(*scalar_type)?,
                left: Box::new(self.term(left)?),
                right: Box::new(self.term(right)?),
            },
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } => ScalarTerm::ExactIntegerMultiply {
                scalar_type: self.integer_type(*scalar_type)?,
                left: Box::new(self.term(left)?),
                right: Box::new(self.term(right)?),
            },
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => return None,
        })
    }

    pub(super) fn math(&self, term: &IntegerMathTerm) -> Option<IntegerMathTerm> {
        Some(match term {
            IntegerMathTerm::IntegerLiteral(_) => term.clone(),
            IntegerMathTerm::MathValue { source_type, value } => {
                match self.value(*value, ScalarType::Integer(*source_type))? {
                    Moved::Value(value) => IntegerMathTerm::MathValue {
                        source_type: self.integer_type(*source_type)?,
                        value,
                    },
                    // The mathematical integer a literal embeds as, which is
                    // how the kernel denotes a literal operand.
                    Moved::Literal(value) => IntegerMathTerm::embed(ScalarTerm::Integer {
                        scalar_type: self.integer_type(*source_type)?,
                        value,
                    })?,
                }
            }
            IntegerMathTerm::Add(left, right) => {
                IntegerMathTerm::Add(Box::new(self.math(left)?), Box::new(self.math(right)?))
            }
            IntegerMathTerm::Subtract(left, right) => {
                IntegerMathTerm::Subtract(Box::new(self.math(left)?), Box::new(self.math(right)?))
            }
            IntegerMathTerm::Multiply(left, right) => {
                IntegerMathTerm::Multiply(Box::new(self.math(left)?), Box::new(self.math(right)?))
            }
            IntegerMathTerm::ShiftLeft { value, count } => IntegerMathTerm::ShiftLeft {
                value: Box::new(self.math(value)?),
                count: Box::new(self.math(count)?),
            },
            IntegerMathTerm::Quotient(left, right) => {
                IntegerMathTerm::Quotient(Box::new(self.math(left)?), Box::new(self.math(right)?))
            }
            IntegerMathTerm::Remainder(left, right) => {
                IntegerMathTerm::Remainder(Box::new(self.math(left)?), Box::new(self.math(right)?))
            }
            IntegerMathTerm::Embed(_) => return None,
        })
    }

    pub(super) fn proposition(&self, proposition: &Proposition) -> Option<Proposition> {
        let all = |parts: &[Proposition]| {
            parts
                .iter()
                .map(|part| self.proposition(part))
                .collect::<Option<Vec<_>>>()
        };
        Some(match proposition {
            Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                Proposition::DeclarationIdentity(
                    clause
                        .map_float_sources::<&'static str>(|source| {
                            self.term(source)
                                .ok_or("float meaning source cannot be transported")
                        })
                        .ok()?,
                )
            }
            Proposition::FloatIntegerConversion(clause) => {
                let mut mapped = clause.clone();
                mapped.source = self.term(&clause.source)?;
                mapped.result = self.term(&clause.result)?;
                mapped.validate().ok()?;
                Proposition::FloatIntegerConversion(mapped)
            }
            Proposition::IeeeFloatIntegerExact { source, target } => {
                Proposition::IeeeFloatIntegerExact {
                    source: self.term(source)?,
                    target: *target,
                }
            }
            Proposition::IntegerIeeeFloatExact { source, target } => {
                Proposition::IntegerIeeeFloatExact {
                    source: self.term(source)?,
                    target: *target,
                }
            }
            Proposition::Truth | Proposition::Falsehood => proposition.clone(),
            Proposition::Equal(left, right) => {
                Proposition::Equal(self.term(left)?, self.term(right)?)
            }
            Proposition::LessThan(left, right) => {
                Proposition::LessThan(self.term(left)?, self.term(right)?)
            }
            Proposition::LessOrEqual(left, right) => {
                Proposition::LessOrEqual(self.term(left)?, self.term(right)?)
            }
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                let mut left = self.term(left)?;
                let mut right = self.term(right)?;
                if left.scalar_type() != ScalarType::IeeeFloat(*format)
                    || right.scalar_type() != ScalarType::IeeeFloat(*format)
                {
                    return None;
                }
                if kind.is_symmetric() && left > right {
                    std::mem::swap(&mut left, &mut right);
                }
                Proposition::ScalarIeeeFloatComparison {
                    kind: *kind,
                    format: *format,
                    left,
                    right,
                }
            }
            Proposition::IntegerMathEqual(left, right) => {
                let mapped_left = self.math(left)?;
                let mapped_right = self.math(right)?;
                if mapped_left <= mapped_right {
                    Proposition::IntegerMathEqual(mapped_left, mapped_right)
                } else {
                    Proposition::IntegerMathEqual(mapped_right, mapped_left)
                }
            }
            Proposition::IntegerMathLessThan(left, right) => {
                Proposition::IntegerMathLessThan(self.math(left)?, self.math(right)?)
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                Proposition::IntegerMathLessOrEqual(self.math(left)?, self.math(right)?)
            }
            Proposition::Conjunction(parts) => Proposition::Conjunction(all(parts)?),
            Proposition::Disjunction(parts) => Proposition::Disjunction(all(parts)?),
            Proposition::Implication {
                premise,
                conclusion,
            } => Proposition::Implication {
                premise: Box::new(self.proposition(premise)?),
                conclusion: Box::new(self.proposition(conclusion)?),
            },
            Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_)
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
        })
    }

    pub(super) fn shared_node(
        &self,
        node: &std::sync::Arc<ProofNode>,
        shared: &mut TransportedProofIndex,
    ) -> Result<std::sync::Arc<ProofNode>, Option<Refusal>> {
        let address = std::sync::Arc::as_ptr(node) as usize;
        if let Some(existing) = shared.get(address) {
            return Ok(existing.clone());
        }
        let built = std::sync::Arc::new(self.node(node, shared)?);
        shared.insert(address, built.clone());
        Ok(built)
    }

    pub(super) fn shared_nodes(
        &self,
        children: &[std::sync::Arc<ProofNode>],
        shared: &mut TransportedProofIndex,
    ) -> Result<Vec<std::sync::Arc<ProofNode>>, Option<Refusal>> {
        children
            .iter()
            .map(|child| self.shared_node(child, shared))
            .collect()
    }

    pub(super) fn node(
        &self,
        node: &ProofNode,
        shared: &mut TransportedProofIndex,
    ) -> Result<ProofNode, Option<Refusal>> {
        let rule = match &node.rule {
            ProofRule::Primitive(_) => node.rule.clone(),
            ProofRule::SemanticAxiom { index } => ProofRule::SemanticAxiom {
                index: self.cited_axiom(*index)?,
            },
            ProofRule::Assumption { index } => {
                match (self.assumption)(*index, &self.proposition(&node.conclusion).ok_or(None)?)
                    .map_err(Some)?
                {
                    Cited::Index(index) => ProofRule::Assumption { index },
                    // The destination does not assume this hypothesis; the proof
                    // of it stands where the citation stood, and must conclude
                    // exactly what was cited.
                    Cited::Proof(proof) => {
                        return (proof.conclusion
                            == self.proposition(&node.conclusion).ok_or(None)?)
                        .then_some(proof)
                        .ok_or(None);
                    }
                }
            }
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            } => ProofRule::ValueEqualityTransport {
                premise: self.shared_node(premise, shared)?,
                equalities: self.shared_nodes(equalities, shared)?,
            },
            ProofRule::PredicateDenotation { premise } => ProofRule::PredicateDenotation {
                premise: self.shared_node(premise, shared)?,
            },
            ProofRule::ConjunctionIntroduction(parts) => {
                ProofRule::ConjunctionIntroduction(self.shared_nodes(parts, shared)?)
            }
            ProofRule::IeeeFloatOrderChain(parts) => {
                ProofRule::IeeeFloatOrderChain(self.shared_nodes(parts, shared)?)
            }
            ProofRule::IntegerFloatExact => ProofRule::IntegerFloatExact,
            ProofRule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
            ProofRule::FloatIntegerConversion { premise, computed } => {
                ProofRule::FloatIntegerConversion {
                    premise: self.shared_node(premise, shared)?,
                    computed: match computed {
                        Some(proof) => Some(self.shared_node(proof, shared)?),
                        None => None,
                    },
                }
            }
            ProofRule::FloatMeaningNormalization(parts) => {
                ProofRule::FloatMeaningNormalization(self.shared_nodes(parts, shared)?)
            }
            ProofRule::IntegerMathRemainderZero(parts) => {
                ProofRule::IntegerMathRemainderZero(self.shared_nodes(parts, shared)?)
            }
            ProofRule::ConjunctionElimination {
                conjunction,
                conjunct,
            } => ProofRule::ConjunctionElimination {
                conjunction: self.shared_node(conjunction, shared)?,
                conjunct: *conjunct,
            },
            ProofRule::DisjunctionIntroduction { disjunct, index } => {
                ProofRule::DisjunctionIntroduction {
                    disjunct: self.shared_node(disjunct, shared)?,
                    index: *index,
                }
            }
            ProofRule::DisjunctionElimination {
                disjunction,
                branches,
            } => ProofRule::DisjunctionElimination {
                disjunction: self.shared_node(disjunction, shared)?,
                branches: self.shared_nodes(branches, shared)?,
            },
            ProofRule::ImplicationIntroduction { body } => ProofRule::ImplicationIntroduction {
                body: self.shared_node(body, shared)?,
            },
            ProofRule::ImplicationElimination {
                implication,
                premise,
            } => ProofRule::ImplicationElimination {
                implication: self.shared_node(implication, shared)?,
                premise: self.shared_node(premise, shared)?,
            },
            ProofRule::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            } => ProofRule::EqualityTransitivity {
                left_equals_middle: self.shared_node(left_equals_middle, shared)?,
                middle_equals_right: self.shared_node(middle_equals_right, shared)?,
            },
            ProofRule::EqualitySymmetry { equality } => ProofRule::EqualitySymmetry {
                equality: self.shared_node(equality, shared)?,
            },
            ProofRule::IntegerOrderWeakening { relation } => ProofRule::IntegerOrderWeakening {
                relation: self.shared_node(relation, shared)?,
            },
            ProofRule::IntegerOrderDiscreteness { relation } => {
                ProofRule::IntegerOrderDiscreteness {
                    relation: self.shared_node(relation, shared)?,
                }
            }
            ProofRule::IntegerPowerOfTwoOrder { order } => ProofRule::IntegerPowerOfTwoOrder {
                order: self.shared_node(order, shared)?,
            },
            ProofRule::IntegerMathOrderTranslation { relation, addend } => {
                ProofRule::IntegerMathOrderTranslation {
                    relation: self.shared_node(relation, shared)?,
                    addend: std::sync::Arc::new(self.math(addend).ok_or(None)?),
                }
            }
            ProofRule::IntegerMultiplyOrder {
                nonnegative,
                relation,
            } => ProofRule::IntegerMultiplyOrder {
                nonnegative: self.shared_node(nonnegative, shared)?,
                relation: self.shared_node(relation, shared)?,
            },
            ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
                ProofRule::IntegerOrderAntisymmetry {
                    forward: self.shared_node(forward, shared)?,
                    backward: self.shared_node(backward, shared)?,
                }
            }
            ProofRule::IntegerSubtractOrder {
                difference,
                positive,
            } => ProofRule::IntegerSubtractOrder {
                difference: self.shared_node(difference, shared)?,
                positive: self.shared_node(positive, shared)?,
            },
            ProofRule::IntegerAddOrder { sum, positive } => ProofRule::IntegerAddOrder {
                sum: self.shared_node(sum, shared)?,
                positive: self.shared_node(positive, shared)?,
            },
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => ProofRule::IntegerSubtractAntitone {
                smaller: self.shared_node(smaller, shared)?,
                larger: self.shared_node(larger, shared)?,
                order: self.shared_node(order, shared)?,
            },
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle,
                middle_less_or_equal_right,
            } => ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: self.shared_node(left_less_or_equal_middle, shared)?,
                middle_less_or_equal_right: self.shared_node(middle_less_or_equal_right, shared)?,
            },
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            } => ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: self.shared_node(left_to_middle, shared)?,
                middle_to_right: self.shared_node(middle_to_right, shared)?,
            },
            ProofRule::IntegerOrderSubstitution {
                relation,
                equality,
                endpoint,
            } => ProofRule::IntegerOrderSubstitution {
                relation: self.shared_node(relation, shared)?,
                equality: self.shared_node(equality, shared)?,
                endpoint: *endpoint,
            },
            ProofRule::IntegerAffineBound {
                root_bound,
                witness,
            } => ProofRule::IntegerAffineBound {
                root_bound: self.shared_node(root_bound, shared)?,
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: self.term(&witness.root).ok_or(None)?,
                    target: self.term(&witness.target).ok_or(None)?,
                    definition_axioms: witness
                        .definition_axioms
                        .iter()
                        .map(|index| self.cited_axiom(*index))
                        .collect::<Result<_, _>>()?,
                    literal_axioms: witness
                        .literal_axioms
                        .iter()
                        .map(|index| {
                            if let Some(index) = index {
                                self.cited_axiom(*index).map(Some)
                            } else {
                                Ok(None)
                            }
                        })
                        .collect::<Result<_, _>>()?,
                }),
            },
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => ProofRule::IntegerExactAddDefinitionBound {
                left_bound: self.shared_node(left_bound, shared)?,
                right_bound: self.shared_node(right_bound, shared)?,
                definition_axiom: self.cited_axiom(*definition_axiom)?,
            },
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: self.shared_node(left_bound, shared)?,
                right_bound: self.shared_node(right_bound, shared)?,
                definition_axiom: self.cited_axiom(*definition_axiom)?,
            },
            ProofRule::IntegerCastBound { .. }
            | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {
                return Err(None);
            }
        };
        Ok(ProofNode {
            conclusion: self.proposition(&node.conclusion).ok_or(None)?,
            rule,
        })
    }
}
