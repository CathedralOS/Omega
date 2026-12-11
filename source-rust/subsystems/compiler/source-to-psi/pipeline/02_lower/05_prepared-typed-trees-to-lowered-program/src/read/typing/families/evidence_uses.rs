//! Tracking indexed-data evidence uses, definitions, and index operators across machines.

use semantic_vocabulary::{MachineId, Proposition, ScalarTerm, ScalarType, StructuralTypeId};
use source_text::SourceSpan;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use super::declarations::{foreign, reject_unpositioned};
use super::{FamilyDomain, FamilyTerm, FamilyValue, IndexOp};
use crate::read::Program;
use crate::read::contracts::{ClauseScope, ResultTerm};
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::ExpressionNode;
use crate::source_state::machine::Machine;
use crate::source_state::signature::SignatureContractKind;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

/// What a machine that runs does with evidence of indexed data: each value
/// it builds, checked to be passed and held only at the index it has.
#[derive(Debug, Clone)]
pub(crate) struct EvidenceUse {
    pub(crate) machine: SymbolHandle,
    pub(crate) name: String,
    /// The machine's value parameters, in declared order.
    pub(crate) parameters: Vec<FamilyValue>,
    /// What the machine requires of its value parameters: parameter `i` is
    /// the scalar value numbered `i + 1`. A requirement about anything else
    /// is left out; it is no hypothesis here.
    pub(crate) requires: Vec<Proposition>,
    pub(crate) constructions: Vec<Construction>,
    pub(crate) index_equalities: Vec<IndexEquality>,
}

/// One index equality obligation between two computed indices of the same
/// indexed family, proved via `LawProof::Integers`.
#[derive(Debug, Clone)]
pub(crate) struct IndexEquality {
    pub(crate) left: EvidenceTerm,
    pub(crate) right: EvidenceTerm,
    pub(crate) source: Option<SourceSpan>,
}

/// One value of indexed data a machine builds with a case literal.
#[derive(Debug, Clone)]
pub(crate) struct Construction {
    pub(crate) record: StructuralTypeId,
    /// The case's position in the family.
    pub(crate) case: usize,
    /// The index the value is declared at.
    pub(crate) at: Vec<EvidenceTerm>,
    /// The payload values, in declared order.
    pub(crate) payload: Vec<EvidenceTerm>,
    pub(crate) source: Option<SourceSpan>,
}

/// An index or payload value where a running machine names evidence: one
/// of the machine's own value parameters, a number, or integer arithmetic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum EvidenceTerm {
    Parameter(u32),
    Literal(i128),
    Binary(IndexOp, Box<EvidenceTerm>, Box<EvidenceTerm>),
}

impl EvidenceTerm {
    pub(crate) fn is_computed(&self) -> bool {
        matches!(self, Self::Binary(..))
    }
}

/// Indexed data as a running machine names it: the family and the index.
/// The types it is at are not kept: typed preparation has already refused
/// evidence built or passed at another type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Applied {
    pub(super) record: StructuralTypeId,
    pub(super) at: Vec<EvidenceTerm>,
}

/// The evidence a machine holds so far: each erased formal or local, with
/// what it is evidence of.
pub(super) type Held = Vec<(SymbolHandle, Applied)>;

/// The formals and locals of a machine that hold data with an erased field
/// of evidence, each with its type as written.
pub(super) type Holders = Vec<(SymbolHandle, TypeReferenceHandle)>;

/// An index as a type reference writes it (`written_index`).
#[derive(Debug, Clone)]
pub(super) enum WrittenIndex {
    Name(SymbolHandle),
    Literal(i128),
    Binary(IndexOp, Box<WrittenIndex>, Box<WrittenIndex>),
}

impl WrittenIndex {
    pub(super) fn to_family_term(&self, named: &impl Fn(SymbolHandle) -> FamilyTerm) -> FamilyTerm {
        match self {
            Self::Name(symbol) => named(*symbol),
            Self::Literal(value) => FamilyTerm::Literal(*value),
            Self::Binary(op, left, right) => FamilyTerm::Binary(
                *op,
                Box::new(left.to_family_term(named)),
                Box::new(right.to_family_term(named)),
            ),
        }
    }

    pub(super) fn every_name(&self, f: &mut impl FnMut(SymbolHandle) -> bool) -> bool {
        match self {
            Self::Name(symbol) => f(*symbol),
            Self::Literal(_) => true,
            Self::Binary(_, left, right) => left.every_name(f) && right.every_name(f),
        }
    }

    pub(super) fn to_evidence_term<E>(
        &self,
        own: &[SymbolHandle],
        missing: impl Copy + Fn() -> E,
    ) -> Result<EvidenceTerm, E> {
        match self {
            Self::Literal(value) => Ok(EvidenceTerm::Literal(*value)),
            Self::Name(symbol) => own
                .iter()
                .position(|parameter| *parameter == *symbol)
                .map(|position| EvidenceTerm::Parameter(position as u32))
                .ok_or_else(missing),
            Self::Binary(op, left, right) => Ok(EvidenceTerm::Binary(
                *op,
                Box::new(left.to_evidence_term(own, missing)?),
                Box::new(right.to_evidence_term(own, missing)?),
            )),
        }
    }
}

/// What a call writes for one parameter of what it calls.
#[derive(Debug, Clone)]
pub(super) enum Written {
    Value(EvidenceTerm),
    Type,
}

/// A definition that hands evidence on: its binders, each with whether it
/// is a value, and the index it takes and returns evidence at.
pub(super) struct HandedOn {
    pub(super) kinds: Vec<(SymbolHandle, bool)>,
    pub(super) terms: Vec<FamilyTerm>,
}

impl Program<'_> {
    /// Reads what every machine of the subject that runs does with evidence
    /// of indexed data.
    ///
    /// The ordinary reader lowers such evidence as a witness nothing reads
    /// (`evidence_witness`) and does not look at how it was built. This is
    /// where that is checked: a value is built only by a case literal in an
    /// erased local, each child of the literal is evidence at the index the
    /// case declares, and evidence is passed only to a formal that takes it
    /// at the index it has. What each literal's case requires of its values
    /// becomes a law of the signature for stage 06 to prove.
    pub(crate) fn evidence_uses(
        &mut self,
        id: MachineId,
        subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
        purpose: source_provenance::DependencyScope,
    ) -> Checked<()> {
        let typed = self.typed;
        for definition in typed.mathematical_definitions() {
            if self.returns_indexed_data(definition)
                && self.owned_by_subject(id, definition.symbol, subjects, purpose)?
            {
                self.evidence_definition(id, definition.symbol)
                    .map_err(|refusal| {
                        self.read_failure_at(refusal, definition.symbol, "the evidence")
                    })?;
            }
        }
        for machine in typed.machines() {
            // A theorem and its steps are read with the theorem. A copy
            // made for closed arguments does what its original does, which
            // is read here for every argument.
            if self.proof_machine(machine)
                || typed
                    .machine_instantiation(machine.symbol)
                    .map_err(|reason| foreign(id, reason))?
                    .is_some()
                || !self.owned_by_subject(id, machine.symbol, subjects, purpose)?
            {
                continue;
            }
            let read = self
                .evidence_use(id, machine)
                .map_err(|refusal| self.read_failure_at(refusal, machine.symbol, "the evidence"))?;
            if let Some(used) = read {
                self.evidence_uses.push(used);
            }
        }
        Ok(())
    }

    fn evidence_use(&mut self, id: MachineId, machine: &Machine) -> Checked<Option<EvidenceUse>> {
        let typed = self.typed;
        let reject = |what| reject_unpositioned(id, what);
        let invalid = |what| foreign(id, what);
        let mut parameters = Vec::new();
        let mut plain = true;
        for parameter in typed.machine_type_parameters(machine) {
            match parameter.kind {
                TypeParameterKind::Value { type_reference } => {
                    match self.scalar_type(id, type_reference) {
                        Ok(ScalarType::Integer(integer)) => parameters.push(FamilyValue {
                            symbol: parameter.symbol,
                            name: parameter.name.as_str().to_owned(),
                            domain: FamilyDomain::Integer(integer),
                            field: None,
                        }),
                        _ => plain = false,
                    }
                }
                TypeParameterKind::Type => {}
                _ => plain = false,
            }
        }
        let symbols: Vec<_> = parameters
            .iter()
            .map(|parameter| parameter.symbol)
            .collect();
        let own = symbols.as_slice();
        let mut held: Held = Vec::new();
        let mut holders: Holders = Vec::new();
        let mut constructions = Vec::new();
        let mut index_equalities = Vec::new();
        let mut found = false;
        for state in typed.machine_states(machine) {
            let formals = typed
                .state_parameters
                .span(state.parameters)
                .ok_or_else(|| invalid("machine lost its parameters"))?;
            for formal in formals.iter() {
                if self.holds_evidence(formal.type_reference) {
                    found = true;
                    self.complete_index_operators(id, machine.symbol, formal.type_reference)?;
                    holders.push((formal.symbol, formal.type_reference));
                    continue;
                }
                if !self.names_indexed_data(formal.type_reference) {
                    continue;
                }
                if formal.relevance != language_core::BindingRelevance::Erased {
                    return Err(reject("indexed data in a formal that is not erased"));
                }
                found = true;
                self.complete_index_operators(id, machine.symbol, formal.type_reference)?;
                let applied = self.evidence_type(id, own, formal.type_reference)?;
                held.push((formal.symbol, applied));
            }
            for statement in typed.statement_table.statements(state.statement_nodes) {
                found |= self.evidence_statement(
                    id,
                    machine.symbol,
                    own,
                    statement,
                    &mut held,
                    &mut holders,
                    &mut constructions,
                    &mut index_equalities,
                )?;
            }
        }
        if !found {
            return Ok(None);
        }
        if !plain {
            return Err(reject(
                "machine that holds indexed data and has a parameter that is neither an integer value nor a type",
            ));
        }
        // The machine's own requirements over its value parameters are what
        // a literal's case may rest on.
        let mut bound = Vec::with_capacity(parameters.len());
        for (position, parameter) in parameters.iter().enumerate() {
            bound.push((
                parameter.symbol,
                ScalarTerm::Value {
                    id: Self::index_identity(position)
                        .ok_or_else(|| invalid("index identity overflow"))?,
                    scalar_type: ScalarType::Integer(
                        parameter
                            .integer()
                            .ok_or_else(|| reject("evidence over a data index"))?,
                    ),
                },
            ));
        }
        let mut requires = Vec::new();
        if let Some(state) = typed.machine_states(machine).first() {
            let scope = ClauseScope {
                slots: &[],
                values: &[],
                bound: &bound,
                owner: state.symbol,
                result: ResultTerm::Absent("result in a requirement"),
                formal_fields: false,
                logical: None,
                subject: None,
            };
            for contract in crate::read::span(
                |span| typed.signature_contracts.span(span),
                machine.contracts,
                id,
                "contract span",
            )?
            .iter()
            {
                if contract.kind != SignatureContractKind::Requires {
                    continue;
                }
                for fact in crate::read::span(
                    |span| typed.proof_facts.span(span),
                    contract.facts,
                    id,
                    "contract fact span",
                )?
                .iter()
                {
                    // A requirement that names a formal or anything else
                    // this scope does not bind is not about the indices.
                    if let Ok(clause) = self
                        .fact(id, fact)
                        .and_then(|fact| self.clause(id, &scope, fact))
                    {
                        requires.push(clause);
                    }
                }
            }
        }
        Ok(Some(EvidenceUse {
            machine: machine.symbol,
            name: typed.symbols.display_path(machine.symbol, "::"),
            parameters,
            requires,
            constructions,
            index_equalities,
        }))
    }

    /// The family and index a type reference names, in the terms of the
    /// machine whose value parameters are `own`.
    pub(super) fn evidence_type(
        &mut self,
        id: MachineId,
        own: &[SymbolHandle],
        reference: TypeReferenceHandle,
    ) -> Checked<Applied> {
        let reject = |what| reject_unpositioned(id, what);
        let value_type = self.value_type(id, reference)?;
        let family = self
            .family_of(value_type)
            .ok_or_else(|| reject("evidence of data that is not indexed"))?
            .clone();
        let at = self
            .family_arguments(id, &family, &[], reference)?
            .into_iter()
            .map(|term| {
                term.try_to_evidence(&mut |leaf| match leaf {
                    FamilyTerm::Literal(value) => Ok(EvidenceTerm::Literal(*value)),
                    FamilyTerm::Name(symbol) => own
                        .iter()
                        .position(|parameter| *parameter == *symbol)
                        .map(|position| EvidenceTerm::Parameter(position as u32))
                        .ok_or_else(|| {
                            reject(
                                "indexed data at an index that is neither a number nor one of the machine's value parameters",
                            )
                        }),
                    FamilyTerm::Index(_) | FamilyTerm::Payload(_) => Err(reject(
                        "indexed data at one of its own indices outside its declaration",
                    )),
                    FamilyTerm::Binary(..) => unreachable!(),
                })
            })
            .collect::<Checked<_>>()?;
        Ok(Applied {
            record: family.record,
            at,
        })
    }

    /// Whether a mathematical definition's result is indexed data.
    pub(crate) fn returns_indexed_data(
        &self,
        definition: &crate::source_state::mathematical::MathematicalDefinition,
    ) -> bool {
        use crate::source_state::mathematical::MathematicalType;
        let typed = self.typed;
        typed.mathematical_types.is_valid(definition.result)
            && matches!(typed.mathematical_type(definition.result),
                MathematicalType::Ordinary(reference) if self.names_indexed_data(*reference))
    }

    /// The type a definition that hands evidence on takes and returns, when
    /// it is one: `let retain<Length: u64, Total: u64>(value: Vector<Length,
    /// Total>): Vector<Length, Total> = value;`. Its one parameter and its
    /// result are at the same index and its body is that parameter, so
    /// applying it changes neither the evidence nor its index.
    pub(super) fn evidence_definition(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<Option<HandedOn>> {
        use crate::source_state::mathematical::{MathematicalBody, MathematicalType};
        let typed = self.typed;
        let reject = |what| reject_unpositioned(id, what);
        let Some(definition) = typed
            .mathematical_definitions()
            .iter()
            .find(|definition| definition.symbol == symbol)
            .filter(|definition| self.returns_indexed_data(definition))
        else {
            return Ok(None);
        };
        let refused =
            || reject("definition that returns indexed data other than the evidence it takes");
        let MathematicalType::Ordinary(result) = typed.mathematical_type(definition.result) else {
            return Err(refused());
        };
        let parameters = typed.mathematical_parameters(definition.parameters);
        let mut parameters = parameters.iter();
        let (Some(parameter), None) = (parameters.next(), parameters.next()) else {
            return Err(refused());
        };
        let MathematicalType::Ordinary(taken) = typed.mathematical_type(parameter.ty) else {
            return Err(refused());
        };
        let MathematicalBody::Definition(body) = definition.body else {
            return Err(refused());
        };
        if !matches!(typed.expression_table.expression(body),
            ExpressionNode::Name(path) if path.symbol == parameter.symbol)
        {
            return Err(refused());
        }
        let own = self.value_type(id, *result)?;
        let family = self
            .family_of(own)
            .ok_or_else(|| reject("evidence of data that is not indexed"))?
            .clone();
        let declared = typed.data_type_parameters.span_or_empty(definition.binders);
        let binders: Vec<_> = declared
            .iter()
            .map(|binder| (binder.name.as_str().to_owned(), binder.symbol))
            .collect();
        let kinds: Vec<_> = declared
            .iter()
            .map(|binder| {
                (
                    binder.symbol,
                    matches!(binder.kind, TypeParameterKind::Value { .. }),
                )
            })
            .collect();
        let terms = self.family_arguments_within(id, &family, &[], &binders, *taken)?;
        if self.family_arguments_within(id, &family, &[], &binders, *result)? != terms {
            return Err(refused());
        }
        Ok(Some(HandedOn { kinds, terms }))
    }

    /// Completes any builtin arithmetic operators inside `ConstExpression`
    /// index arguments of `reference` so open computed indices (`1 + Length`)
    /// do not leave unresolved `CheckedOperator` selections.
    pub(in crate::read) fn complete_index_operators(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
    ) -> Checked<()> {
        if !reference.is_valid()
            || !self
                .typed
                .type_reference_table
                .contains_type_reference(reference)
        {
            return Ok(());
        }
        match self.typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Generic { .. } | TypeReferenceNode::ConstExpression(_) => {}
            _ => return Ok(()),
        }
        let mut operators = Vec::new();
        let mut type_inline = [TypeReferenceHandle::default(); 16];
        let mut type_inline_len = 1usize;
        type_inline[0] = reference;
        let mut type_spill = Vec::new();
        let mut expr_inline = [crate::source_state::expression::ExpressionHandle::default(); 16];
        let mut expr_spill = Vec::new();
        while let Some(current) = if let Some(handle) = type_spill.pop() {
            Some(handle)
        } else if type_inline_len > 0 {
            type_inline_len -= 1;
            Some(type_inline[type_inline_len])
        } else {
            None
        } {
            if !self
                .typed
                .type_reference_table
                .contains_type_reference(current)
            {
                continue;
            }
            match self.typed.type_reference_table.type_reference(current) {
                TypeReferenceNode::Generic { arguments, .. } => {
                    for &arg in self
                        .typed
                        .type_reference_table
                        .type_reference_handles(*arguments)
                    {
                        if type_inline_len < type_inline.len() {
                            type_inline[type_inline_len] = arg;
                            type_inline_len += 1;
                        } else {
                            type_spill.push(arg);
                        }
                    }
                }
                TypeReferenceNode::ConstExpression(root) => {
                    if !self.typed.expression_table.expression_is_valid(*root) {
                        continue;
                    }
                    let ExpressionNode::Binary(root_binary) =
                        self.typed.expression_table.expression(*root)
                    else {
                        continue;
                    };
                    operators.push(*root);
                    let mut expr_inline_len = 2usize;
                    expr_inline[0] = root_binary.left;
                    expr_inline[1] = root_binary.right;
                    while let Some(expr) = if let Some(handle) = expr_spill.pop() {
                        Some(handle)
                    } else if expr_inline_len > 0 {
                        expr_inline_len -= 1;
                        Some(expr_inline[expr_inline_len])
                    } else {
                        None
                    } {
                        if !self.typed.expression_table.expression_is_valid(expr) {
                            continue;
                        }
                        if let ExpressionNode::Binary(binary) =
                            self.typed.expression_table.expression(expr)
                        {
                            operators.push(expr);
                            for child in [binary.left, binary.right] {
                                if expr_inline_len < expr_inline.len() {
                                    expr_inline[expr_inline_len] = child;
                                    expr_inline_len += 1;
                                } else {
                                    expr_spill.push(child);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if !operators.is_empty() {
            self.complete_anonymous_operators(id, owner, &operators)?;
        }
        Ok(())
    }
}
