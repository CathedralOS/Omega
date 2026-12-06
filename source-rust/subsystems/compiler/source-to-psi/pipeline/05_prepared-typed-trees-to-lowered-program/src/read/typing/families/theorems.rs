//! Reading inductive theorem machines over value-indexed data families.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, MachineId, Proposition, ScalarTerm,
    ScalarType, StructuralCaseSubject, ValueId,
};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use super::{
    FamilyRank, FamilyRecord, FamilyTerm, FamilyTheorem, FamilyTheoremCase, FamilyValue,
    IndexBinding, index_place,
};
use crate::Unserved;
use crate::read::Program;
use crate::read::contracts::{ClauseScope, ResultTerm};
use crate::read::refuse_at;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, MemberSelection};
use crate::source_state::machine::Machine;
use crate::source_state::signature::SignatureContractKind;
use crate::source_state::state::State;
use crate::source_state::statement::{StatementNode, TransitionExit, TransitionTargetNode};
use crate::source_state::types::TypeReferenceHandle;

impl Program<'_> {
    /// Whether a type reference applies data indexed by values.
    pub(in crate::read) fn names_indexed_data(&self, reference: TypeReferenceHandle) -> bool {
        self.names_family(reference)
            .and_then(|symbol| self.typed.unique_data_definition_by_symbol(symbol))
            .is_some_and(|data| self.is_family(data))
    }

    /// The number of the scalar value that stands for index `position` of
    /// a family in its clauses.
    pub(super) fn index_identity(position: usize) -> Option<ValueId> {
        ValueId::new(position as u64 + 1)
    }

    /// Reads the body of a theorem over indexed data.
    pub(in crate::read) fn family_theorem(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
    ) -> Checked<FamilyTheorem> {
        let typed = self.typed;
        let unserved = |what| refuse_at(id, Unserved::Machine(what));
        let reject = |what| {
            crate::reject(
                id,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                what,
            )
        };
        let formals = typed
            .state_parameters
            .span(state.parameters)
            .ok_or_else(|| unserved("theorem over indexed data lost its parameters"))?;
        let evidence = formals
            .iter()
            .next()
            .ok_or_else(|| reject("theorem over indexed data without its evidence"))?;
        let own = self.value_type(id, evidence.type_reference)?;
        let family = self
            .family_of(own)
            .ok_or_else(|| reject("theorem over data that is not indexed"))?
            .clone();
        // The evidence is at the theorem's own parameters, in order: a
        // value for each index and a type for each type of the family.
        let parameters = typed.machine_type_parameters(machine);
        let at = self.family_arguments(id, &family, &[], evidence.type_reference)?;
        let mut values = Vec::new();
        let mut own = parameters.len() == family.arity();
        for (position, parameter) in parameters.iter().enumerate() {
            match (family.type_at(position), &parameter.kind) {
                (None, TypeParameterKind::Value { .. }) => {
                    own &= at.get(values.len()) == Some(&FamilyTerm::Name(parameter.symbol));
                    values.push(parameter.symbol);
                }
                (Some(_), TypeParameterKind::Type) => {}
                _ => own = false,
            }
        }
        if !own {
            return Err(unserved(
                "theorem over indexed data at other than its own value parameters in order",
            ));
        }
        // Each index as its clauses name it: an integer index is the
        // scalar value numbered from one, a data index the input at its
        // index place.
        let mut bindings = Vec::with_capacity(values.len());
        for (position, (symbol, index)) in values.iter().zip(&family.indices).enumerate() {
            let id = Self::index_identity(position)
                .ok_or_else(|| unserved("index identity overflow"))?;
            let place = index_place(position).ok_or_else(|| unserved("index place identity"))?;
            bindings.push(
                FamilyValue {
                    symbol: *symbol,
                    ..index.clone()
                }
                .binding(
                    |integer| ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Integer(integer),
                    },
                    || StructuralCaseSubject::new(place, Vec::new()),
                ),
            );
        }
        let saved = std::mem::take(&mut self.data_indices);
        let mut indices = Vec::new();
        self.bind(bindings, &mut indices);
        let read = self.family_theorem_body(id, machine, state, &family, &values, &indices);
        self.data_indices = saved;
        read
    }

    /// Splits the bindings of a family's values: the integers, added to a
    /// clause scope's `bound`, and the data, which the clause reader finds
    /// in `data_indices`.
    pub(super) fn bind(
        &mut self,
        bindings: Vec<IndexBinding>,
        bound: &mut Vec<(SymbolHandle, ScalarTerm)>,
    ) {
        for binding in bindings {
            match binding {
                IndexBinding::Scalar(symbol, term) => bound.push((symbol, term)),
                IndexBinding::Data(symbol, ty, subject) => {
                    self.data_indices.push((symbol, ty, subject));
                }
            }
        }
    }

    /// The body of a theorem over indexed data, read with the family's
    /// indices bound: `values` are the theorem's own value parameters, in
    /// order, and `indices` the integer ones as their clauses name them.
    fn family_theorem_body(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
        family: &FamilyRecord,
        values: &[SymbolHandle],
        indices: &[(SymbolHandle, ScalarTerm)],
    ) -> Checked<FamilyTheorem> {
        let typed = self.typed;
        let unserved = |what| refuse_at(id, Unserved::Machine(what));
        let formals = typed
            .state_parameters
            .span(state.parameters)
            .ok_or_else(|| unserved("theorem over indexed data lost its parameters"))?;
        let evidence = formals
            .iter()
            .next()
            .ok_or_else(|| unserved("theorem over indexed data without its evidence"))?;
        let clauses = |program: &mut Self,
                       contracts,
                       bound: &[(SymbolHandle, ScalarTerm)],
                       want: SignatureContractKind,
                       other: &'static str|
         -> Checked<Vec<Proposition>> {
            let scope = ClauseScope {
                slots: &[],
                values: &[],
                bound,
                // The clause's operators are selected under the state that
                // declares it.
                owner: state.symbol,
                result: ResultTerm::Absent("result in a theorem over indexed data"),
                formal_fields: false,
                logical: None,
                subject: None,
            };
            let mut read = Vec::new();
            for contract in crate::read::span(
                |span| typed.signature_contracts.span(span),
                contracts,
                id,
                "contract span",
            )?
            .iter()
            {
                if contract.kind != want {
                    return Err(unserved(other));
                }
                for fact in crate::read::span(
                    |span| typed.proof_facts.span(span),
                    contract.facts,
                    id,
                    "contract fact span",
                )?
                .iter()
                {
                    let fact = program.fact(id, fact)?;
                    read.push(program.clause(id, &scope, fact)?);
                }
            }
            Ok(read)
        };
        let ensures = clauses(
            self,
            machine.contracts,
            indices,
            SignatureContractKind::Ensures,
            "theorem over indexed data with a clause other than `ensures`",
        )?;
        if ensures.is_empty() {
            return Err(unserved(
                "theorem over indexed data that guarantees nothing",
            ));
        }
        let mut ensures_text = Vec::with_capacity(ensures.len());
        for contract in crate::read::span(
            |span| typed.signature_contracts.span(span),
            machine.contracts,
            id,
            "contract span",
        )? {
            for fact in crate::read::span(
                |span| typed.proof_facts.span(span),
                contract.facts,
                id,
                "contract fact span",
            )? {
                if let crate::source_state::domain::ProofFact::Expression(expression) = fact {
                    ensures_text.push(self.clause_text(&[], *expression));
                }
            }
        }
        // The body: the evidence held as the dispatch's subject, then one
        // arm per case.
        let statements = typed.statement_table.statements(state.statement_nodes);
        let Some((StatementNode::LocalData(subject), arms)) = statements.split_first() else {
            return Err(unserved(
                "theorem over indexed data whose body is not one dispatch on its evidence",
            ));
        };
        let names = |expression: ExpressionHandle, symbol: SymbolHandle| {
            expression.is_valid()
                && matches!(typed.expression_table.expression(expression),
                    ExpressionNode::Name(path) if path.symbol == symbol)
        };
        if !names(subject.initial_value, evidence.symbol) {
            return Err(unserved(
                "theorem over indexed data whose body is not one dispatch on its evidence",
            ));
        }
        let mut cases: Vec<Option<FamilyTheoremCase>> = vec![None; family.cases.len()];
        for arm in arms {
            let StatementNode::Transition(transition) = arm else {
                return Err(unserved(
                    "theorem over indexed data with a statement beside its dispatch",
                ));
            };
            let [pattern] = typed
                .statement_table
                .transition_patterns(transition.patterns)
            else {
                return Err(unserved("theorem dispatch arm without one case pattern"));
            };
            if !names(pattern.subject, subject.symbol)
                || transition.exit != TransitionExit::Ordinary
                || transition.continuation.is_valid()
                || !transition.proof_selectors.is_empty()
                || pattern.pattern.guard.is_valid()
                || !pattern.pattern.head.is_valid()
            {
                return Err(unserved("theorem dispatch arm that is no plain case arm"));
            }
            let arm_source = crate::SourceOrigin::of(transition.source_span);
            let reject_arm = |what| crate::reject(id, arm_source, what);
            let ExpressionNode::Name(head) =
                typed.expression_table.expression(pattern.pattern.head)
            else {
                return Err(reject_arm("theorem dispatch arm that names no case"));
            };
            let position = family
                .cases
                .iter()
                .position(|case| case.symbol == head.symbol)
                .ok_or_else(|| reject_arm("theorem dispatch arm that names no case"))?;
            if cases[position].is_some() {
                return Err(reject_arm("theorem dispatch with two arms for one case"));
            }
            let case = &family.cases[position];
            let mut read = FamilyTheoremCase {
                requires: Vec::new(),
                cited: vec![false; case.children.len()],
                source: Some(transition.source_span),
            };
            if !transition.target.is_valid() {
                return Err(reject_arm("theorem dispatch arm without a target"));
            }
            match typed.statement_table.transition_target(transition.target) {
                TransitionTargetNode::Terminal => {}
                TransitionTargetNode::Named {
                    path,
                    static_machine_parameter,
                    arguments,
                    evidence_arguments,
                    ..
                } if !static_machine_parameter.is_valid() && evidence_arguments.is_empty() => {
                    let arguments = typed.statement_table.expression_handles(*arguments);
                    self.family_step(
                        id,
                        machine,
                        family,
                        position,
                        values,
                        indices,
                        subject.symbol,
                        path.symbol,
                        arguments,
                        &mut read,
                    )?;
                }
                _ => {
                    return Err(unserved(
                        "theorem dispatch arm that neither ends nor calls a step",
                    ));
                }
            }
            let _ = case;
            cases[position] = Some(read);
        }
        let cases = cases
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                crate::reject(
                    id,
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "theorem dispatch without an arm for every case",
                )
            })?;
        // A citation of the theorem at a child rests on the theorem's rank
        // being smaller there: the evidence, of which the child is a part,
        // or one of its indices, which counts down to zero only if it
        // cannot be negative.
        let rank = match crate::source_state::ranking::resolve_machine_witness_subjects(
            typed, machine,
        )
        .as_deref()
        {
            None | Some([]) => None,
            Some([subject])
                if matches!(typed.expression_table.expression(*subject),
                        ExpressionNode::Name(path) if path.symbol == evidence.symbol) =>
            {
                Some(FamilyRank::Evidence)
            }
            Some([subject]) => {
                let position = match typed.expression_table.expression(*subject) {
                        ExpressionNode::Name(path) => {
                            values.iter().position(|value| *value == path.symbol)
                        }
                        _ => None,
                    }
                    .ok_or_else(|| {
                        unserved(
                            "theorem over indexed data ranked on other than its evidence or one of its indices",
                        )
                    })?;
                if family.indices[position].integer().is_none_or(|integer| {
                    integer.sign() != semantic_vocabulary::IntegerSign::Unsigned
                }) {
                    return Err(crate::reject(
                        id,
                        crate::SourceOrigin::of(typed.expression_table.source_span(*subject)),
                        "theorem over indexed data ranked on an index that is not an unsigned integer",
                    ));
                }
                Some(FamilyRank::Index(position as u32))
            }
            Some(_) => {
                return Err(unserved(
                    "theorem over indexed data ranked on other than its evidence or one of its indices",
                ));
            }
        };
        if rank.is_none() && cases.iter().any(|case| case.cited.contains(&true)) {
            return Err(unserved(
                "theorem over indexed data that cites itself without a rank",
            ));
        }
        Ok(FamilyTheorem {
            record: family.record,
            ensures,
            ensures_text,
            cases,
            rank,
        })
    }

    /// Reads the machine one arm of a theorem's dispatch calls: what it
    /// requires, and which children it cites the theorem at.
    #[allow(clippy::too_many_arguments)]
    fn family_step(
        &mut self,
        id: MachineId,
        theorem: &Machine,
        family: &FamilyRecord,
        position: usize,
        values: &[SymbolHandle],
        indices: &[(SymbolHandle, ScalarTerm)],
        subject: SymbolHandle,
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        read: &mut FamilyTheoremCase,
    ) -> Checked<()> {
        let typed = self.typed;
        let unserved = |what| refuse_at(id, Unserved::Machine(what));
        let reject_step = |what| {
            crate::reject(
                id,
                read.source.map_or(
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    crate::SourceOrigin::of,
                ),
                what,
            )
        };
        let case = &family.cases[position];
        let step = self
            .entered_machine(target)
            .and_then(|machine| typed.machine_by_symbol(machine))
            .filter(|step| self.enclosing_machine(step.symbol) == Some(theorem.symbol))
            .ok_or_else(|| {
                unserved("theorem dispatch arm that calls a machine declared outside the theorem")
            })?;
        let entry = typed
            .machine_states(step)
            .first()
            .filter(|entry| !entry.return_type.is_valid())
            .ok_or_else(|| reject_step("step of a theorem that returns a value"))?;
        let formals = typed
            .state_parameters
            .span(entry.parameters)
            .ok_or_else(|| unserved("step of a theorem lost its parameters"))?;
        if formals.len() != arguments.len() {
            return Err(reject_step(
                "step of a theorem called with the wrong number of arguments",
            ));
        }
        // Each formal of the step receives a payload value or a child of
        // the case, written as a member of the dispatch's subject.
        enum Received {
            Payload(usize),
            Child(usize),
        }
        let mut received = Vec::with_capacity(formals.len());
        for (formal, &argument) in formals.iter().zip(arguments) {
            let field = match typed.expression_table.expression(argument) {
                ExpressionNode::Member(member)
                    if matches!(typed.expression_table.expression(member.receiver),
                        ExpressionNode::Name(path) if path.symbol == subject) =>
                {
                    match member.selection {
                        MemberSelection::Field(field) => Some(field),
                        _ => None,
                    }
                }
                _ => None,
            }
            .ok_or_else(|| {
                unserved("step of a theorem called with other than the case's own payload")
            })?;
            let what = if let Some(payload) =
                case.payload.iter().position(|value| value.symbol == field)
            {
                if self.family_domain(id, formal.type_reference)? != case.payload[payload].domain {
                    return Err(reject_step(
                        "step of a theorem with a formal of another type",
                    ));
                }
                Received::Payload(payload)
            } else if let Some(child) = case.children.iter().position(|child| child.symbol == field)
            {
                if formal.relevance != language_core::BindingRelevance::Erased {
                    return Err(reject_step(
                        "step of a theorem that takes a child in a formal that is not erased",
                    ));
                }
                Received::Child(child)
            } else {
                return Err(unserved(
                    "step of a theorem called with other than the case's own payload",
                ));
            };
            received.push((formal.symbol, what));
        }
        // An argument a type or a call applies the family at, in the terms
        // the case's own declaration uses.
        let resolve = |terms: Vec<FamilyTerm>| -> Checked<Vec<FamilyTerm>> {
            terms
                .into_iter()
                .map(|term| {
                    term.map_names(&mut |symbol| {
                        if let Some(index) = values.iter().position(|parameter| *parameter == symbol)
                        {
                            Ok(FamilyTerm::Index(index as u32))
                        } else if let Some((_, Received::Payload(payload))) =
                            received.iter().find(|(formal, _)| *formal == symbol)
                        {
                            Ok(FamilyTerm::Payload(*payload as u32))
                        } else {
                            Err(unserved(
                                "step of a theorem that names a child at something other than an index or a payload value",
                            ))
                        }
                    })
                })
                .collect()
        };
        for (formal, (_, what)) in formals.iter().zip(&received) {
            if let Received::Child(child) = what {
                let at = resolve(self.family_arguments(id, family, &[], formal.type_reference)?)?;
                if at != case.children[*child].at {
                    return Err(reject_step(
                        "step of a theorem that takes a child at another index than the case declares",
                    ));
                }
            }
        }
        // What the step requires, with each scalar formal standing for the
        // payload value it receives.
        let mut bound = indices.to_vec();
        let mut bindings = Vec::new();
        for (symbol, what) in &received {
            if let Received::Payload(payload) = what {
                let value = &case.payload[*payload];
                let field = value
                    .field
                    .ok_or_else(|| unserved("payload value lost its field"))?;
                let root =
                    crate::body::self_place().ok_or_else(|| unserved("self place identity"))?;
                let path = vec![
                    CanonicalStructuralPathSegment::Case(case.case),
                    CanonicalStructuralPathSegment::Field(field),
                ];
                bindings.push(
                    FamilyValue {
                        symbol: *symbol,
                        ..value.clone()
                    }
                    .binding(
                        |scalar_type| ScalarTerm::IntegerField {
                            version: ContentPlaceVersion::Current,
                            root,
                            path: path.clone(),
                            scalar_type,
                        },
                        || StructuralCaseSubject::new(root, path.clone()),
                    ),
                );
            }
        }
        let held = self.data_indices.len();
        self.bind(bindings, &mut bound);
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: entry.symbol,
            result: ResultTerm::Absent("result in a step of a theorem"),
            formal_fields: false,
            logical: None,
            subject: None,
        };
        for contract in crate::read::span(
            |span| typed.signature_contracts.span(span),
            step.contracts,
            id,
            "contract span",
        )?
        .iter()
        {
            if contract.kind != SignatureContractKind::Requires {
                return Err(unserved(
                    "step of a theorem with a clause other than `requires`",
                ));
            }
            for fact in crate::read::span(
                |span| typed.proof_facts.span(span),
                contract.facts,
                id,
                "contract fact span",
            )?
            .iter()
            {
                let fact = self.fact(id, fact)?;
                read.requires.push(self.clause(id, &scope, fact)?);
            }
        }
        self.data_indices.truncate(held);
        // The step's body: calls of the theorem at a child, each at the
        // index the case declares for that child.
        for statement in typed.statement_table.statements(entry.statement_nodes) {
            let StatementNode::Call(call) = statement else {
                return Err(unserved(
                    "step of a theorem that does other than cite the theorem at a child",
                ));
            };
            let [argument] = typed.statement_table.expression_handles(call.arguments) else {
                return Err(unserved(
                    "step of a theorem that does other than cite the theorem at a child",
                ));
            };
            if self.entered_machine(call.target_symbol) != Some(theorem.symbol)
                || !call.receiver.is_empty()
                || !call.evidence_arguments.is_empty()
            {
                return Err(unserved(
                    "step of a theorem that does other than cite the theorem at a child",
                ));
            }
            let child = match typed.expression_table.expression(*argument) {
                ExpressionNode::Name(path) => {
                    received.iter().find_map(|(formal, what)| match what {
                        Received::Child(child) if *formal == path.symbol => Some(*child),
                        _ => None,
                    })
                }
                _ => None,
            }
            .ok_or_else(|| unserved("step of a theorem that cites it at other than a child"))?;
            let call_source = crate::SourceOrigin::of(call.source_span);
            if call.machine_arguments.len() != family.arity() {
                return Err(crate::reject(
                    id,
                    call_source,
                    "theorem cited without each of its parameters",
                ));
            }
            let mut at = Vec::with_capacity(family.indices.len());
            for (position, argument) in call.machine_arguments.iter().enumerate() {
                if family.type_at(position).is_some() {
                    continue;
                }
                if argument.application.is_some() || argument.evidence_projection.is_some() {
                    return Err(crate::reject(
                        id,
                        call_source,
                        "theorem cited at an index that is no value",
                    ));
                }
                at.push(match &argument.const_literal {
                    Some(literal) => {
                        FamilyTerm::Literal(literal.to_string().parse().map_err(|_| {
                            crate::reject(
                                id,
                                call_source,
                                "theorem cited at an index that is no integer",
                            )
                        })?)
                    }
                    None if argument.symbol.is_valid() => FamilyTerm::Name(argument.symbol),
                    None => {
                        return Err(crate::reject(
                            id,
                            call_source,
                            "theorem cited at an index that is no value",
                        ));
                    }
                });
            }
            if resolve(at)? != case.children[child].at {
                return Err(unserved(
                    "theorem cited at another index than the case declares for that child",
                ));
            }
            read.cited[child] = true;
        }
        Ok(())
    }
}
