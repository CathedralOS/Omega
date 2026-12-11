//! Reading statements, calls, and initializers for indexed-data evidence transport.

use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use super::declarations::reject_unpositioned;
use super::evidence_uses::{
    Applied, Construction, EvidenceTerm, Held, Holders, IndexEquality, Written,
};
use super::{FamilyRecord, FamilyTerm};
use crate::read::Program;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::statement::{StatementNode, TransitionTargetNode};

impl Program<'_> {
    #[cfg(test)]
    pub(in crate::read) fn check_evidence_statement(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        statement: &StatementNode,
    ) -> Checked<bool> {
        self.evidence_statement(
            id,
            owner,
            &[],
            statement,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
        )
    }

    /// Reads one statement of a running machine for evidence. Returns
    /// whether it held, built or passed any.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn evidence_statement(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        own: &[SymbolHandle],
        statement: &StatementNode,
        held: &mut Held,
        holders: &mut Holders,
        constructions: &mut Vec<Construction>,
        index_equalities: &mut Vec<IndexEquality>,
    ) -> Checked<bool> {
        let typed = self.typed;
        if let StatementNode::LocalData(local) = statement
            && local.type_reference.is_valid()
            && self.names_indexed_data(local.type_reference)
        {
            if local.relevance != language_core::BindingRelevance::Erased {
                let origin = if local.initial_value.is_valid() {
                    crate::SourceOrigin::of(typed.expression_table.source_span(local.initial_value))
                } else {
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent)
                };
                return Err(crate::reject(
                    id,
                    origin,
                    "indexed data in a local that is not erased",
                ));
            }
            self.complete_index_operators(id, owner, local.type_reference)?;
            let applied = self.evidence_type(id, own, local.type_reference)?;
            self.evidence_initializer(
                id,
                own,
                local.initial_value,
                &applied,
                held,
                holders,
                constructions,
                index_equalities,
            )?;
            held.push((local.symbol, applied));
            return Ok(true);
        }
        // A local that holds evidence in a field is read like any other
        // statement, its literal included, and then held.
        let holder = match statement {
            StatementNode::LocalData(local) if self.holds_evidence(local.type_reference) => {
                self.complete_index_operators(id, owner, local.type_reference)?;
                Some((local.symbol, local.type_reference))
            }
            _ => None,
        };
        // Evidence has no value: a local of another type cannot hold it.
        if let StatementNode::LocalData(local) = statement
            && local.initial_value.is_valid()
            && self
                .held_evidence(id, own, held, holders, local.initial_value)?
                .is_some()
        {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(typed.expression_table.source_span(local.initial_value)),
                "evidence held in a local that takes none",
            ));
        }
        // Every call the statement makes, at any depth, and every literal
        // of indexed data written anywhere but in an erased local above.
        let mut calls: Vec<(
            SymbolHandle,
            &[crate::source_state::expression::StaticMachineArgument],
            &[ExpressionHandle],
            Option<source_text::SourceSpan>,
        )> = Vec::new();
        let mut literals = Vec::new();
        let mut stray = None;
        match statement {
            StatementNode::Call(call) => calls.push((
                call.target_symbol,
                &call.machine_arguments,
                typed.statement_table.expression_handles(call.arguments),
                Some(call.source_span),
            )),
            StatementNode::Transition(transition) => {
                for target in [transition.target, transition.continuation] {
                    if typed.statement_table.transition_target_is_valid(target)
                        && let TransitionTargetNode::Named {
                            path, arguments, ..
                        } = typed.statement_table.transition_target(target)
                    {
                        calls.push((
                            path.symbol,
                            &[],
                            typed.statement_table.expression_handles(*arguments),
                            Some(transition.source_span),
                        ));
                    }
                }
            }
            _ => {}
        }
        for (_, root) in typed.expression_roots(statement) {
            typed.subtree_for_each(
                root,
                crate::source_state::SubtreeEdges::VALUES,
                |handle, node| match node {
                    ExpressionNode::Call(_) => {
                        if let ExpressionNode::Call(call) =
                            typed.expression_table.expression(handle)
                        {
                            calls.push((
                                call.target_symbol,
                                &call.machine_arguments,
                                typed.expression_table.expression_handles(call.arguments),
                                Some(typed.expression_table.source_span(handle)),
                            ));
                        }
                    }
                    ExpressionNode::StructLiteral(literal) => {
                        if let Some(data) =
                            typed.unique_data_definition_by_symbol(literal.type_symbol)
                        {
                            if self.is_family(data) {
                                if stray.is_none() {
                                    stray = Some(typed.expression_table.source_span(handle));
                                }
                            } else if self.evidence_fields(data).next().is_some() {
                                literals.push(handle);
                            }
                        }
                    }
                    _ => {}
                },
            );
        }
        if let Some(stray_span) = stray {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(stray_span),
                "indexed data built anywhere but in an erased local of the machine's own statements",
            ));
        }
        let mut found = !literals.is_empty() || holder.is_some();
        for literal in literals {
            self.evidence_in_literal(id, own, literal, held, holders, index_equalities)?;
        }
        for (target, written, arguments, source) in calls {
            for argument in written {
                self.complete_index_operators(id, owner, argument.type_reference)?;
            }
            found |= self.evidence_call(
                id,
                own,
                target,
                written,
                arguments,
                held,
                holders,
                source,
                index_equalities,
            )?;
        }
        holders.extend(holder);
        Ok(found)
    }

    /// What a call writes for each parameter of what it calls: for a value,
    /// a number, one of the calling machine's own value parameters, or an
    /// integer arithmetic expression built from them.
    /// `kinds` are the parameters called, each with whether it is a value.
    fn evidence_values(
        &self,
        id: MachineId,
        own: &[SymbolHandle],
        kinds: &[(SymbolHandle, bool)],
        written: &[crate::source_state::expression::StaticMachineArgument],
    ) -> Checked<Vec<Written>> {
        let reject = |what| reject_unpositioned(id, what);
        if kinds.len() != written.len() {
            return Err(reject(
                "evidence passed without an argument for each parameter",
            ));
        }
        let mut read = Vec::with_capacity(written.len());
        for (argument, (_, value)) in written.iter().zip(kinds) {
            if !*value {
                read.push(Written::Type);
                continue;
            }
            if argument.application.is_some() || argument.evidence_projection.is_some() {
                return Err(reject(
                    "evidence at a value that is neither a number nor one of the machine's value parameters",
                ));
            }
            let term = if let Some(literal) = &argument.const_literal {
                literal.to_string().parse().ok().map(EvidenceTerm::Literal)
            } else if argument.type_reference.is_valid() {
                self.written_index(id, &[], argument.type_reference)
                    .ok()
                    .and_then(|index| index.to_evidence_term(own, || ()).ok())
            } else if argument.symbol.is_valid() {
                own.iter()
                    .position(|parameter| *parameter == argument.symbol)
                    .map(|position| EvidenceTerm::Parameter(position as u32))
            } else {
                match argument.path.as_ref() {
                    [word] => word.as_str().parse().ok().map(EvidenceTerm::Literal),
                    _ => None,
                }
            };
            read.push(Written::Value(term.ok_or_else(|| {
                reject(
                    "evidence at a value that is neither a number nor one of the machine's value parameters",
                )
            })?));
        }
        Ok(read)
    }

    /// The index a type of indexed data is at once each parameter of
    /// whatever declares it stands for what a call writes for it. `terms`
    /// are the type's indices as its declaration writes them, and `kinds`
    /// that declaration's parameters. `None` when the call does not fix one.
    fn applied_at_call(
        family: &FamilyRecord,
        terms: &[FamilyTerm],
        kinds: &[(SymbolHandle, bool)],
        written: &[Written],
    ) -> Option<Applied> {
        let at = terms
            .iter()
            .map(|term| {
                term.try_to_evidence(&mut |leaf| match leaf {
                    FamilyTerm::Literal(value) => Ok(EvidenceTerm::Literal(*value)),
                    FamilyTerm::Name(symbol) => {
                        let position = kinds
                            .iter()
                            .position(|(kind, _)| *kind == *symbol)
                            .ok_or(())?;
                        match written.get(position) {
                            Some(Written::Value(term)) => Ok(term.clone()),
                            _ => Err(()),
                        }
                    }
                    FamilyTerm::Index(_) | FamilyTerm::Payload(_) => Err(()),
                    FamilyTerm::Binary(..) => unreachable!(),
                })
                .ok()
            })
            .collect::<Option<_>>()?;
        Some(Applied {
            record: family.record,
            at,
        })
    }

    /// Checks that two applications of indexed data name the same family at
    /// equal indices. Plain mismatches are refused directly; mismatches
    /// involving a computed index become integer equalities for stage 06 to
    /// prove in the kernel.
    pub(super) fn require_same_indices(
        id: MachineId,
        passed: &Applied,
        expected: &Applied,
        source: Option<source_text::SourceSpan>,
        mismatch: &'static str,
        index_equalities: &mut Vec<IndexEquality>,
    ) -> Checked<()> {
        let reject = |what| {
            crate::reject(
                id,
                source.map_or(
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    crate::SourceOrigin::of,
                ),
                what,
            )
        };
        if passed.record != expected.record || passed.at.len() != expected.at.len() {
            return Err(reject(mismatch));
        }
        for (left, right) in passed.at.iter().zip(&expected.at) {
            if left == right {
                continue;
            }
            if left.is_computed() || right.is_computed() {
                index_equalities.push(IndexEquality {
                    left: left.clone(),
                    right: right.clone(),
                    source,
                });
            } else {
                return Err(reject(mismatch));
            }
        }
        Ok(())
    }

    /// Checks one call: each argument for a formal that takes indexed data
    /// is evidence the machine holds, at the index the formal takes.
    #[allow(clippy::too_many_arguments)]
    fn evidence_call(
        &mut self,
        id: MachineId,
        own: &[SymbolHandle],
        target: SymbolHandle,
        written: &[crate::source_state::expression::StaticMachineArgument],
        arguments: &[ExpressionHandle],
        held: &Held,
        holders: &Holders,
        source: Option<source_text::SourceSpan>,
        index_equalities: &mut Vec<IndexEquality>,
    ) -> Checked<bool> {
        let typed = self.typed;
        let reject_call = |what| {
            crate::reject(
                id,
                source.map_or(
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    crate::SourceOrigin::of,
                ),
                what,
            )
        };
        // Which arguments name evidence the machine holds, in any form.
        let mut naming = Vec::new();
        let mut names_any = false;
        if !held.is_empty() || !holders.is_empty() {
            naming.reserve(arguments.len());
            for argument in arguments {
                let is_held = self
                    .held_evidence(id, own, held, holders, *argument)?
                    .is_some();
                names_any |= is_held;
                naming.push(is_held);
            }
        }
        let Some(callee) = self
            .entered_machine(target)
            .and_then(|machine| typed.machine_by_symbol(machine))
        else {
            // Not a machine: nothing here may take evidence.
            if names_any {
                return Err(reject_call(
                    "evidence passed to something other than a machine",
                ));
            }
            return Ok(false);
        };
        let Some(formals) = typed
            .machine_states(callee)
            .first()
            .and_then(|entry| typed.state_parameters.span(entry.parameters))
        else {
            return Ok(false);
        };
        let takes = formals
            .iter()
            .any(|formal| self.names_indexed_data(formal.type_reference));
        if formals.len() != arguments.len() {
            if takes || names_any {
                return Err(reject_call(
                    "call that takes evidence with another number of arguments",
                ));
            }
            return Ok(false);
        }
        if !takes {
            if names_any {
                return Err(reject_call("evidence passed to a formal that takes none"));
            }
            return Ok(false);
        }
        // The callee's parameters stand for what is written for them at
        // this call. A copy made for closed arguments has none left.
        let kinds: Vec<_> = typed
            .machine_type_parameters(callee)
            .into_iter()
            .map(|parameter| {
                (
                    parameter.symbol,
                    matches!(parameter.kind, TypeParameterKind::Value { .. }),
                )
            })
            .collect();
        if !kinds.is_empty() && kinds.len() != written.len() {
            return Err(reject_call(
                "call that takes evidence without all its value arguments",
            ));
        }
        let written = if kinds.is_empty() {
            Vec::new()
        } else {
            self.evidence_values(id, own, &kinds, written)?
        };
        for (index, (formal, &argument)) in formals.iter().zip(arguments).enumerate() {
            let names = naming.get(index).copied().unwrap_or(false);
            if !self.names_indexed_data(formal.type_reference) {
                if names {
                    return Err(reject_call("evidence passed to a formal that takes none"));
                }
                continue;
            }
            let value_type = self.value_type(id, formal.type_reference)?;
            let family = self
                .family_of(value_type)
                .ok_or_else(|| reject_call("evidence of data that is not indexed"))?
                .clone();
            let terms = self.family_arguments(id, &family, &[], formal.type_reference)?;
            let expected =
                Self::applied_at_call(&family, &terms, &kinds, &written).ok_or_else(|| {
                    reject_call("formal that takes indexed data at an index this call does not fix")
                })?;
            let passed = self
                .held_evidence(id, own, held, holders, argument)?
                .ok_or_else(|| {
                    crate::reject(
                        id,
                        crate::SourceOrigin::of(typed.expression_table.source_span(argument)),
                        "evidence passed that is no evidence the machine holds",
                    )
                })?;
            Self::require_same_indices(
                id,
                &passed,
                &expected,
                source,
                "evidence passed at another index than the formal takes",
                index_equalities,
            )?;
        }
        Ok(true)
    }

    /// Checks what an erased local of indexed data is initialised with:
    /// evidence the machine already holds of the same thing, or a case
    /// literal, whose children must be evidence at the indices the case
    /// declares for them.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn evidence_initializer(
        &mut self,
        id: MachineId,
        own: &[SymbolHandle],
        initializer: ExpressionHandle,
        applied: &Applied,
        held: &Held,
        holders: &Holders,
        constructions: &mut Vec<Construction>,
        index_equalities: &mut Vec<IndexEquality>,
    ) -> Checked<()> {
        let typed = self.typed;
        if !initializer.is_valid() {
            return Err(reject_unpositioned(
                id,
                "erased local of indexed data without an initializer",
            ));
        }
        let init_origin = crate::SourceOrigin::of(typed.expression_table.source_span(initializer));
        let reject_init = |what| crate::reject(id, init_origin, what);
        let record = applied.record;
        let at = &applied.at;
        let family = self
            .families
            .iter()
            .find(|family| family.record == record)
            .ok_or_else(|| reject_init("evidence of data that is not indexed"))?
            .clone();
        let source = Some(typed.expression_table.source_span(initializer));
        if let Some(known) = self.held_evidence(id, own, held, holders, initializer)? {
            Self::require_same_indices(
                id,
                &known,
                applied,
                source,
                "evidence held at another index than the local declares",
                index_equalities,
            )?;
            return Ok(());
        }
        let (case, fields) = match typed.expression_table.expression(initializer) {
            ExpressionNode::Name(path) => {
                // A case with nothing in it is written as its name.
                let case = family
                    .cases
                    .iter()
                    .position(|case| case.symbol == path.symbol)
                    .ok_or_else(|| {
                        reject_init("erased local of indexed data initialised by another name")
                    })?;
                (case, Vec::new())
            }
            ExpressionNode::StructLiteral(literal)
                if literal.type_symbol == family.declaration && !literal.zero_omitted_fields =>
            {
                let case = literal
                    .case_symbol
                    .and_then(|symbol| family.cases.iter().position(|case| case.symbol == symbol))
                    .ok_or_else(|| reject_init("literal of indexed data that names no case"))?;
                (
                    case,
                    typed
                        .expression_table
                        .struct_fields(literal.fields)
                        .iter()
                        .map(|field| (field.field_symbol, field.value))
                        .collect(),
                )
            }
            ExpressionNode::Call(call) => {
                let Some(handed) = self.evidence_definition(id, call.target_symbol)? else {
                    return Err(reject_init(
                        "erased local of indexed data initialised by a call of other than a definition that hands evidence on",
                    ));
                };
                // The definition's binders stand for what is written for
                // them; its one argument is evidence of that, and so is its
                // result.
                if call.machine_arguments.len() != handed.kinds.len() {
                    return Err(reject_init(
                        "definition that hands evidence on applied without all its value arguments",
                    ));
                }
                let written =
                    self.evidence_values(id, own, &handed.kinds, &call.machine_arguments)?;
                let expected = Self::applied_at_call(
                    &family,
                    &handed.terms,
                    &handed.kinds,
                    &written,
                )
                .ok_or_else(|| {
                    reject_init(
                        "definition that hands evidence on at an index its call does not fix",
                    )
                })?;
                let [argument] = typed.expression_table.expression_handles(call.arguments) else {
                    return Err(reject_init(
                        "definition that hands evidence on applied to other than one value",
                    ));
                };
                let passed = self
                    .held_evidence(id, own, held, holders, *argument)?
                    .ok_or_else(|| {
                        reject_init("evidence passed that is no evidence the machine holds")
                    })?;
                Self::require_same_indices(
                    id,
                    &passed,
                    &expected,
                    source,
                    "evidence handed on at another index than the local declares",
                    index_equalities,
                )?;
                Self::require_same_indices(
                    id,
                    &expected,
                    applied,
                    source,
                    "evidence handed on at another index than the local declares",
                    index_equalities,
                )?;
                return Ok(());
            }
            _ => {
                return Err(reject_init(
                    "erased local of indexed data initialised by other than a case literal or evidence the machine holds",
                ));
            }
        };
        let declared = &family.cases[case];
        if fields.len() != declared.payload.len() + declared.children.len() + declared.carried.len()
        {
            return Err(reject_init(
                "literal of indexed data without each field once",
            ));
        }
        let once = |symbol: SymbolHandle| {
            let mut written = fields.iter().filter(|(field, _)| *field == symbol);
            match (written.next(), written.next()) {
                (Some((_, expression)), None) => Ok(*expression),
                _ => Err(reject_init(
                    "literal of indexed data without each field once",
                )),
            }
        };
        let mut payload = Vec::with_capacity(declared.payload.len());
        for value in &declared.payload {
            let expression = once(value.symbol)?;
            payload.push(match typed.expression_table.expression(expression) {
                ExpressionNode::Integer(literal) => literal
                    .to_string()
                    .parse()
                    .ok()
                    .map(EvidenceTerm::Literal),
                ExpressionNode::Name(path) => own
                    .iter()
                    .position(|parameter| *parameter == path.symbol)
                    .map(|position| EvidenceTerm::Parameter(position as u32)),
                _ => None,
            }
            .ok_or_else(|| {
                crate::reject(
                    id,
                    crate::SourceOrigin::of(typed.expression_table.source_span(expression)),
                    "payload of indexed data that is neither a number nor one of the machine's value parameters",
                )
            })?);
        }
        // A payload value of a type parameter's type is erased with the
        // literal and nothing is proved of it. A name or a literal computes
        // nothing, so leaving it unread drops no obligation.
        for carried in &declared.carried {
            let expression = once(*carried)?;
            if !matches!(
                typed.expression_table.expression(expression),
                ExpressionNode::Name(_) | ExpressionNode::Integer(_) | ExpressionNode::Boolean(_)
            ) {
                return Err(crate::reject(
                    id,
                    crate::SourceOrigin::of(typed.expression_table.source_span(expression)),
                    "payload of a type parameter's type that is neither a name nor a literal",
                ));
            }
        }
        for child in &declared.children {
            let expression = once(child.symbol)?;
            let expected: Vec<_> = child
                .at
                .iter()
                .map(|term| {
                    term.try_to_evidence(&mut |leaf| match leaf {
                        FamilyTerm::Index(index) => at.get(*index as usize).cloned().ok_or(()),
                        FamilyTerm::Payload(position) => {
                            payload.get(*position as usize).cloned().ok_or(())
                        }
                        FamilyTerm::Literal(value) => Ok(EvidenceTerm::Literal(*value)),
                        FamilyTerm::Name(_) => Err(()),
                        FamilyTerm::Binary(..) => unreachable!(),
                    })
                    .ok()
                })
                .collect::<Option<_>>()
                .ok_or_else(|| {
                    crate::reject(
                        id,
                        crate::SourceOrigin::of(typed.expression_table.source_span(expression)),
                        "child of indexed data at an index the literal does not fix",
                    )
                })?;
            let expected = Applied {
                record,
                at: expected,
            };
            let passed = self
                .held_evidence(id, own, held, holders, expression)?
                .ok_or_else(|| {
                    crate::reject(
                        id,
                        crate::SourceOrigin::of(typed.expression_table.source_span(expression)),
                        "child of a literal that is no evidence the machine holds",
                    )
                })?;
            Self::require_same_indices(
                id,
                &passed,
                &expected,
                source,
                "child of a literal at another index than the case declares for it",
                index_equalities,
            )?;
        }
        constructions.push(Construction {
            record,
            case,
            at: at.clone(),
            payload,
            source,
        });
        Ok(())
    }
}
