//! Read an authored equality over content projections before the terminal domain catalogue is allocated.
use crate::body::{ContentEquation, ProjectedContent, Qualification, StorageShape, ValueType};
use crate::read::Program;
use crate::read::contracts::{ClauseScope, ResultTerm};
use crate::read::refuse_at;
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableCallExpression};
use crate::source_state::types::TypeReferenceNode;
use crate::{SourceOrigin, Unserved};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Step, ContentAlgebra, ContentPlaceSegment,
    ContentPlaceVersion, MachineId, StructuralTypeId,
};
use terminal_check_tables::Checked;

impl Program<'_> {
    pub(in crate::read) fn content_equation(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        fact: &ProofFact,
    ) -> Checked<Option<ContentEquation>> {
        let typed = self.typed;
        let ProofFact::Expression(expression) = fact else {
            return Ok(None);
        };
        let ExpressionNode::Call(call) = typed.expression_table.expression(*expression) else {
            return Ok(None);
        };
        if typed
            .symbols
            .fixed_core_declaration_for_symbol(call.target_symbol)
            != Some(symbols::FixedCoreDeclaration::Identity)
        {
            return Ok(None);
        }
        let [argument] = call.machine_arguments.as_ref() else {
            return Ok(None);
        };
        let reference = argument.type_reference;
        if !typed.contains_type_reference(reference) {
            return Ok(None);
        }
        let TypeReferenceNode::Generic { base_symbol, .. } =
            typed.type_reference_table.type_reference(reference)
        else {
            return Ok(None);
        };
        if self.content_algebra_kind(*base_symbol).is_none() {
            return Ok(None);
        }
        let (_, [left, right], _) = self.identity_inputs(id, scope, *expression, call)?;
        let expected = crate::source_state::reflection::construction::schema_type_identity(
            typed,
            reference,
            scope.owner,
        )
        .map_err(|_| {
            crate::publication::identity(
                id,
                "content equation lost the written algebra application",
            )
        })?;
        // In either algebra, r = residual(w, k) is exactly w = separate(k, r).
        // The existing separation proof establishes containment as well as equality.
        let (left, algebra, right, other) = match self.residual_operands(id, right)? {
            None => match self.residual_operands(id, left)? {
                None => {
                    let (left_term, algebra) = self.content_term(id, scope, &expected, left)?;
                    let (right_term, other) = self.content_term(id, scope, &expected, right)?;
                    (left_term, algebra, right_term, other)
                }
                Some([mut whole, kept]) => {
                    let mut parts = vec![right, kept];
                    while let Some([prior, kept]) = self.residual_operands(id, whole)? {
                        whole = prior;
                        parts.push(kept);
                    }
                    let (left_term, algebra) = self.content_term(id, scope, &expected, whole)?;
                    let (right_term, other) = self.content_parts(id, scope, &expected, &parts)?;
                    (left_term, algebra, right_term, other)
                }
            },
            Some([mut whole, kept]) => {
                let mut parts = vec![left, kept];
                while let Some([prior, kept]) = self.residual_operands(id, whole)? {
                    whole = prior;
                    parts.push(kept);
                }
                let (left_term, algebra) = self.content_term(id, scope, &expected, whole)?;
                let (right_term, other) = self.content_parts(id, scope, &expected, &parts)?;
                (left_term, algebra, right_term, other)
            }
        };
        if algebra != other {
            return Err(crate::reject(
                id,
                SourceOrigin::of(typed.expression_table.source_span(*expression)),
                "content equation mixes distinct coordinate spaces or units",
            ));
        }
        Ok(Some(ContentEquation {
            algebra,
            left,
            right,
            text: self.clause_text(scope.slots, *expression),
        }))
    }

    fn residual_operands(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
    ) -> Checked<Option<[ExpressionHandle; 2]>> {
        let table = &self.typed.expression_table;
        let ExpressionNode::Call(call) = table.expression(expression) else {
            return Ok(None);
        };
        if !self.builtin_call(call, symbols::BuiltinFunction::ContentResidual) {
            return Ok(None);
        }
        self.content_call(id, call)?;
        let &[whole, kept] = table.expression_handles(call.arguments) else {
            return Err(crate::publication::identity(
                id,
                "content residual requires a whole and a kept part",
            ));
        };
        Ok(Some([whole, kept]))
    }

    fn content_parts(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expected: &str,
        parts: &[ExpressionHandle],
    ) -> Checked<(ProjectedContent, ContentAlgebra)> {
        let Some((&first, others)) = parts.split_first() else {
            return Err(crate::publication::identity(id, "empty content separation"));
        };
        let (first, algebra) = self.content_term(id, scope, expected, first)?;
        if others.is_empty() {
            return Ok((first, algebra));
        }
        let mut terms = Vec::with_capacity(parts.len());
        terms.push(first);
        for &part in others {
            let (term, other) = self.content_term(id, scope, expected, part)?;
            if other != algebra {
                return Err(crate::reject(
                    id,
                    SourceOrigin::of(self.typed.expression_table.source_span(part)),
                    "separation operands must share their content algebra application",
                ));
            }
            terms.push(term);
        }
        Ok((ProjectedContent::Separate(terms), algebra))
    }

    fn content_term(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expected: &str,
        expression: ExpressionHandle,
    ) -> Checked<(ProjectedContent, ContentAlgebra)> {
        let typed = self.typed;
        let table = &typed.expression_table;
        let ExpressionNode::Call(call) = table.expression(expression) else {
            return Err(crate::reject(
                id,
                SourceOrigin::of(table.source_span(expression)),
                "content equation requires an owner projection or separation",
            ));
        };
        self.content_call(id, call)?;
        let arguments = table.expression_handles(call.arguments);
        if self.builtin_call(call, symbols::BuiltinFunction::ContentSeparate) {
            if arguments.len() < 2 {
                return Err(crate::reject(
                    id,
                    SourceOrigin::of(table.source_span(expression)),
                    "content separation needs at least two operands",
                ));
            }
            return self.content_parts(id, scope, expected, arguments);
        }
        if self.builtin_call(call, symbols::BuiltinFunction::ContentResidual) {
            // Honest Unsupported: nested `residual(...)` inside a separation or
            // another residual needs an independent containment proof.
            return Err(refuse_at(
                id,
                Unserved::Contract(
                    "this residual requires an independent containment proof inside a content expression",
                ),
            ));
        }
        let [subject] = arguments else {
            return Err(crate::reject(
                id,
                SourceOrigin::of(table.source_span(expression)),
                "an owner projection requires one subject",
            ));
        };
        let (domain, algebra) = self.contract_projection(id, call.target_symbol, expected)?;
        let (version, borrow_expr) = match table.expression(*subject) {
            ExpressionNode::Call(old)
                if self.builtin_call(old, symbols::BuiltinFunction::ContentOld) =>
            {
                self.content_call(id, old)?;
                let [input] = table.expression_handles(old.arguments) else {
                    return Err(crate::reject(
                        id,
                        SourceOrigin::of(table.source_span(*subject)),
                        "old requires exactly one invocation input",
                    ));
                };
                (ContentPlaceVersion::Entry, *input)
            }
            _ => (ContentPlaceVersion::Current, *subject),
        };
        if !table.expression_is_valid(borrow_expr) {
            return Err(crate::publication::identity(
                id,
                "content projection has an invalid subject handle",
            ));
        }
        let ExpressionNode::Borrow(borrow) = table.expression(borrow_expr) else {
            return Err(crate::reject(
                id,
                SourceOrigin::of(table.source_span(borrow_expr)),
                "a content projection requires a shared structural borrow",
            ));
        };
        if borrow.access != language_core::ReferenceAccess::Shared {
            return Err(crate::reject(
                id,
                SourceOrigin::of(table.source_span(borrow_expr)),
                "a content projection requires a shared structural borrow",
            ));
        }
        let place_scope = ClauseScope {
            bound: &[],
            formal_fields: true,
            ..*scope
        };
        if !table.expression_is_valid(borrow.target) {
            return Err(crate::publication::identity(
                id,
                "content observation has an invalid borrow target",
            ));
        }
        let Some((root, path, actual @ ValueType::Record(carrier, ..))) =
            self.projected(id, &place_scope, borrow.target)?
        else {
            return Err(crate::reject(
                id,
                SourceOrigin::of(table.source_span(borrow.target)),
                "content observation needs an exact structural parameter or result place",
            ));
        };
        if version == ContentPlaceVersion::Entry
            && matches!(scope.result, ResultTerm::Structural(result, _) if result == root)
        {
            return Err(crate::reject(
                id,
                SourceOrigin::of(table.source_span(*subject)),
                "result has no entry content",
            ));
        }
        let bare = actual.qualified(Qualification::NONE).ok_or_else(|| {
            crate::publication::identity(id, "content observation lost its carrier")
        })?;
        self.declared_domain(
            id,
            domain,
            actual,
            SourceOrigin::of(table.source_span(expression)),
        )?;
        let base = match scope.result {
            ResultTerm::Structural(result, ValueType::Record(base, ..)) if result == root => base,
            _ => {
                let mut base = None;
                for (position, slot) in scope.slots.iter().enumerate() {
                    if let ValueType::Record(carrier, ..) = slot.value_type
                        && crate::read::contracts::formal_place(id, scope.slots, position)? == root
                    {
                        base = Some(carrier);
                        break;
                    }
                }
                base.ok_or_else(|| {
                    crate::publication::identity(
                        id,
                        "content subject lost its structural input root",
                    )
                })?
            }
        };
        let (_, segments) = self
            .content_path(id, base, &path)?
            .filter(|(tip, _)| *tip == carrier)
            .ok_or_else(|| {
                crate::publication::identity(
                    id,
                    "content subject lost its exact named field, case, or fixed index",
                )
            })?;
        let expression = self
            .declared_domains
            .iter()
            .find(|declared| declared.instance == domain && declared.carrier == bare)
            .and_then(|declared| declared.content_projection.as_ref())
            .filter(|projection| projection.algebra == algebra)
            .ok_or_else(|| {
                crate::publication::identity(
                    id,
                    "content subject has no retained checked projection",
                )
            })?
            .expression
            .clone();
        let subject = semantic_vocabulary::ContentStructuralPlace {
            root,
            version,
            segments,
        };
        Ok((
            ProjectedContent::Projection {
                domain,
                carrier,
                expression,
                subject,
            },
            algebra,
        ))
    }

    /// Resolve each globally named selector through its actual containing record.
    /// Terminal report paths use names, while stored membership facts use selector IDs.
    fn content_path(
        &self,
        id: MachineId,
        mut carrier: StructuralTypeId,
        steps: &[Step],
    ) -> Checked<Option<(StructuralTypeId, Vec<ContentPlaceSegment>)>> {
        if steps.is_empty() {
            return Ok(Some((carrier, Vec::new())));
        }
        let mut names = Vec::with_capacity(steps.len());
        let mut selected_case = None;
        for step in steps {
            let record = self.data_type(id, carrier)?;
            match step {
                Step::Case(id) if selected_case.is_none() => {
                    let Some(case) = record.cases().iter().find(|case| case.id == *id) else {
                        return Ok(None);
                    };
                    names.push(ContentPlaceSegment::Case(case.identity.clone()));
                    selected_case = Some(case);
                }
                Step::Field(id) => {
                    let fields = selected_case
                        .take()
                        .map_or_else(|| record.fields(), |case| case.fields.as_slice());
                    let Some(field) = fields.iter().find(|field| field.id == *id) else {
                        return Ok(None);
                    };
                    let ValueType::Record(child, ..) = field.value_type else {
                        return Ok(None);
                    };
                    names.push(ContentPlaceSegment::Field(field.identity.clone()));
                    carrier = child;
                }
                Step::FixedIndex(index) if selected_case.is_none() => {
                    let StorageShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                        ..
                    } = record.shape
                    else {
                        return Ok(None);
                    };
                    if *index >= length {
                        return Ok(None);
                    }
                    names.push(ContentPlaceSegment::FixedIndex(*index));
                    carrier = element;
                }
                Step::Referent => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("content observation through a stored reference"),
                    ));
                }
                _ => return Ok(None),
            }
        }
        Ok(selected_case.is_none().then_some((carrier, names)))
    }

    fn content_call(&self, id: MachineId, call: &TableCallExpression) -> Checked<()> {
        if !call.is_ordinary_positional_call()
            || call.build_selection.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.requirement_application.is_valid()
            || call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Err(crate::publication::identity(
                id,
                "content term has a special invocation or extra operand",
            ));
        }
        self.direct_selection(
            id,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        self.applies_nothing(
            id,
            call.target_symbol,
            call.authored_machine_application,
            &call.machine_arguments,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::TableCallExpression;
    use crate::source_symbols::{
        SymbolTableBuilder, builtin_function_symbols, builtin_type_symbols,
    };
    use numeric_literals::IntegerLiteral;
    use symbols::{BuiltinFunction, SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

    #[test]
    fn content_term_rejects_non_call_operand_as_violation() {
        let mut typed = TypedTrees::default();
        let literal = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).unwrap();
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: symbols::SymbolHandle::invalid(),
            result: ResultTerm::Absent("test"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let refusal = program
            .content_term(id, &scope, "TestAlgebra", literal)
            .unwrap_err();
        assert_eq!(refusal.reason, Violation);
        assert_eq!(
            refusal.detail,
            "content equation requires an owner projection or separation"
        );
    }

    #[test]
    fn content_term_and_content_path_classify_violation_unsupported_and_foreign_identity() {
        let id = MachineId::new(1).unwrap();
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain(builtin_function_symbols())
                .chain([(SymbolKind::Machine, SymbolNameRef::Static("project"))]),
        );
        let project_sym = children.handles().next_back().unwrap();
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let state_span = typed
            .machine_states
            .insert_many([crate::source_state::state::State {
                symbol: project_sym,
                name: crate::source_state::name::Identifier::generated("project"),
                ..Default::default()
            }]);
        typed.push_machine(crate::source_state::machine::Machine {
            symbol: project_sym,
            name: crate::source_state::name::Identifier::generated("project"),
            states: state_span,
            ..Default::default()
        });
        let separate_sym = typed
            .symbols
            .builtin_function_symbol(BuiltinFunction::ContentSeparate)
            .unwrap();
        let residual_sym = typed
            .symbols
            .builtin_function_symbol(BuiltinFunction::ContentResidual)
            .unwrap();

        let lit_true = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let single_arg = typed.expression_table.insert_expression_handles([lit_true]);
        let two_args = typed
            .expression_table
            .insert_expression_handles([lit_true, lit_true]);

        let separate_one_arg =
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    target_symbol: separate_sym,
                    arguments: single_arg,
                    ..TableCallExpression::default()
                })));
        let nested_residual =
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    target_symbol: residual_sym,
                    arguments: two_args,
                    ..TableCallExpression::default()
                })));
        let proj_zero_args =
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    target_symbol: project_sym,
                    ..TableCallExpression::default()
                })));
        let proj_two_args =
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    target_symbol: project_sym,
                    arguments: two_args,
                    ..TableCallExpression::default()
                })));

        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: root,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };
        let mut program = Program::new(&typed, false);

        // `separate` with fewer than two operands is a Violation.
        assert_eq!(
            program
                .content_term(id, &scope, "IntervalSet<Nat>", separate_one_arg)
                .unwrap_err()
                .reason,
            Violation
        );
        // Nested `residual(...)` inside a content expression stays Unsupported.
        assert_eq!(
            program
                .content_term(id, &scope, "IntervalSet<Nat>", nested_residual)
                .unwrap_err()
                .reason,
            Unsupported
        );
        // Owner projection with 0 or 2 arguments is a Violation.
        assert_eq!(
            program
                .content_term(id, &scope, "IntervalSet<Nat>", proj_zero_args)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .content_term(id, &scope, "IntervalSet<Nat>", proj_two_args)
                .unwrap_err()
                .reason,
            Violation
        );

        // `content_path`: empty path succeeds, `Step::Referent` stays Unsupported,
        // and unknown structural carrier/field lookups fail cleanly.
        let carrier = program.records.push(crate::body::RecordType {
            identity: "Box".to_owned(),
            multiplicity: terminal_psi::StructuralMultiplicity::Linear,
            cleanup: None,
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        assert_eq!(
            program.content_path(id, carrier, &[]).unwrap(),
            Some((carrier, Vec::new()))
        );
        assert_eq!(
            program
                .content_path(id, carrier, &[Step::Referent])
                .unwrap_err()
                .reason,
            Unsupported
        );
        assert_eq!(
            program
                .content_path(
                    id,
                    carrier,
                    &[Step::Field(
                        semantic_vocabulary::StructuralFieldId::new(1).unwrap()
                    )]
                )
                .unwrap(),
            None
        );
        let missing = StructuralTypeId::new(99).unwrap();
        assert_eq!(
            program
                .content_path(id, missing, &[Step::Referent])
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }
}
