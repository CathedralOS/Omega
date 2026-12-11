//! A loop's decreasing measure must use the view that name resolution
//! selected. A familiar name does not turn an authored function into a
//! compiler ranking theory.
use crate::read::refuse_at;

use crate::Unserved;
use crate::body::{Expression, ExpressionKind, Policy, RankRange, Ranking, Strict, ValueType};
use crate::read::{Program, Slot};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::machine::Machine;
use crate::source_state::measure::MeasureDefinition;
use crate::source_state::types::TypeReferenceNode;
use semantic_vocabulary::RankingViewId;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerWidth, MachineId, ScalarType};
use source_declarations::RankingViewSelection;
use terminal_check_tables::Checked;

fn foreign_at(id: MachineId, detail: impl Into<String>) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            id,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

fn reject_at(id: MachineId, detail: impl Into<String>) -> terminal_check_tables::Refusal {
    crate::reject(
        id,
        crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        detail,
    )
}

enum ResolvedView<'a> {
    Builtin { view: RankingViewId, default: bool },
    Measure(&'a MeasureDefinition),
    BoundedRange,
}

impl<'t> Program<'t> {
    fn resolve_selected_view(
        &self,
        id: MachineId,
        machine: &Machine,
        selection: RankingViewSelection,
        check_witness_tag: bool,
    ) -> Checked<ResolvedView<'t>> {
        let selected = match selection {
            RankingViewSelection::Builtin(RankingViewId::SLICE_LENGTH) => {
                (RankingViewId::SLICE_LENGTH, false)
            }
            RankingViewSelection::CanonicalDefault(view) => (view, true),
            RankingViewSelection::Declaration(symbol) => {
                if let Some(measure) = self
                    .typed
                    .measures()
                    .iter()
                    .find(|measure| measure.symbol == symbol)
                {
                    if self.typed.symbols.symbol_package_identity(symbol)
                        != self.typed.symbols.symbol_package_identity(machine.symbol)
                    {
                        return Err(reject_at(
                            id,
                            "declared measure is package-private and cannot be named from another package",
                        ));
                    }
                    return Ok(ResolvedView::Measure(measure));
                }
                let view = self.validate_catalog_ranking_machine(id, symbol)?;
                (view, false)
            }
            RankingViewSelection::Unresolved | RankingViewSelection::Builtin(_) => {
                return Err(reject_at(
                    id,
                    "ranking view has no admitted resolved selection",
                ));
            }
        };
        if check_witness_tag
            && machine
                .termination_plan
                .implementation_witness
                .as_ref()
                .is_none_or(|witness| witness.ranking_view != selected.0)
        {
            return Err(foreign_at(id, "ranking tag differs from its selected view"));
        }
        Ok(ResolvedView::Builtin {
            view: selected.0,
            default: selected.1,
        })
    }

    fn validate_catalog_ranking_machine(
        &self,
        id: MachineId,
        symbol: symbols::SymbolHandle,
    ) -> Checked<RankingViewId> {
        use language_core::sealed_intrinsics::{CompilerPrimitive, SealedIntrinsic};
        let declaration = self.required_machine(id, symbol, "selected ranking view")?;
        if self
            .typed
            .symbols
            .sealed_declaration(symbol, declaration.name.as_str())
            != Some(SealedIntrinsic::CompilerPrimitive(
                CompilerPrimitive::NaturalRanking,
            ))
        {
            return Err(reject_at(
                id,
                "selected ranking view is not an admitted compiler ranking declaration",
            ));
        }
        let catalog = RankingViewId::canonical(declaration.name.as_str())
            .and_then(RankingViewId::catalog_declaration)
            .ok_or_else(|| foreign_at(id, "selected ranking declaration has no catalog row"))?;
        if declaration.supply_mode != source_declarations::MachineSupplyMode::CompilerProvided
            || declaration.body_is_present
            || !declaration.type_parameters.is_empty()
            || !declaration.lifetime_parameters.is_empty()
            || !declaration.satisfies.is_empty()
            || !declaration.contracts.is_empty()
            || declaration.spelling.is_some()
            || declaration.suspends
            || declaration.blocks
            || !declaration.invokes.is_empty()
            || declaration.service_reach_row
                != crate::source_tables::ServiceReachRowTable::EMPTY_ROW
            || declaration
                .termination_plan
                .implementation_witness
                .is_some()
            || !matches!(
                &declaration.termination_plan.interface,
                source_declarations::TerminationInterface::Published(
                    source_declarations::TerminationGuarantee::Terminates { premises }
                ) if premises.is_empty()
            )
        {
            return Err(foreign_at(
                id,
                "selected ranking declaration differs from its closed catalog header",
            ));
        }
        let Some([entry]) = self.typed.machine_states(declaration).as_array() else {
            return Err(foreign_at(
                id,
                "selected ranking declaration needs exactly one entry",
            ));
        };
        let parameters = self.typed.state_parameters(entry);
        if parameters.len() != catalog.subject_count {
            return Err(foreign_at(
                id,
                match catalog.subject_count {
                    1 => "selected ranking declaration needs exactly one subject",
                    _ => "selected ranking declaration has another subject count",
                },
            ));
        }
        let plain_u64 = |reference| {
            self.typed
                .type_reference_table
                .contains_type_reference(reference)
                && matches!(
                    self.typed.type_reference_table.type_reference(reference),
                    TypeReferenceNode::Named { symbol, .. }
                        if self.typed.symbols.builtin_type_atom(*symbol)
                            == Some(symbols::BuiltinTypeAtom::U64)
                )
        };
        if parameters.iter().any(|parameter| {
            parameter.is_const
                || parameter.is_mutable
                || parameter.relevance != language_core::BindingRelevance::Relevant
                || !plain_u64(parameter.type_reference)
        }) || !plain_u64(entry.return_type)
            || !entry.contracts.is_empty()
            || !entry.statement_nodes.is_empty()
        {
            return Err(foreign_at(
                id,
                "selected ranking declaration must have its exact plain u64 to u64 header",
            ));
        }
        Ok(catalog.view)
    }

    /// Read the selected view over the body's actual formal bindings. Keep
    /// private measure expressions separate from published call guarantees.
    pub(in crate::read) fn ranking(
        &mut self,
        id: MachineId,
        machine: &Machine,
        slots: &[Slot],
    ) -> Checked<Option<Ranking>> {
        let Some(witness) = &machine.termination_plan.implementation_witness else {
            return Ok(None);
        };
        if self.mathematical {
            // contracts.md, "Citation and induction": "Proof/compile-time
            // recursion may rank on mathematical structure." The subject is
            // the formal the body dispatches on, and the signature admits a
            // recursive call only at a field of the dispatched case.
            let subjects =
                crate::source_state::ranking::resolve_machine_witness_subjects(self.typed, machine)
                    .ok_or_else(|| {
                        foreign_at(id, "ranking subjects have no resolved expressions")
                    })?;
            let [subject] = subjects.as_slice() else {
                return Err(reject_at(
                    id,
                    "structural ranking requires exactly one subject",
                ));
            };
            let value = self.expression(id, slots, *subject, None)?;
            if !matches!(value.result, Some(ValueType::Record(record, ..))
                if self.self_containing.binary_search(&record).is_ok())
            {
                return Err(reject_at(
                    id,
                    "structural ranking needs data that contains itself",
                ));
            }
            return Ok(Some(Ranking::without_range(vec![value])));
        }
        let typed = self.typed;
        let custody = typed
            .ranking_expression_custody_for(machine.symbol)
            .ok_or_else(|| foreign_at(id, "ranking view has no resolved selection"))?;
        let custody_view = custody.view;
        let view_arguments = custody.view_arguments.as_slice();
        let rank_range_handle = custody.rank_range;
        if view_arguments.len() != witness.view_arguments.len() {
            return Err(foreign_at(
                id,
                "ranking view arguments have no resolved expressions",
            ));
        }
        let subjects =
            crate::source_state::ranking::resolve_machine_witness_subjects(typed, machine)
                .filter(|subjects| !subjects.is_empty())
                .ok_or_else(|| foreign_at(id, "ranking subjects have no resolved expressions"))?;

        let resolved = if custody_view == RankingViewSelection::Unresolved
            && witness.view_path.is_empty()
            && witness.rank_range.is_some()
        {
            ResolvedView::BoundedRange
        } else {
            self.resolve_selected_view(id, machine, custody_view, true)?
        };

        let mut fixed_bounds = Vec::new();
        let measures = match resolved {
            ResolvedView::Builtin { view, default } => {
                if view != RankingViewId::NAT_INCREASING_TO && !view_arguments.is_empty() {
                    return Err(reject_at(id, "ranking view arguments"));
                }
                let rank = self.apply_builtin_view(
                    id,
                    slots,
                    view,
                    default,
                    &subjects,
                    view_arguments,
                    &mut fixed_bounds,
                )?;
                vec![rank]
            }
            ResolvedView::Measure(measure) => {
                if !view_arguments.is_empty() {
                    return Err(reject_at(id, "ranking view arguments"));
                }
                self.apply_declared_measure(
                    id,
                    machine,
                    slots,
                    measure,
                    &subjects,
                    &mut fixed_bounds,
                )?
            }
            ResolvedView::BoundedRange => {
                if !view_arguments.is_empty() {
                    return Err(reject_at(id, "ranking view arguments"));
                }
                let [subject] = subjects.as_slice() else {
                    return Err(reject_at(
                        id,
                        "a bounded rank range requires exactly one subject",
                    ));
                };
                let value = self.expression(id, slots, *subject, None)?;
                vec![value]
            }
        };

        if measures.is_empty() {
            return Err(foreign_at(id, "ranking has no normalized integer measure"));
        }
        for rank in &measures {
            match rank.result {
                Some(ValueType::Scalar(ScalarType::Integer(integer), _))
                    if is_supported_rank_integer(integer) => {}
                Some(ValueType::Scalar(ScalarType::Integer(_), _)) => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("ranking needs a finite integer carrier"),
                    ));
                }
                _ => {
                    return Err(crate::reject(
                        id,
                        rank.source,
                        "ranking needs a finite integer carrier",
                    ));
                }
            }
        }
        let range = if witness.rank_range.is_some() {
            let [rank] = measures.as_slice() else {
                return Err(reject_at(
                    id,
                    "a scalar rank range needs exactly one measure",
                ));
            };
            let range = rank_range_handle
                .ok_or_else(|| foreign_at(id, "rank range has no resolved endpoints"))?;
            let ExpressionNode::Range(range) = *self.node(id, range)? else {
                return Err(reject_at(id, "ranking range must be a resolved interval"));
            };
            if !range.start.is_valid() || !range.end.is_valid() {
                return Err(reject_at(
                    id,
                    "ranking range needs a lower and an upper bound",
                ));
            }
            let scalar_type = rank.result.and_then(ValueType::scalar);
            let expected = scalar_type.map(ValueType::plain);
            let lower = self.expression(id, slots, range.start, expected)?;
            let upper = self.expression(id, slots, range.end, expected)?;
            if [lower.result, upper.result]
                .into_iter()
                .any(|ty| ty.and_then(ValueType::scalar) != scalar_type)
            {
                return Err(reject_at(
                    id,
                    "ranking range bounds must use the rank's integer carrier",
                ));
            }
            Some(Box::new(RankRange {
                lower,
                upper,
                upper_inclusive: range.end_inclusive,
            }))
        } else {
            None
        };
        Ok(Some(Ranking {
            measures,
            fixed_bounds,
            range,
        }))
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_builtin_view(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        view: RankingViewId,
        default: bool,
        subjects: &[ExpressionHandle],
        view_arguments: &[ExpressionHandle],
        fixed_bounds: &mut Vec<Expression>,
    ) -> Checked<Expression> {
        match (view, subjects) {
            (RankingViewId::NAT_BOUNDED_DISTANCE, [lower, upper]) => {
                let (cursor, limit) = self.distance_operands(id, slots, *lower, *upper, default)?;
                Ok(distance(cursor, limit))
            }
            (RankingViewId::NAT_INCREASING_TO, [cursor]) => {
                let [limit] = view_arguments else {
                    return Err(reject_at(id, "IncreasingTo requires one fixed bound"));
                };
                let (cursor, limit) =
                    self.distance_operands(id, slots, *cursor, *limit, default)?;
                fixed_bounds.push(limit.clone());
                Ok(distance(cursor, limit))
            }
            (RankingViewId::NAT_DESCENDING, [subject]) => {
                let value = self.expression(id, slots, *subject, None)?;
                natural_subject(id, &value, default)?;
                Ok(value)
            }
            (RankingViewId::SLICE_LENGTH, [subject]) => {
                let value = self.expression(id, slots, *subject, None)?;
                let source = value.source;
                self.measured_collection(
                    id,
                    value,
                    crate::source_state::expression::CollectionMeasure::Length,
                    source,
                )
            }
            (RankingViewId::NAT_BOUNDED_DISTANCE, _) => Err(reject_at(
                id,
                "bounded distance requires exactly two subjects",
            )),
            (
                RankingViewId::NAT_DESCENDING
                | RankingViewId::NAT_INCREASING_TO
                | RankingViewId::SLICE_LENGTH,
                _,
            ) => Err(reject_at(
                id,
                "selected ranking view requires exactly one subject",
            )),
            _ => Err(foreign_at(
                id,
                "ranking view has no normalized integer relation",
            )),
        }
    }

    fn apply_declared_measure(
        &mut self,
        id: MachineId,
        machine: &Machine,
        slots: &[Slot],
        measure: &MeasureDefinition,
        subjects: &[ExpressionHandle],
        fixed_bounds: &mut Vec<Expression>,
    ) -> Checked<Vec<Expression>> {
        let unsupported = |detail| refuse_at(id, Unserved::Contract(detail));
        let body_handles = self.typed.expression_table.expression_handles(measure.body);
        if body_handles.is_empty() {
            return Err(foreign_at(id, "declared measure has an empty body"));
        }
        if !measure.lexicographic {
            let [subject_handle] = subjects else {
                return Err(reject_at(
                    id,
                    "declared scalar measure requires exactly one subject",
                ));
            };
            let [body_handle] = body_handles else {
                return Err(reject_at(
                    id,
                    "declared scalar measure must contain exactly one expression",
                ));
            };
            let Some(parameter) = &measure.parameter else {
                return Err(foreign_at(
                    id,
                    "declared scalar measure has no subject parameter",
                ));
            };
            let subject = self.expression(id, slots, *subject_handle, None)?;
            let (param_value_type, param_borrowed) = match self
                .typed
                .type_reference_table
                .type_reference(parameter.type_reference)
            {
                TypeReferenceNode::Reference {
                    referee, access, ..
                } => (self.value_type(id, *referee)?, Some(*access)),
                _ => (self.value_type(id, parameter.type_reference)?, None),
            };
            if !same_measure_type(subject.result, Some(param_value_type)) {
                return Err(reject_at(
                    id,
                    "declared measure subject does not match its parameter type",
                ));
            }
            let return_type = self.value_type(id, measure.return_type)?;
            let param_slot = Slot {
                symbol: parameter.symbol,
                value_type: subject.result.unwrap_or(param_value_type),
                assignable: false,
                homed: false,
                erased: false,
                borrowed: param_borrowed,
                borrowed_regions: subject
                    .result
                    .map_or(crate::body::Regions::NONE, ValueType::regions),
            };
            let body = self.expression(id, &[param_slot], *body_handle, Some(return_type))?;
            if return_type.scalar().is_none() || body.result != Some(return_type) {
                return Err(reject_at(
                    id,
                    "declared measure body does not match its declared result type",
                ));
            }
            let substituted = substitute_measure_slot(&body, &subject)
                .ok_or_else(|| unsupported("declared measure reads outside its subject"))?;
            return Ok(vec![substituted]);
        }

        // Lexicographic measure: either record-owner fields on one record
        // subject (`measure Owner::Name lexicographic { f1, f2 }`), or a
        // component-per-subject tuple (`measure Pair lexicographic { V1, V2 }`).
        if subjects.len() == 1 {
            let subject = self.expression(id, slots, subjects[0], None)?;
            if let Some(ValueType::Record(record, _, _)) = subject.result
                && let Some(measures) = self.project_lexicographic_record_fields(
                    id,
                    measure,
                    &subject,
                    record,
                    body_handles,
                )?
            {
                return Ok(measures);
            }
        }
        if subjects.len() != body_handles.len() {
            return Err(reject_at(
                id,
                "lexicographic measure subject count does not match its components",
            ));
        }
        let mut measures = Vec::with_capacity(subjects.len());
        for (&subject_handle, &component_handle) in subjects.iter().zip(body_handles) {
            let component_selection =
                self.lexicographic_component_selection(id, component_handle)?;
            match self.resolve_selected_view(id, machine, component_selection, false)? {
                ResolvedView::Builtin { view, default } => {
                    let rank = self.apply_builtin_view(
                        id,
                        slots,
                        view,
                        default,
                        &[subject_handle],
                        &[],
                        fixed_bounds,
                    )?;
                    measures.push(rank);
                }
                ResolvedView::Measure(nested) => {
                    if nested.symbol == measure.symbol {
                        return Err(reject_at(
                            id,
                            "lexicographic measure cannot refer to itself",
                        ));
                    }
                    let nested_measures = self.apply_declared_measure(
                        id,
                        machine,
                        slots,
                        nested,
                        &[subject_handle],
                        fixed_bounds,
                    )?;
                    measures.extend(nested_measures);
                }
                ResolvedView::BoundedRange => {
                    unreachable!("resolve_selected_view never produces BoundedRange")
                }
            }
        }
        Ok(measures)
    }

    fn project_lexicographic_record_fields(
        &mut self,
        id: MachineId,
        measure: &MeasureDefinition,
        subject: &Expression,
        record: semantic_vocabulary::StructuralTypeId,
        components: &[ExpressionHandle],
    ) -> Checked<Option<Vec<Expression>>> {
        let name_members = self.typed.measure_path_members(measure.name);
        let owner_decl = self.record_source(id, record)?.declaration;
        let Some(owner_data) = self.typed.data_definition_by_symbol(owner_decl) else {
            return Ok(None);
        };
        if name_members.len() >= 2 {
            let mut rest = owner_data.name.as_str();
            let mut matched = true;
            for (index, member) in name_members.iter().take(name_members.len() - 1).enumerate() {
                if index > 0 {
                    let Some(after_sep) = rest.strip_prefix("::") else {
                        matched = false;
                        break;
                    };
                    rest = after_sep;
                }
                let Some(after_member) = rest.strip_prefix(member.as_str()) else {
                    matched = false;
                    break;
                };
                rest = after_member;
            }
            if !matched || !rest.is_empty() {
                return Err(reject_at(
                    id,
                    "lexicographic measure subject does not match its declared owner data",
                ));
            }
        } else if components.len() == 1
            && matches!(
                self.node(id, components[0])?,
                ExpressionNode::Name(path) if path.symbol.is_valid()
                    && matches!(
                        self.typed.symbols.get(path.symbol).kind,
                        symbols::SymbolKind::Machine | symbols::SymbolKind::Measure
                    )
            )
        {
            return Ok(None);
        }
        let mut projected = Vec::with_capacity(components.len());
        for &component in components {
            let field_expr = self.project_measure_field_path(id, subject, component)?;
            let normalized = if matches!(field_expr.result, Some(ValueType::Record(field_record, ..))
                if self.data_type(id, field_record)?.shape.length_operation().is_some())
            {
                let source = field_expr.source;
                self.measured_collection(
                    id,
                    field_expr,
                    crate::source_state::expression::CollectionMeasure::Length,
                    source,
                )?
            } else {
                field_expr
            };
            projected.push(normalized);
        }
        Ok(Some(projected))
    }

    fn project_measure_field_step(
        &mut self,
        id: MachineId,
        expr: Expression,
        field_name: &str,
    ) -> Checked<Expression> {
        let Some(ValueType::Record(record, _, regions)) = expr.result else {
            return Err(reject_at(
                id,
                "lexicographic measure field projection requires a record subject",
            ));
        };
        let declaration = self.record_source(id, record)?.declaration;
        let data = self
            .typed
            .data_definition_by_symbol(declaration)
            .ok_or_else(|| foreign_at(id, "lexicographic measure owner has no data declaration"))?;
        let field_symbol = self
            .typed
            .data_members(data)
            .iter()
            .find_map(|member| {
                let field = member.as_field()?;
                (field.name.as_str() == field_name).then_some(field.symbol)
            })
            .ok_or_else(|| {
                reject_at(
                    id,
                    "lexicographic measure component names no field of its owner",
                )
            })?;
        let opened = crate::read::authority::Opened::constructing(record);
        let crate::read::places::Member::Field(field_index) =
            self.member_of(id, opened, field_symbol)?
        else {
            return Err(reject_at(
                id,
                "lexicographic measure component must name a record field",
            ));
        };
        let field_ty = self.field_type(id, opened, regions, field_index)?;
        let source = expr.source;
        Ok(Expression {
            call_context: None,
            result: Some(field_ty),
            kind: ExpressionKind::Field {
                base: Box::new(expr),
                field: field_index,
            },
            source,
        })
    }

    fn project_measure_field_path(
        &mut self,
        id: MachineId,
        subject: &Expression,
        component: ExpressionHandle,
    ) -> Checked<Expression> {
        let typed = self.typed;
        if let ExpressionNode::Name(path) = self.node(id, component)? {
            let [member] = typed.expression_table.name_path_members(path.members) else {
                return Err(reject_at(
                    id,
                    "lexicographic measure component must name a field of its owner",
                ));
            };
            return self.project_measure_field_step(id, subject.clone(), member.as_str());
        }
        let mut field_names = Vec::new();
        let mut current = component;
        loop {
            match self.node(id, current)? {
                ExpressionNode::Name(path) => {
                    let [member] = typed.expression_table.name_path_members(path.members) else {
                        return Err(reject_at(
                            id,
                            "lexicographic measure component must name a field of its owner",
                        ));
                    };
                    field_names.push(member.as_str());
                    break;
                }
                ExpressionNode::Member(member) => {
                    field_names.push(member.member.as_str());
                    current = member.receiver;
                }
                _ => {
                    return Err(reject_at(
                        id,
                        "lexicographic measure component must name a field of its owner",
                    ));
                }
            }
        }
        let mut expr = subject.clone();
        for field_name in field_names.into_iter().rev() {
            expr = self.project_measure_field_step(id, expr, field_name)?;
        }
        Ok(expr)
    }

    fn lexicographic_component_selection(
        &self,
        id: MachineId,
        component: ExpressionHandle,
    ) -> Checked<RankingViewSelection> {
        let ExpressionNode::Name(path) = self.node(id, component)? else {
            return Err(reject_at(
                id,
                "lexicographic measure component must name an admitted ranking view",
            ));
        };
        if path.symbol.is_valid() {
            return Ok(RankingViewSelection::Declaration(path.symbol));
        }
        let members = self.typed.expression_table.name_path_members(path.members);
        let is_slice_length = matches!(
            members,
            [first, second] if first.as_str() == "Slice" && second.as_str() == "Length"
        ) || matches!(
            members,
            [only] if only.as_str() == "Slice::Length"
        );
        if is_slice_length {
            return Ok(RankingViewSelection::Builtin(RankingViewId::SLICE_LENGTH));
        }
        Err(reject_at(
            id,
            "lexicographic measure component has no admitted resolved selection",
        ))
    }

    fn distance_operands(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        lower: ExpressionHandle,
        upper: ExpressionHandle,
        default: bool,
    ) -> Checked<(Expression, Expression)> {
        let anonymous = |node: &ExpressionNode| matches!(node, ExpressionNode::Integer(literal) if literal.landing().is_none());
        let lower_anonymous = anonymous(self.node(id, lower)?);
        let upper_anonymous = anonymous(self.node(id, upper)?);
        let (lower, upper) = if lower_anonymous && !upper_anonymous {
            let upper = self.expression(id, slots, upper, None)?;
            let lower = self.expression(id, slots, lower, upper.result)?;
            (lower, upper)
        } else {
            let lower_context = lower_anonymous.then_some(ValueType::plain(ScalarType::Integer(
                catalog_natural_carrier(),
            )));
            let lower = self.expression(id, slots, lower, lower_context)?;
            let upper_context = if upper_anonymous { lower.result } else { None };
            let upper = self.expression(id, slots, upper, upper_context)?;
            (lower, upper)
        };
        let lower_type = natural_subject(id, &lower, default)?;
        let upper_type = natural_subject(id, &upper, default)?;
        if lower_type != upper_type {
            return Err(reject_at(
                id,
                "bounded distance needs one common unsigned integer carrier",
            ));
        }
        Ok((lower, upper))
    }
}

fn is_supported_rank_integer(integer: IntegerType) -> bool {
    match integer.width() {
        Some(IntegerWidth::Bits(bits)) => bits > 0,
        Some(IntegerWidth::Parameter(_)) => true,
        None => false,
    }
}

fn same_measure_type(left: Option<ValueType>, right: Option<ValueType>) -> bool {
    match (left, right) {
        (
            Some(ValueType::Record(left_id, left_qual, _)),
            Some(ValueType::Record(right_id, right_qual, _)),
        ) => left_id == right_id && left_qual == right_qual,
        (left, right) => left == right,
    }
}

fn substitute_measure_slot(expression: &Expression, subject: &Expression) -> Option<Expression> {
    let kind = match &expression.kind {
        ExpressionKind::Slot(0) => return Some(subject.clone()),
        ExpressionKind::Slot(_) => return None,
        ExpressionKind::Integer(value) => ExpressionKind::Integer(*value),
        ExpressionKind::Field { base, field } => ExpressionKind::Field {
            base: Box::new(substitute_measure_slot(base, subject)?),
            field: *field,
        },
        ExpressionKind::Index {
            base,
            index,
            contract,
        } => ExpressionKind::Index {
            base: Box::new(substitute_measure_slot(base, subject)?),
            index: Box::new(substitute_measure_slot(index, subject)?),
            contract: contract.clone(),
        },
        ExpressionKind::Call {
            callee: crate::body::CallTarget::Machine(callee),
            required_contract,
            static_reach_binding: None,
            static_reach_arguments,
            forwarded_binders,
            proof_arguments,
            arguments,
            designated: None,
        } if static_reach_arguments.is_empty()
            && forwarded_binders.is_empty()
            && proof_arguments.is_empty() =>
        {
            let arguments = arguments
                .iter()
                .map(|argument| substitute_measure_slot(argument, subject))
                .collect::<Option<Vec<_>>>()?;
            ExpressionKind::Call {
                callee: crate::body::CallTarget::Machine(*callee),
                required_contract: *required_contract,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments,
                designated: None,
            }
        }
        ExpressionKind::CollectionMeasure { base, measure } => ExpressionKind::CollectionMeasure {
            base: Box::new(substitute_measure_slot(base, subject)?),
            measure: *measure,
        },
        ExpressionKind::Strict {
            operation,
            policy,
            left,
            right,
        } => ExpressionKind::Strict {
            operation: *operation,
            policy: *policy,
            left: Box::new(substitute_measure_slot(left, subject)?),
            right: Box::new(substitute_measure_slot(right, subject)?),
        },
        ExpressionKind::Requalify(inner) => {
            ExpressionKind::Requalify(Box::new(substitute_measure_slot(inner, subject)?))
        }
        ExpressionKind::Cast(inner) => {
            ExpressionKind::Cast(Box::new(substitute_measure_slot(inner, subject)?))
        }
        _ => return None,
    };
    Some(Expression {
        call_context: expression.call_context,
        result: expression.result,
        source: expression.source,
        kind,
    })
}

// Both operands have the same unsigned carrier. The distance is zero past the limit.
fn distance(lower: Expression, upper: Expression) -> Expression {
    let result = lower.result;
    Expression {
        call_context: None,
        source: lower.source,
        kind: ExpressionKind::Strict {
            operation: Strict::Subtract,
            policy: Some(Policy::Saturating),
            left: Box::new(upper),
            right: Box::new(lower),
        },
        result: result.and_then(ValueType::scalar).map(ValueType::plain),
    }
}

fn catalog_natural_carrier() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a valid carrier")
}

fn natural_subject(id: MachineId, value: &Expression, default: bool) -> Checked<IntegerType> {
    let Some(ValueType::Scalar(ScalarType::Integer(integer), _)) = value.result else {
        return Err(reject_at(
            id,
            "natural ranking needs an unsigned integer subject",
        ));
    };
    if integer.sign() != IntegerSign::Unsigned || !is_supported_rank_integer(integer) {
        return Err(reject_at(
            id,
            "natural ranking needs an unsigned integer subject",
        ));
    }
    let catalog = catalog_natural_carrier();
    // Restricting the u64 order and clamped difference to a smaller unsigned
    // carrier preserves both denotations and avoids executing widening casts.
    if !default
        && (integer.is_address()
            || integer.bits().is_none()
            || (integer != catalog && !integer.can_widen_to(catalog)))
    {
        return Err(reject_at(
            id,
            "selected natural ranking subject cannot embed exactly in its u64 input",
        ));
    }
    Ok(integer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::TableNamePath;
    use crate::source_state::name::Identifier;
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};

    #[test]
    fn natural_subject_accepts_embeddable_unsigned_and_rejects_signed_or_wide_as_violation() {
        let id = MachineId::new(1).unwrap();
        let expr_of = |scalar| Expression {
            call_context: None,
            source: crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            kind: ExpressionKind::Slot(0),
            result: Some(ValueType::plain(scalar)),
        };
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u128_ty = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();

        assert_eq!(
            natural_subject(id, &expr_of(ScalarType::Integer(u32_ty)), false),
            Ok(u32_ty)
        );
        assert_eq!(
            natural_subject(id, &expr_of(ScalarType::Integer(i32_ty)), false)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            natural_subject(id, &expr_of(ScalarType::Boolean), false)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            natural_subject(id, &expr_of(ScalarType::Integer(u128_ty)), false)
                .unwrap_err()
                .reason,
            Violation
        );
    }

    #[test]
    fn ranking_selection_classifies_unresolved_as_violation_and_tag_mismatch_as_foreign_identity() {
        let id = MachineId::new(1).unwrap();
        let mut typed = TypedTrees::default();
        let mut slice_len_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut slice_len_members, Identifier::generated("Slice"));
        typed
            .expression_table
            .push_name_path_member(&mut slice_len_members, Identifier::generated("Length"));
        let slice_len = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: slice_len_members,
                ..TableNamePath::default()
            }));
        let unknown = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath::default()));

        let program = Program::new(&typed, false);
        assert_eq!(
            program.lexicographic_component_selection(id, slice_len),
            Ok(RankingViewSelection::Builtin(RankingViewId::SLICE_LENGTH))
        );
        assert_eq!(
            program
                .lexicographic_component_selection(id, unknown)
                .unwrap_err()
                .reason,
            Violation
        );

        let machine = Machine::default();
        assert_eq!(
            program
                .resolve_selected_view(id, &machine, RankingViewSelection::Unresolved, false)
                .err()
                .unwrap()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .resolve_selected_view(
                    id,
                    &machine,
                    RankingViewSelection::Builtin(RankingViewId::SLICE_LENGTH),
                    true,
                )
                .err()
                .unwrap()
                .reason,
            ForeignIdentity
        );
    }

    #[test]
    fn ranking_views_and_carriers_classify_foreign_identity_violation_and_unsupported() {
        use crate::source_state::expression::TableRangeExpression;
        use crate::source_state::ranking::RankingExpressionCustody;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::Unsupported;

        let id = MachineId::new(1).unwrap();
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut children = symbols
            .insert_children(
                root,
                [
                    (SymbolKind::Machine, SymbolNameRef::Static("loop_fn")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("flag")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("big")),
                ],
            )
            .handles();
        let machine_sym = children.next().unwrap();
        let flag_sym = children.next().unwrap();
        let big_sym = children.next().unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut flag_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut flag_members, Identifier::generated("flag"));
        let mut big_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut big_members, Identifier::generated("big"));
        let flag_expr = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                symbol: flag_sym,
                members: flag_members,
                ..TableNamePath::default()
            }));
        let big_expr = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                symbol: big_sym,
                members: big_members,
                ..TableNamePath::default()
            }));
        let range_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Range(TableRangeExpression {
                    start: flag_expr,
                    end: flag_expr,
                    end_inclusive: true,
                }));

        // Unknown catalog RankingViewId reports ForeignIdentity.
        let mut program = Program::new(&typed, false);
        assert_eq!(
            program
                .apply_builtin_view(id, &[], RankingViewId(99), false, &[], &[], &mut Vec::new())
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // `substitute_measure_slot` substitutes Slot(0) and returns None on unsupported kinds.
        let subject = Expression {
            call_context: None,
            source: crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            kind: ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(0)),
            result: Some(ValueType::plain(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            ))),
        };
        let slot0 = Expression {
            kind: ExpressionKind::Slot(0),
            ..subject.clone()
        };
        let bool_body = Expression {
            kind: ExpressionKind::Boolean(true),
            result: Some(ValueType::plain(ScalarType::Boolean)),
            ..subject.clone()
        };
        assert_eq!(substitute_measure_slot(&slot0, &subject), Some(subject));
        assert_eq!(substitute_measure_slot(&bool_body, &slot0), None);

        // BoundedRange ranking classifies non-integer carrier (`bool`) as Violation
        // and unbounded mathematical integer (`Int`) as Unsupported.
        let mut machine = Machine {
            symbol: machine_sym,
            ..Machine::default()
        };
        machine.termination_plan.implementation_witness =
            Some(source_declarations::RankingWitness {
                subjects: vec!["x".to_owned()],
                rank_range: Some(source_declarations::RankRange {
                    floor: "0".to_owned(),
                    ceiling: "1".to_owned(),
                    ceiling_inclusive: true,
                }),
                ..Default::default()
            });
        let slots = [
            Slot {
                symbol: flag_sym,
                value_type: ValueType::plain(ScalarType::Boolean),
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
            Slot {
                symbol: big_sym,
                value_type: ValueType::plain(ScalarType::Integer(IntegerType::unbounded(
                    IntegerSign::Signed,
                ))),
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
        ];

        let mut typed_bool = typed.clone();
        typed_bool
            .ranking_expression_custody
            .push(RankingExpressionCustody {
                machine: machine_sym,
                subjects: vec![flag_expr],
                view: RankingViewSelection::Unresolved,
                view_arguments: Vec::new(),
                rank_range: Some(range_expr),
            });
        let mut program = Program::new(&typed_bool, false);
        assert_eq!(
            program.ranking(id, &machine, &slots).unwrap_err().reason,
            Violation
        );

        let mut typed_int = typed;
        typed_int
            .ranking_expression_custody
            .push(RankingExpressionCustody {
                machine: machine_sym,
                subjects: vec![big_expr],
                view: RankingViewSelection::Unresolved,
                view_arguments: Vec::new(),
                rank_range: Some(range_expr),
            });
        let mut program = Program::new(&typed_int, false);
        assert_eq!(
            program.ranking(id, &machine, &slots).unwrap_err().reason,
            Unsupported
        );
    }
}
