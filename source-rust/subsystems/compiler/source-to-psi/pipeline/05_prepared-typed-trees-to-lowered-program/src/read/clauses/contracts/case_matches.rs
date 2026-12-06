use super::*;
use crate::source_state::expression::{
    CompletedValueCapture, MatchFieldAction, MatchPattern, TableMatchExpression, TableSavedSubject,
    ValueCaptureOwner,
};

pub(in crate::read) struct ClauseMatchSubject {
    capture: arena::Handle<CompletedValueCapture>,
    owner: SymbolHandle,
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    value_type: ValueType,
}

impl Program<'_> {
    pub(super) fn contract_match_projection(
        &self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        saved: &TableSavedSubject,
    ) -> Checked<Option<(PlaceId, Vec<ScalarReadProjection>, ValueType)>> {
        let subject = self
            .clause_match_subjects
            .iter()
            .rev()
            .find(|subject| subject.capture == saved.capture && subject.owner == scope.owner);
        let Some(subject) =
            subject.filter(|_| saved.component == language_core::PatternComponent::Fields)
        else {
            return Err(foreign_identity(
                id,
                "match payload outside its selected subject",
            ));
        };
        Ok(Some((
            subject.root,
            subject.path.iter().copied().map(Into::into).collect(),
            subject.value_type,
        )))
    }

    /// An exhaustive match of unguarded sum cases (with an optional trailing
    /// wildcard arm covering remaining cases) is the conjunction of its case
    /// implications. The captured paths still name the original value, so arm
    /// fields retain their case, carrier, permissions and owner.
    pub(super) fn contract_case_match(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        matched: &TableMatchExpression,
    ) -> Checked<Proposition> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let table = &self.typed.expression_table;
        let &[subject_capture] = table.match_captures(*matched) else {
            return Err(unserved("case contract requires a single match subject"));
        };
        if !table.contains_value_capture(subject_capture) {
            return Err(foreign_identity(id, "match without its contract subject"));
        }
        let capture = table.value_capture(subject_capture);
        if capture.owner != ValueCaptureOwner::Match || capture.definition != expression {
            return Err(foreign_identity(id, "match without its contract subject"));
        }
        let Some((root, path, value_type)) = self.projected(id, scope, capture.subject)? else {
            return Err(unserved("match on a value without a structural path"));
        };
        let record = self
            .opened(id, Some(value_type), Access::Read)?
            .ok_or_else(|| unserved("match on a non-structural value"))?;
        let case_count = self.data_type(id, record.record())?.cases().len();
        let mut covered = vec![false; case_count];
        if covered.is_empty() {
            return Err(unserved("contract match on a value without sum cases"));
        }
        let mut clauses = Vec::new();
        self.clause_match_subjects.push(ClauseMatchSubject {
            capture: subject_capture,
            owner: scope.owner,
            root,
            path: path.clone(),
            value_type,
        });
        let result = (|| {
            for arm in table.match_arms(matched.arms) {
                if arm.guard.is_valid() {
                    return Err(unserved("case contract with a guarded row"));
                }
                match table.match_patterns(arm.patterns) {
                    [MatchPattern::Wildcard] => {
                        let conclusion = self.clause(id, scope, arm.value)?;
                        let mut matched_any = false;
                        for (case, slot) in covered.iter_mut().enumerate() {
                            if std::mem::replace(slot, true) {
                                continue;
                            }
                            matched_any = true;
                            let membership = Proposition::StructuralCaseMembership {
                                subject: StructuralCaseSubject::new(root, path.clone()),
                                case: self.data_type(id, record.record())?.cases()[case].id,
                            };
                            clauses.push(Proposition::Implication {
                                premise: Box::new(membership),
                                conclusion: Box::new(conclusion.clone()),
                            });
                        }
                        if !matched_any {
                            return Err(unserved("contract match with overlapping cases"));
                        }
                    }
                    [MatchPattern::Destructure(pattern)] => {
                        if pattern.guard.is_valid() {
                            return Err(unserved("case contract with a guarded row"));
                        }
                        if table
                            .match_fields(pattern.fields)
                            .iter()
                            .any(|field| matches!(field.action, MatchFieldAction::Equal(_)))
                        {
                            return Err(unserved("contract match with a payload test"));
                        }
                        let case = self.case_pattern(
                            id,
                            record,
                            pattern,
                            SourceOrigin::of(arm.source_span),
                        )?;
                        if std::mem::replace(&mut covered[case], true) {
                            return Err(unserved("contract match with overlapping cases"));
                        }
                        let membership = Proposition::StructuralCaseMembership {
                            subject: StructuralCaseSubject::new(root, path.clone()),
                            case: self.data_type(id, record.record())?.cases()[case].id,
                        };
                        let expected = canonical::conjunction(
                            vec![membership.clone(), Proposition::Truth],
                            id,
                        )?;
                        if self.clause(id, scope, pattern.condition)? != expected {
                            return Err(foreign_identity(
                                id,
                                "contract match whose arm condition differs from its case",
                            ));
                        }
                        clauses.push(Proposition::Implication {
                            premise: Box::new(membership),
                            conclusion: Box::new(self.clause(id, scope, arm.value)?),
                        });
                    }
                    _ => {
                        return Err(unserved(
                            "contract match with a pattern other than a sum case",
                        ));
                    }
                }
            }
            if covered.contains(&false) {
                return Err(unserved("contract match that omits a case"));
            }
            canonical::conjunction(clauses, id)
        })();
        self.clause_match_subjects.pop();
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{CaseType, RecordField, RecordType};
    use crate::read::places::RecordSource;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{
        TableBinaryExpression, TableDestructurePattern, TableMatchArm, TableNamePath,
    };
    use crate::source_state::name::Identifier;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{
        ByteSequencePredicateSet, IntegerSign, IntegerType, StructuralCaseId, StructuralFieldId,
        StructuralTypeId,
    };
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported};

    fn sum_fixture() -> (
        TypedTrees,
        SymbolHandle,
        SymbolHandle,
        SymbolHandle,
        SymbolHandle,
        SymbolHandle,
        ExpressionHandle,
    ) {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut top = symbols
            .insert_children(
                root,
                [
                    (SymbolKind::State, SymbolNameRef::Static("m")),
                    (SymbolKind::Data, SymbolNameRef::Static("Choice")),
                ],
            )
            .handles();
        let owner = top.next().unwrap();
        let data_sym = top.next().unwrap();
        let mut cases = symbols
            .insert_children(
                data_sym,
                [
                    (SymbolKind::Variant, SymbolNameRef::Static("A")),
                    (SymbolKind::Variant, SymbolNameRef::Static("B")),
                ],
            )
            .handles();
        let case_a = cases.next().unwrap();
        let case_b = cases.next().unwrap();
        let param = symbols
            .insert_children(owner, [(SymbolKind::Parameter, SymbolNameRef::Static("x"))])
            .handles()
            .next()
            .unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut members, Identifier::generated("x"));
        let subject_expr = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                symbol: param,
                ..TableNamePath::default()
            }));
        (typed, owner, data_sym, case_a, case_b, param, subject_expr)
    }

    fn install_sum(
        program: &mut Program<'_>,
        data_sym: SymbolHandle,
        case_a: SymbolHandle,
        case_b: SymbolHandle,
    ) -> StructuralTypeId {
        let u32_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        ));
        let record = RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            cleanup: None,
            identity: String::from("Choice"),
            shape: StorageShape::Sum(vec![
                CaseType {
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: String::from("A"),
                    fields: vec![RecordField {
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: String::from("v"),
                        value_type: u32_ty,
                        byte_predicates: ByteSequencePredicateSet::EMPTY,
                    }],
                },
                CaseType {
                    id: StructuralCaseId::new(2).unwrap(),
                    identity: String::from("B"),
                    fields: Vec::new(),
                },
            ]),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        program.push_record_row(
            record,
            RecordSource {
                declaration: data_sym,
                cases: vec![
                    (case_a, vec![SymbolHandle::from_arena_index(99)]),
                    (case_b, Vec::new()),
                ],
                ..Default::default()
            },
        )
    }

    #[test]
    fn contract_match_projection_reports_missing_subject_or_wrong_component_as_foreign_identity() {
        let typed = TypedTrees::default();
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).unwrap();
        let owner = SymbolHandle::from_arena_index(2);
        let capture = arena::Handle::from_arena_index(1);
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: false,
            logical: None,
        };

        let missing = program
            .contract_match_projection(
                id,
                &scope,
                &TableSavedSubject {
                    capture,
                    component: language_core::PatternComponent::Fields,
                    pattern_head: ExpressionHandle::invalid(),
                },
            )
            .unwrap_err();
        assert_eq!(missing.reason, ForeignIdentity);

        program.clause_match_subjects.push(ClauseMatchSubject {
            capture,
            owner,
            root: PlaceId::new(1).unwrap(),
            path: Vec::new(),
            value_type: ValueType::record(StructuralTypeId::new(1).unwrap()),
        });
        let wrong_component = program
            .contract_match_projection(
                id,
                &scope,
                &TableSavedSubject {
                    capture,
                    component: language_core::PatternComponent::Case,
                    pattern_head: ExpressionHandle::invalid(),
                },
            )
            .unwrap_err();
        assert_eq!(wrong_component.reason, ForeignIdentity);
    }

    #[test]
    fn contract_case_match_lowers_wildcard_arms_and_classifies_handoff_defects() {
        let (mut typed, owner, data_sym, case_a, case_b, param, subject_expr) = sum_fixture();
        let capture_ok = typed.expression_table.insert_match_subject(subject_expr);
        let captures_ok = typed.expression_table.insert_match_captures([capture_ok]);
        let true_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let false_expr = typed
            .expression_table
            .insert(ExpressionNode::Boolean(false));

        // Positive: single wildcard arm covers both cases cleanly.
        let wild_pat = typed
            .expression_table
            .insert_match_patterns([MatchPattern::Wildcard]);
        let arms_ok = typed.expression_table.insert_match_arms([TableMatchArm {
            patterns: wild_pat,
            guard: ExpressionHandle::invalid(),
            value: true_expr,
            source_span: Default::default(),
        }]);
        let match_ok = TableMatchExpression {
            subjects: captures_ok,
            arms: arms_ok,
        };
        let match_ok_expr = typed
            .expression_table
            .insert(ExpressionNode::Match(match_ok));

        // Negative twin: second wildcard arm after all cases covered -> Unsupported (overlapping).
        let capture_dup = typed.expression_table.insert_match_subject(subject_expr);
        let captures_dup = typed.expression_table.insert_match_captures([capture_dup]);
        let arms_dup = typed.expression_table.insert_match_arms([
            TableMatchArm {
                patterns: wild_pat,
                guard: ExpressionHandle::invalid(),
                value: true_expr,
                source_span: Default::default(),
            },
            TableMatchArm {
                patterns: wild_pat,
                guard: ExpressionHandle::invalid(),
                value: false_expr,
                source_span: Default::default(),
            },
        ]);
        let match_dup = TableMatchExpression {
            subjects: captures_dup,
            arms: arms_dup,
        };
        let match_dup_expr = typed
            .expression_table
            .insert(ExpressionNode::Match(match_dup));

        // Stale capture handle -> ForeignIdentity.
        let stale_captures = typed
            .expression_table
            .insert_match_captures([arena::Handle::from_arena_index(999)]);
        let match_stale = TableMatchExpression {
            subjects: stale_captures,
            arms: arms_ok,
        };

        // Pattern with pattern.guard set -> Unsupported; tampered pattern.condition -> ForeignIdentity.
        let mut case_b_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut case_b_members, Identifier::generated("Choice"));
        typed
            .expression_table
            .push_name_path_member(&mut case_b_members, Identifier::generated("B"));
        let head_b = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: case_b_members,
                symbol: case_b,
                ..TableNamePath::default()
            }));
        let guarded_pat =
            typed
                .expression_table
                .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
                    head: head_b,
                    guard: true_expr,
                    condition: true_expr,
                    ..Default::default()
                })]);
        let match_guarded = TableMatchExpression {
            subjects: captures_ok,
            arms: typed.expression_table.insert_match_arms([TableMatchArm {
                patterns: guarded_pat,
                guard: ExpressionHandle::invalid(),
                value: true_expr,
                source_span: Default::default(),
            }]),
        };

        let bad_cond =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    left: true_expr,
                    operator: BinaryOperator::And,
                    right: false_expr,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let tampered_pat =
            typed
                .expression_table
                .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
                    head: head_b,
                    guard: ExpressionHandle::invalid(),
                    condition: bad_cond,
                    ..Default::default()
                })]);
        let match_tampered = TableMatchExpression {
            subjects: captures_ok,
            arms: typed.expression_table.insert_match_arms([TableMatchArm {
                patterns: tampered_pat,
                guard: ExpressionHandle::invalid(),
                value: true_expr,
                source_span: Default::default(),
            }]),
        };

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let sum_ty = install_sum(&mut program, data_sym, case_a, case_b);
        let slots = [Slot {
            symbol: param,
            value_type: ValueType::record(sum_ty),
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let scope = ClauseScope {
            slots: &slots,
            values: &[None],
            bound: &[],
            owner,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };

        let prop = program
            .contract_case_match(id, &scope, match_ok_expr, &match_ok)
            .expect("wildcard arm lowers over all uncovered cases");
        assert!(matches!(&prop, Proposition::Conjunction(parts) if parts.len() == 2));

        let overlap = program
            .contract_case_match(id, &scope, match_dup_expr, &match_dup)
            .unwrap_err();
        assert_eq!(overlap.reason, Unsupported);

        let stale = program
            .contract_case_match(id, &scope, match_ok_expr, &match_stale)
            .unwrap_err();
        assert_eq!(stale.reason, ForeignIdentity);

        // Passing `match_dup_expr` with `match_ok` whose capture points to `match_ok_expr`.
        let wrong_def = program
            .contract_case_match(id, &scope, match_dup_expr, &match_ok)
            .unwrap_err();
        assert_eq!(wrong_def.reason, ForeignIdentity);

        let guarded = program
            .contract_case_match(id, &scope, match_ok_expr, &match_guarded)
            .unwrap_err();
        assert_eq!(guarded.reason, Unsupported);

        let tampered = program
            .contract_case_match(id, &scope, match_ok_expr, &match_tampered)
            .unwrap_err();
        assert_eq!(tampered.reason, ForeignIdentity);
    }
}
