// Unit tests for `clauses`: exact substitution, IEEE float meaning templates,
// sufficient-goal alternatives, and callback `ensures` relation binding.

use super::*;

#[cfg(test)]
mod clause_tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, StructuralFieldId};

    #[test]
    fn ieee_clauses_keep_the_predicate_and_exact_actuals() {
        use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue};
        let format = IeeeFloatFormat::Binary32;
        let value =
            |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::IeeeFloat(format));
        for kind in [
            IeeeFloatComparisonKind::Equal,
            IeeeFloatComparisonKind::NotEqual,
            IeeeFloatComparisonKind::LessThan,
            IeeeFloatComparisonKind::NotLessThan,
            IeeeFloatComparisonKind::LessOrEqual,
            IeeeFloatComparisonKind::NotLessOrEqual,
        ] {
            let original = Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: value(1),
                right: value(2),
            };
            let expected = if kind.is_symmetric() {
                (value(1), value(2))
            } else {
                (value(2), value(1))
            };
            assert_eq!(
                substitute_clause(&original, &mut Inputs).unwrap(),
                Proposition::ScalarIeeeFloatComparison {
                    kind,
                    format,
                    left: expected.0,
                    right: expected.1
                }
            );
        }
        for bits in [0x8000_0000, 0x7fc0_0042] {
            let literal = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(bits));
            assert_eq!(
                substitute_clause_term(&literal, &mut Inputs).unwrap(),
                literal
            );
        }
    }

    struct Inputs;

    fn scalar_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap())
    }

    impl ClauseBindings for Inputs {
        type Error = &'static str;

        fn value(
            &mut self,
            formal: ValueId,
            carrier: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            match formal.get() {
                1 | 2 => Ok(ScalarTerm::value(
                    ValueId::new(3 - formal.get()).unwrap(),
                    carrier,
                )),
                _ => Err("unbound value"),
            }
        }

        fn field(
            &mut self,
            _: ContentPlaceVersion,
            root: PlaceId,
            path: &[CanonicalStructuralPathSegment],
            carrier: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            if root.get() != 1 {
                return Err("unbound root");
            }
            match path {
                [CanonicalStructuralPathSegment::Field(field)] if field.get() == 2 => {
                    Ok(ScalarTerm::value(ValueId::new(7).unwrap(), carrier))
                }
                _ => Err("unbound field"),
            }
        }

        fn case(
            &mut self,
            _: ContentPlaceVersion,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: StructuralCaseId,
        ) -> Result<CaseAnswer, Self::Error> {
            Err("unbound case")
        }
    }

    #[test]
    fn checked_clause_substitution_preserves_selected_fields_and_simultaneous_values() {
        let field = |selected| ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(selected).unwrap(),
            )],
            scalar_type: scalar_type().as_integer().unwrap(),
        };
        let value = |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), scalar_type());
        let clause = Proposition::LessThan(field(2), value(1));
        assert_eq!(
            substitute_clause(&clause, &mut Inputs),
            Ok(Proposition::LessThan(value(7), value(2)))
        );
        assert_eq!(
            substitute_clause(&Proposition::LessThan(field(1), value(1)), &mut Inputs),
            Err("unbound field")
        );
        assert_eq!(
            substitute_clause(&Proposition::LessThan(field(2), value(3)), &mut Inputs),
            Err("unbound value")
        );
        assert_eq!(
            substitute_clause(&Proposition::LessThan(value(1), value(2)), &mut Inputs),
            Ok(Proposition::LessThan(value(2), value(1)))
        );
    }

    #[test]
    fn mathematical_substitution_preserves_operand_order_and_simultaneous_names() {
        let integer = scalar_type().as_integer().unwrap();
        let value = |raw| IntegerMathTerm::MathValue {
            source_type: integer,
            value: ValueId::new(raw).unwrap(),
        };
        let expression = |left, right| {
            IntegerMathTerm::Subtract(
                Box::new(value(left)),
                Box::new(IntegerMathTerm::Embed(Box::new(
                    ScalarTerm::ExactIntegerAdd {
                        scalar_type: integer,
                        left: Box::new(ScalarTerm::value(
                            ValueId::new(right).unwrap(),
                            scalar_type(),
                        )),
                        right: Box::new(ScalarTerm::Integer {
                            scalar_type: integer,
                            value: IntegerValue::Unsigned(1),
                        }),
                    },
                ))),
            )
        };
        let clause = Proposition::IntegerMathEqual(
            IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
            expression(1, 2),
        );
        clause.validate().unwrap();
        assert_eq!(
            substitute_clause(&clause, &mut Inputs),
            Ok(Proposition::IntegerMathEqual(
                IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
                expression(2, 1)
            ))
        );
        let foreign = Proposition::IntegerMathEqual(
            IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
            expression(1, 99),
        );
        assert_eq!(
            substitute_clause(&foreign, &mut Inputs),
            Err("unbound value")
        );
    }

    #[test]
    fn computed_bindings_receive_resolved_children_and_keep_their_failures() {
        struct Computations {
            pending: Vec<ScalarTerm>,
            refuse_child: bool,
        }

        impl ClauseBindings for Computations {
            type Error = &'static str;

            fn value(
                &mut self,
                id: ValueId,
                scalar: ScalarType,
            ) -> Result<ScalarTerm, Self::Error> {
                Inputs.value(id, scalar)
            }

            fn field(
                &mut self,
                version: ContentPlaceVersion,
                root: PlaceId,
                path: &[CanonicalStructuralPathSegment],
                scalar: ScalarType,
            ) -> Result<ScalarTerm, Self::Error> {
                Inputs.field(version, root, path, scalar)
            }

            fn case(
                &mut self,
                version: ContentPlaceVersion,
                root: PlaceId,
                path: &[CanonicalStructuralPathSegment],
                case: StructuralCaseId,
            ) -> Result<CaseAnswer, Self::Error> {
                Inputs.case(version, root, path, case)
            }

            fn computed(&mut self, term: ScalarTerm) -> Result<ScalarTerm, Self::Error> {
                if self.refuse_child {
                    return Err("child formation refused");
                }
                assert!(
                    term.operands()
                        .iter()
                        .all(|term| term.operands().is_empty())
                );
                let result = ScalarTerm::value(
                    ValueId::new(10 + self.pending.len() as u64).unwrap(),
                    term.scalar_type(),
                );
                self.pending.push(term);
                Ok(result)
            }
        }

        let integer = scalar_type().as_integer().unwrap();
        let value = |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), scalar_type());
        let one = ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).unwrap();
        let field = ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(2).unwrap(),
            )],
            scalar_type: integer,
        };
        let child = ScalarTerm::exact_integer_subtract(integer, value(1), one.clone()).unwrap();
        let expression = ScalarTerm::exact_integer_add(integer, field, child).unwrap();
        let mut inputs = Computations {
            pending: Vec::new(),
            refuse_child: false,
        };
        assert_eq!(
            substitute_clause_term(&expression, &mut inputs),
            Ok(value(11))
        );
        assert_eq!(
            inputs.pending,
            [
                ScalarTerm::exact_integer_subtract(integer, value(2), one).unwrap(),
                ScalarTerm::exact_integer_add(integer, value(7), value(10)).unwrap(),
            ],
            "the parent keeps the resolved field and exact child correspondence",
        );
        let mut refused = Computations {
            pending: Vec::new(),
            refuse_child: true,
        };
        assert_eq!(
            substitute_clause_term(&expression, &mut refused),
            Err("child formation refused"),
        );
        assert!(
            refused.pending.is_empty(),
            "the parent must never be registered"
        );
    }

    #[test]
    fn implication_substitution_keeps_both_scoped_operands_and_refuses_unbound_names() {
        let predicate = |raw| {
            Proposition::Equal(
                ScalarTerm::value(
                    ValueId::new(raw).unwrap(),
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                ScalarTerm::Boolean(true),
            )
        };
        let negated = Proposition::Implication {
            premise: Box::new(predicate(1)),
            conclusion: Box::new(Proposition::Falsehood),
        };
        assert_eq!(
            substitute_clause(&negated, &mut Inputs),
            Ok(Proposition::Implication {
                premise: Box::new(predicate(2)),
                conclusion: Box::new(Proposition::Falsehood),
            })
        );
        let both = Proposition::Implication {
            premise: Box::new(predicate(1)),
            conclusion: Box::new(predicate(2)),
        };
        assert_eq!(
            substitute_clause(&both, &mut Inputs),
            Ok(Proposition::Implication {
                premise: Box::new(predicate(2)),
                conclusion: Box::new(predicate(1)),
            })
        );
        let unknown_conclusion = Proposition::Implication {
            premise: Box::new(Proposition::Falsehood),
            conclusion: Box::new(predicate(3)),
        };
        assert_eq!(
            substitute_clause(&unknown_conclusion, &mut Inputs),
            Err("unbound value")
        );
        let unbound = Proposition::Implication {
            premise: Box::new(predicate(3)),
            conclusion: Box::new(Proposition::Truth),
        };
        assert_eq!(
            substitute_clause(&unbound, &mut Inputs),
            Err("unbound value")
        );
    }
}

#[cfg(test)]
mod meaning_template_tests {
    use super::*;
    use numerics::float_semantics::{
        FloatSemanticOperation,
        FloatSemanticValueKind::{Format, Meaning},
    };
    use semantic_vocabulary::{ClauseIdentity, IeeeFloatFormat, StructuralFieldId};

    fn equation(right: ScalarTerm) -> Proposition {
        let float_format = IeeeFloatFormat::Binary32;
        let scalar = ScalarType::IeeeFloat(float_format);
        let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "subtract",
            &[Format, Meaning, Meaning],
            Meaning,
        )
        .unwrap();
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                value(3),
                operation.contract_identity(),
                float_format,
                [value(1), right],
            )
            .unwrap(),
        )
    }

    struct Actuals {
        wrong_format: bool,
        missing_result: bool,
    }
    impl ClauseBindings for Actuals {
        type Error = &'static str;
        fn value(&mut self, id: ValueId, scalar: ScalarType) -> Result<ScalarTerm, Self::Error> {
            let actual = match id.get() {
                1 => 2,
                2 => 1,
                3 if !self.missing_result => 30,
                _ => return Err("unmapped formal/result"),
            };
            Ok(ScalarTerm::value(
                ValueId::new(actual).unwrap(),
                if self.wrong_format {
                    ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)
                } else {
                    scalar
                },
            ))
        }
        fn field(
            &mut self,
            version: ContentPlaceVersion,
            _: PlaceId,
            path: &[CanonicalStructuralPathSegment],
            scalar: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            let ScalarType::IeeeFloat(format) = scalar else {
                return Err("not a float field");
            };
            Ok(ScalarTerm::IeeeFloatField {
                version,
                root: PlaceId::new(5).unwrap(),
                path: path.to_vec(),
                format,
            })
        }
        fn case(
            &mut self,
            _: ContentPlaceVersion,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: StructuralCaseId,
        ) -> Result<CaseAnswer, Self::Error> {
            Err("not a case")
        }
        fn validate_float_meaning_source(&mut self, _: &ScalarTerm) -> Result<(), Self::Error> {
            // This test checks template substitution, not concrete projection admission.
            Ok(())
        }
    }

    #[test]
    fn failed_source_mapping_rejects_the_enclosing_proposition() {
        use crate::substitution::{
            substitute_proposition_structural_places_with, substitute_proposition_values_with,
        };
        let scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
        let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
        let mut original = equation(value(2));
        let wrong = ScalarTerm::boolean(false);
        assert!(substitute_proposition_values_with(&original, &|_| Some(&wrong)).is_err());

        // Aliased actuals must still be interned together, preserving the equation.
        let actual = value(9);
        let mapped = substitute_proposition_values_with(&original, &|_| Some(&actual)).unwrap();
        let Proposition::DeclarationIdentity(mapped) = &mapped else {
            unreachable!()
        };
        mapped.validate_float_meaning().unwrap();
        assert_eq!(mapped.float_sources().collect::<Vec<_>>(), vec![&actual]);

        let Proposition::DeclarationIdentity(clause) = &mut original else {
            unreachable!()
        };
        let semantic_vocabulary::FloatMeaningClauseValue::Projection { contract, .. } =
            clause.float_meaning_row_mut(0).unwrap()
        else {
            unreachable!()
        };
        contract.commitment[0] ^= 1;
        let invalid = Proposition::Implication {
            premise: Box::new(Proposition::Truth),
            conclusion: Box::new(Proposition::Conjunction(vec![original])),
        };
        let error = substitute_proposition_values_with(&invalid, &|_| None).unwrap_err();
        assert_eq!(
            error,
            "float meaning projection lost its exact catalog contract"
        );
        assert_eq!(
            substitute_proposition_structural_places_with(&invalid, &|_| None).unwrap_err(),
            error
        );
    }

    #[test]
    fn float_meaning_templates_substitute_actuals_results_and_saved_field_versions() {
        let scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
        let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
        let original = equation(value(2));
        let mapped = substitute_clause(
            &original,
            &mut Actuals {
                wrong_format: false,
                missing_result: false,
            },
        )
        .unwrap();
        let Proposition::DeclarationIdentity(clause) = &mapped else {
            unreachable!()
        };
        let ids = clause
            .float_sources()
            .map(|source| match source {
                ScalarTerm::Value { id, .. } => id.get(),
                _ => panic!("an actual/result lost its scalar identity"),
            })
            .collect::<Vec<_>>();
        assert_eq!(ids, vec![30, 2, 1]);
        assert_eq!(clause.left, 0);
        assert_eq!(clause.right, 3);
        let semantic_vocabulary::FloatMeaningClauseValue::Application {
            contract,
            format,
            operands,
        } = clause.float_meaning_row(3).unwrap()
        else {
            panic!("semantic application was lost")
        };
        assert_eq!(*format, IeeeFloatFormat::Binary32);
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "subtract",
            &[Format, Meaning, Meaning],
            Meaning,
        )
        .unwrap();
        assert_eq!(*contract, operation.contract_identity());
        assert_eq!(
            operands,
            &vec![
                semantic_vocabulary::FloatMeaningClauseOperand::Format(IeeeFloatFormat::Binary32),
                semantic_vocabulary::FloatMeaningClauseOperand::Meaning(
                    semantic_vocabulary::FloatMeaningSlot(1)
                ),
                semantic_vocabulary::FloatMeaningClauseOperand::Meaning(
                    semantic_vocabulary::FloatMeaningSlot(2)
                ),
            ]
        );
        assert!(
            substitute_clause(
                &original,
                &mut Actuals {
                    wrong_format: true,
                    missing_result: false
                }
            )
            .is_err()
        );
        assert!(
            substitute_clause(
                &original,
                &mut Actuals {
                    wrong_format: false,
                    missing_result: true
                }
            )
            .is_err()
        );
        for version in [ContentPlaceVersion::Current, ContentPlaceVersion::Entry] {
            let field = ScalarTerm::IeeeFloatField {
                version,
                root: PlaceId::new(1).unwrap(),
                path: vec![CanonicalStructuralPathSegment::Field(
                    StructuralFieldId::new(7).unwrap(),
                )],
                format: IeeeFloatFormat::Binary32,
            };
            let mapped = substitute_clause(
                &equation(field),
                &mut Actuals {
                    wrong_format: false,
                    missing_result: false,
                },
            )
            .unwrap();
            let Proposition::DeclarationIdentity(clause) = &mapped else {
                unreachable!()
            };
            assert!(clause.float_sources().any(|source| matches!(source, ScalarTerm::IeeeFloatField { version: actual, root, .. } if *actual==version && root.get()==5)));
        }
    }
}

#[cfg(test)]
mod sufficient_goal_tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    struct Alternatives;

    impl ClauseBindings for Alternatives {
        type Error = &'static str;
        fn value(&mut self, _: ValueId, _: ScalarType) -> Result<ScalarTerm, Self::Error> {
            Err("no scalar value")
        }
        fn field(
            &mut self,
            _: ContentPlaceVersion,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            Err("no single reaching identity")
        }
        fn field_alternatives(
            &mut self,
            _: ContentPlaceVersion,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: ScalarType,
        ) -> Result<GoalValues, Self::Error> {
            Ok(GoalValues::choices(vec![literal(1), literal(2)]))
        }
        fn case(
            &mut self,
            _: ContentPlaceVersion,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: StructuralCaseId,
        ) -> Result<CaseAnswer, Self::Error> {
            Err("no case")
        }
    }

    fn byte() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap()
    }
    fn literal(value: u128) -> ScalarTerm {
        ScalarTerm::integer(byte(), IntegerValue::Unsigned(value)).unwrap()
    }
    fn field(index: u64) -> ScalarTerm {
        ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::FixedIndex(index)],
            scalar_type: byte(),
        }
    }

    #[test]
    fn sufficient_goals_require_every_alternative_without_creating_read_equations() {
        let goal = Proposition::LessOrEqual(field(0), literal(2));
        assert!(substitute_clause(&goal, &mut Alternatives).is_err());
        assert_eq!(
            substitute_sufficient_clause(&goal, &mut Alternatives).unwrap(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(literal(1), literal(2)),
                Proposition::LessOrEqual(literal(2), literal(2)),
            ])
        );
        let unequal = Proposition::LessThan(field(0), field(0));
        assert_eq!(
            substitute_sufficient_clause(&unequal, &mut Alternatives).unwrap(),
            Proposition::Conjunction(vec![
                Proposition::LessThan(literal(1), literal(1)),
                Proposition::LessThan(literal(2), literal(2)),
            ])
        );
        let related_cells = Proposition::Disjunction(vec![
            Proposition::Equal(field(0), literal(1)),
            Proposition::Equal(field(1), literal(2)),
        ]);
        assert!(!holds(
            &substitute_sufficient_clause(&related_cells, &mut Alternatives).unwrap()
        ));
        let equality = Proposition::Equal(field(0), field(1));
        assert!(substitute_sufficient_clause(&equality, &mut Alternatives).is_err());
    }
    fn holds(goal: &Proposition) -> bool {
        let integer = |term: &ScalarTerm| match term {
            ScalarTerm::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } => *value,
            other => panic!("expected a substituted literal: {other:?}"),
        };
        match goal {
            Proposition::Truth => true,
            Proposition::Falsehood => false,
            Proposition::Conjunction(parts) => parts.iter().all(holds),
            Proposition::Disjunction(parts) => parts.iter().any(holds),
            Proposition::Implication {
                premise,
                conclusion,
            } => !holds(premise) || holds(conclusion),
            Proposition::Equal(left, right) => integer(left) == integer(right),
            Proposition::LessThan(left, right) => integer(left) < integer(right),
            Proposition::LessOrEqual(left, right) => integer(left) <= integer(right),
            other => panic!("expected a closed scalar condition: {other:?}"),
        }
    }

    #[test]
    fn sufficient_disjunctions_preserve_whole_goals_and_uniform_branches() {
        let one_observation = Proposition::Disjunction(vec![
            Proposition::Equal(field(0), literal(1)),
            Proposition::Equal(field(0), literal(2)),
        ]);
        assert!(holds(
            &substitute_sufficient_clause(&one_observation, &mut Alternatives).unwrap()
        ));
        let uniform_branch = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(field(0), literal(2)),
                Proposition::LessOrEqual(field(1), literal(2)),
            ]),
            Proposition::Equal(field(0), literal(0)),
        ]);
        assert!(holds(
            &substitute_sufficient_clause(&uniform_branch, &mut Alternatives).unwrap()
        ));
        let mixed = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(field(0), literal(1)),
                Proposition::Equal(field(1), literal(1)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(field(0), literal(2)),
                Proposition::Equal(field(1), literal(2)),
            ]),
        ]);
        assert!(
            !holds(&substitute_sufficient_clause(&mixed, &mut Alternatives).unwrap()),
            "different alternatives cannot each choose a favorable branch"
        );
    }
    #[test]
    fn sufficient_implications_weaken_the_premise_and_keep_correlated_cases() {
        let vacuous = Proposition::Implication {
            premise: Box::new(Proposition::Equal(field(0), literal(0))),
            conclusion: Box::new(Proposition::Equal(field(1), literal(0))),
        };
        assert!(holds(
            &substitute_sufficient_clause(&vacuous, &mut Alternatives).unwrap()
        ));
        let correlated = Proposition::Implication {
            premise: Box::new(Proposition::Equal(field(0), literal(1))),
            conclusion: Box::new(Proposition::Equal(field(0), literal(1))),
        };
        assert!(holds(
            &substitute_sufficient_clause(&correlated, &mut Alternatives).unwrap()
        ));
        let unrelated = Proposition::Implication {
            premise: Box::new(Proposition::Equal(field(0), literal(1))),
            conclusion: Box::new(Proposition::Equal(field(1), literal(1))),
        };
        assert!(
            !holds(&substitute_sufficient_clause(&unrelated, &mut Alternatives).unwrap()),
            "strengthening the premise would hide the case where only it is true"
        );
    }

    #[test]
    fn substitute_callback_ensures_preserves_borrowed_structural_observations() {
        use semantic_vocabulary::{
            ByteSequencePredicate, IntegerSign, IntegerType, StructuralCaseSubject,
            StructuralFieldId,
        };
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let place1 = PlaceId::new(1).unwrap();
        let place2 = PlaceId::new(2).unwrap();
        let field_left = CanonicalStructuralPathSegment::Field(StructuralFieldId::new(1).unwrap());
        let field_first = CanonicalStructuralPathSegment::Field(StructuralFieldId::new(2).unwrap());
        let case_some = StructuralCaseId::new(1).unwrap();
        let result_formal =
            ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u64_ty));
        let result_actual =
            ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(u64_ty));

        let clauses = vec![
            Proposition::Equal(
                result_formal.clone(),
                ScalarTerm::ViewExtent {
                    root: place1,
                    path: Vec::new(),
                    scalar_type: u64_ty,
                },
            ),
            Proposition::Equal(
                ScalarTerm::ByteSequencePredicate {
                    predicate: ByteSequencePredicate::AsciiOnly,
                    root: place1,
                    path: Vec::new(),
                },
                ScalarTerm::Boolean(true),
            ),
            Proposition::StructuralCaseMembership {
                subject: StructuralCaseSubject::new(place1, vec![field_first]),
                case: case_some,
            },
            Proposition::Equal(
                result_formal,
                ScalarTerm::StructuralRead {
                    version: ContentPlaceVersion::Current,
                    root: place1,
                    path: vec![ScalarReadProjection::Static(field_first)],
                    scalar_type: ScalarType::Integer(u64_ty),
                },
            ),
        ];

        let actual_place = StructuralCaseSubject::new(place2, vec![field_left]);
        let substituted = substitute_callback_ensures(
            &clauses,
            std::slice::from_ref(&result_actual),
            &[actual_place.into()],
        )
        .unwrap();

        assert_eq!(
            substituted,
            vec![
                Proposition::Equal(
                    result_actual.clone(),
                    ScalarTerm::ViewExtent {
                        root: place2,
                        path: vec![field_left],
                        scalar_type: u64_ty,
                    },
                ),
                Proposition::Equal(
                    ScalarTerm::ByteSequencePredicate {
                        predicate: ByteSequencePredicate::AsciiOnly,
                        root: place2,
                        path: vec![field_left],
                    },
                    ScalarTerm::Boolean(true),
                ),
                Proposition::StructuralCaseMembership {
                    subject: StructuralCaseSubject::new(place2, vec![field_left, field_first]),
                    case: case_some,
                },
                Proposition::Equal(
                    result_actual,
                    ScalarTerm::StructuralRead {
                        version: ContentPlaceVersion::Current,
                        root: place2,
                        path: vec![
                            ScalarReadProjection::Static(field_left),
                            ScalarReadProjection::Static(field_first),
                        ],
                        scalar_type: ScalarType::Integer(u64_ty),
                    },
                ),
            ]
        );
    }
}
