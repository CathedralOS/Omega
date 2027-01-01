// Support for `reuse`: unit tests for rigid type binding, width substitution,
// and IEEE/float-meaning/integer-float proof evidence transport.

use super::*;

#[cfg(test)]
mod type_argument_tests {
    use super::*;

    #[test]
    fn a_type_parameter_keeps_one_type_across_scalar_and_storage_uses() {
        let mut instance = Instantiation {
            owner: MachineId::new(1).unwrap(),
            types: Vec::new(),
            authored: 0,
            bound: Vec::new(),
        };
        let parameter = RigidType(0);
        let storage = |id| Some(StructuralTypeId::new(id).unwrap());
        let boolean = |storage| TypeArgument::Scalar {
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            storage,
        };
        assert!(instance.bind_type(parameter, boolean(None)));
        assert!(instance.bind_type(parameter, boolean(storage(1))));
        assert!(instance.bind_type(parameter, boolean(storage(1))));
        assert!(!instance.bind_type(parameter, boolean(storage(2))));
        assert!(!instance.bind_type(parameter, TypeArgument::Structural(storage(1).unwrap())));
    }
}

#[cfg(test)]
mod width_transport_tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, WidthParameter};
    use terminal_check_tables::values::{ValueOrigin, ValueRow};

    fn instance() -> Instantiation {
        Instantiation {
            owner: MachineId::new(7).unwrap(),
            types: Vec::new(),
            authored: 1,
            bound: vec![Some(
                ScalarTerm::integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    IntegerValue::Unsigned(8),
                )
                .unwrap(),
            )],
        }
    }

    fn width(owner: u64) -> ScalarType {
        ScalarType::Integer(IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(owner).unwrap(),
                value: ValueId::new(2).unwrap(),
            },
        ))
    }

    #[test]
    fn a_width_argument_substitutes_only_its_own_machine_carriers() {
        let applied = instance();
        let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        assert_eq!(applied.scalar_type(width(7)), Some(byte));
        assert_eq!(applied.scalar_type(width(8)), None);
        let mut zero = instance();
        zero.bound[0] = Some(
            ScalarTerm::integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                IntegerValue::Unsigned(0),
            )
            .unwrap(),
        );
        assert_eq!(zero.scalar_type(width(7)), None);
    }

    #[test]
    fn a_carried_clause_changes_value_ids_and_integer_width_together() {
        let instance = instance();
        let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let mut tables = MachineTables::default();
        tables.values.push(ValueRow {
            scalar_type: byte,
            origin: ValueOrigin::MachineParameter { position: 0 },
            rigid: None,
        });
        tables.values.push(ValueRow {
            scalar_type: byte,
            origin: ValueOrigin::MachineResult,
            rigid: None,
        });
        let transport = Transport {
            scalar_type: &|scalar| instance.scalar_type(scalar),
            value: &|value, scalar| instance.moved_as(&tables, value, scalar),
            assumption: &|index, _| Ok(Cited::Index(index)),
            axiom: &Ok,
        };
        let generic = Proposition::Equal(
            ScalarTerm::value(ValueId::new(3).unwrap(), width(7)),
            ScalarTerm::value(ValueId::new(1).unwrap(), width(7)),
        );
        let expected = Proposition::Equal(
            ScalarTerm::value(ValueId::new(2).unwrap(), byte),
            ScalarTerm::value(ValueId::new(1).unwrap(), byte),
        );
        assert_eq!(transport.proposition(&generic), Some(expected.clone()));
        expected.validate().unwrap();
        assert!(
            transport
                .term(&ScalarTerm::value(ValueId::new(1).unwrap(), width(8)))
                .is_none()
        );
    }

    #[test]
    fn one_width_binder_cannot_be_two_specialization_arguments() {
        let mut instance = instance();
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        assert!(instance.bind(
            ValueId::new(2).unwrap(),
            ScalarTerm::integer(u64_type, IntegerValue::Unsigned(8)).unwrap()
        ));
        assert!(!instance.bind(
            ValueId::new(2).unwrap(),
            ScalarTerm::integer(u64_type, IntegerValue::Unsigned(32)).unwrap()
        ));
        assert!(!instance.bind(
            ValueId::new(1).unwrap(),
            ScalarTerm::integer(u64_type, IntegerValue::Unsigned(8)).unwrap()
        ));
    }
}

#[cfg(test)]
mod ieee_transport_tests {
    use super::*;
    use semantic_vocabulary::{
        IeeeFloatComparisonKind as Kind, IeeeFloatFormat as Format, IeeeFloatValue,
    };

    #[test]
    fn carried_ieee_proof_evidence_rename_actuals_without_changing_format_or_bits() {
        for (format, literals) in [
            (
                Format::Binary32,
                [
                    IeeeFloatValue::Binary32(0x8000_0000),
                    IeeeFloatValue::Binary32(0x7fc0_0042),
                ],
            ),
            (
                Format::Binary64,
                [
                    IeeeFloatValue::Binary64(0x8000_0000_0000_0000),
                    IeeeFloatValue::Binary64(0x7ff8_0000_0000_0042),
                ],
            ),
        ] {
            let scalar = ScalarType::IeeeFloat(format);
            let transport = Transport {
                scalar_type: &Some,
                value: &|id, _| ValueId::new(3 - id.get()).map(Moved::Value),
                assumption: &|index, _| Ok(Cited::Index(index)),
                axiom: &Ok,
            };
            let [a, b] = [1, 2].map(|id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar));
            for kind in [
                Kind::Equal,
                Kind::NotEqual,
                Kind::LessThan,
                Kind::LessOrEqual,
                Kind::NotLessThan,
                Kind::NotLessOrEqual,
            ] {
                let original = Proposition::ScalarIeeeFloatComparison {
                    kind,
                    format,
                    left: a.clone(),
                    right: b.clone(),
                };
                let (left, right) = if kind.is_symmetric() {
                    (a.clone(), b.clone())
                } else {
                    (b.clone(), a.clone())
                };
                let expected = Proposition::ScalarIeeeFloatComparison {
                    kind,
                    format,
                    left,
                    right,
                };
                assert_eq!(transport.proposition(&original), Some(expected));
            }
            for bits in literals {
                let term = ScalarTerm::IeeeFloatLiteral(bits);
                assert_eq!(transport.term(&term), Some(term));
            }
            let ordered = Proposition::ScalarIeeeFloatComparison {
                kind: Kind::LessOrEqual,
                format,
                left: a,
                right: b,
            };
            let proof = ProofNode {
                conclusion: ordered.clone(),
                rule: ProofRule::IeeeFloatOrderChain(vec![std::sync::Arc::new(ProofNode {
                    conclusion: ordered,
                    rule: ProofRule::Assumption { index: 0 },
                })]),
            };
            let moved = transport.proof_evidence(&proof).unwrap();
            let ProofRule::IeeeFloatOrderChain(children) = &moved.rule else {
                panic!("chain was lost")
            };
            let context = PropositionContext::from_value_types(
                (1..=2).map(|id| (ValueId::new(id).unwrap(), scalar)),
            )
            .unwrap();
            proof_admission::accept_proof_evidence(
                &context,
                &moved.conclusion,
                &[children[0].conclusion.clone()],
                &[],
                &moved,
            )
            .unwrap();
            let changed_format = transport.with_scalar_type(&|_| {
                Some(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))
            });
            assert!(changed_format.proof_evidence(&proof).is_err());
        }
    }
}

#[cfg(test)]
mod meaning_unification_tests {
    use super::*;
    use numerics::float_semantics::{
        FloatSemanticOperation,
        FloatSemanticValueKind::{Format, Meaning},
    };
    use semantic_vocabulary::{ClauseIdentity, IeeeFloatFormat};
    use terminal_check_tables::values::{ValueOrigin, ValueRow};

    #[test]
    fn float_meaning_template_pairing_checks_the_whole_catalog_equation() {
        let scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
        let mut tables = MachineTables::default();
        for position in 0..3 {
            tables.values.push(ValueRow {
                scalar_type: scalar,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            });
        }
        let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
        let equation = |name| {
            let operation = FloatSemanticOperation::from_source_identity(
                "FloatSemantics",
                name,
                &[Format, Meaning, Meaning],
                Meaning,
            )
            .unwrap();
            Proposition::DeclarationIdentity(
                ClauseIdentity::float_result_equation(
                    value(3),
                    operation.contract_identity(),
                    IeeeFloatFormat::Binary32,
                    [value(1), value(2)],
                )
                .unwrap(),
            )
        };
        let subtract = equation("subtract");
        let mut instance = Instantiation {
            owner: MachineId::new(7).unwrap(),
            types: Vec::new(),
            authored: 3,
            bound: Vec::new(),
        };
        assert!(instance.unify(&tables, &subtract, &subtract));
        assert!(
            !instance.unify(&tables, &subtract, &equation("divide")),
            "matching source values cannot replace the operation's full contract"
        );
    }

    #[test]
    fn integer_conversion_reuse_keeps_both_proof_forms_and_graph_sources() {
        use semantic_vocabulary::{
            IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType,
        };
        let scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let source = ScalarTerm::value(ValueId::new(1).unwrap(), scalar);
        let target = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let goal = Proposition::IeeeFloatIntegerExact {
            source: source.clone(),
            target,
        };
        let literal = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x4045_0000_0000_0000));
        let (left, right) = if source < literal {
            (source.clone(), literal.clone())
        } else {
            (literal.clone(), source.clone())
        };
        let equation = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::Equal,
            format: IeeeFloatFormat::Binary64,
            left,
            right,
        };
        let context =
            PropositionContext::from_value_types([(ValueId::new(1).unwrap(), scalar)]).unwrap();
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::FloatIntegerConversion {
                premise: std::sync::Arc::new(ProofNode {
                    conclusion: equation.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                computed: Some(std::sync::Arc::new(ProofNode {
                    conclusion: proof_admission::float_integer_conversion_substitution(
                        &context, &goal, &equation,
                    )
                    .unwrap(),
                    rule: ProofRule::Primitive(
                        terminal_psi::PrimitiveJudgment::ClosedFloatIntegerRelation,
                    ),
                })),
            },
        };
        let transport = Transport {
            scalar_type: &Some,
            value: &|id, _| ValueId::new(id.get() + 10).map(Moved::Value),
            assumption: &|index, _| Ok(Cited::Index(index + 1)),
            axiom: &Ok,
        };
        let moved = transport.proof_evidence(&proof).unwrap();
        let ProofRule::FloatIntegerConversion { premise, computed } = &moved.rule else {
            unreachable!()
        };
        assert!(computed.is_some());
        let context =
            PropositionContext::from_value_types([(ValueId::new(11).unwrap(), scalar)]).unwrap();
        proof_admission::accept_proof_evidence(
            &context,
            &moved.conclusion,
            &[Proposition::Truth, premise.conclusion.clone()],
            &[],
            &moved,
        )
        .unwrap();
        let precondition = semantic_vocabulary::float_integer_preconditions(
            source.clone(),
            numerics::integer_carrier::FixedInteger::signed(32),
        )
        .unwrap()
        .remove(1);
        let proof = ProofNode {
            conclusion: precondition,
            rule: ProofRule::FloatIntegerConversion {
                premise: std::sync::Arc::new(ProofNode {
                    conclusion: goal,
                    rule: ProofRule::Assumption { index: 0 },
                }),
                computed: None,
            },
        };
        let moved = transport.proof_evidence(&proof).unwrap();
        let ProofRule::FloatIntegerConversion { premise, computed } = &moved.rule else {
            unreachable!()
        };
        assert!(computed.is_none());
        proof_admission::accept_proof_evidence(
            &context,
            &moved.conclusion,
            &[Proposition::Truth, premise.conclusion.clone()],
            &[],
            &moved,
        )
        .unwrap();
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "to_i32",
            &[Meaning],
            numerics::float_semantics::FloatSemanticValueKind::Integer(
                numerics::integer_carrier::FixedInteger::signed(32),
            ),
        )
        .unwrap();
        let graph = Proposition::FloatIntegerConversion(Box::new(
            semantic_vocabulary::FloatIntegerConversion::new(
                source,
                ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(target)),
                operation.contract_identity(),
            )
            .unwrap(),
        ));
        let mapped = transport.proposition(&graph).unwrap();
        let Proposition::FloatIntegerConversion(mapped) = &mapped else {
            unreachable!()
        };
        assert_eq!(
            mapped.source,
            ScalarTerm::value(ValueId::new(11).unwrap(), scalar)
        );
        assert_eq!(
            mapped.result,
            ScalarTerm::value(ValueId::new(12).unwrap(), ScalarType::Integer(target))
        );
        assert_eq!(mapped.operation, operation.contract_identity());
        let wrong = transport.with_scalar_type(&|_| {
            Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ))
        });
        assert!(wrong.proof_evidence(&proof).is_err());
    }

    #[test]
    fn carried_float_meaning_proof_evidence_remap_the_live_equation_and_actuals() {
        use semantic_vocabulary::{
            ClauseIdentity, IeeeFloatFormat as IeeeFormat, PropositionContext,
        };
        let scalar = |raw, format| {
            ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::IeeeFloat(format))
        };
        let source = scalar(1, IeeeFormat::Binary32);
        let wide = scalar(2, IeeeFormat::Binary64);
        let convert = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "convert",
            &[Format, Meaning],
            Meaning,
        )
        .unwrap();
        let equation = Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                wide.clone(),
                convert.contract_identity(),
                IeeeFormat::Binary64,
                [source.clone()],
            )
            .unwrap(),
        );
        let Proposition::DeclarationIdentity(clause) = &equation else {
            unreachable!()
        };
        assert!(clause.float_sources().any(|term| *term == source));
        let goal = Proposition::DeclarationIdentity(
            ClauseIdentity::float_conversion_roundtrip(wide, IeeeFormat::Binary32).unwrap(),
        );
        let proof = ProofNode {
            conclusion: goal,
            rule: ProofRule::FloatMeaningNormalization(vec![std::sync::Arc::new(ProofNode {
                conclusion: equation,
                rule: ProofRule::Assumption { index: 0 },
            })]),
        };
        let transport = Transport {
            scalar_type: &Some,
            value: &|id, _| ValueId::new(id.get() + 10).map(Moved::Value),
            assumption: &|index, _| Ok(Cited::Index(index + 1)),
            axiom: &Ok,
        };
        let moved = transport.proof_evidence(&proof).unwrap();
        let ProofRule::FloatMeaningNormalization(children) = &moved.rule else {
            panic!("meaning rule was lost")
        };
        assert_eq!(children.len(), 1);
        let context = PropositionContext::from_value_types([
            (
                ValueId::new(11).unwrap(),
                ScalarType::IeeeFloat(IeeeFormat::Binary32),
            ),
            (
                ValueId::new(12).unwrap(),
                ScalarType::IeeeFloat(IeeeFormat::Binary64),
            ),
        ])
        .unwrap();
        proof_admission::accept_proof_evidence(
            &context,
            &moved.conclusion,
            &[Proposition::Truth, children[0].conclusion.clone()],
            &[],
            &moved,
        )
        .unwrap();
        let changed_format = transport.with_scalar_type(&|_| {
            Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ))
        });
        assert!(changed_format.proof_evidence(&proof).is_err());
    }
}

#[cfg(test)]
mod integer_float_reuse_tests {
    use super::*;
    #[test]
    fn integer_float_exact_reuse_keeps_the_actual_source_and_target() {
        use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerType};
        let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let goal = Proposition::IntegerIeeeFloatExact {
            source: ScalarTerm::value(ValueId::new(1).unwrap(), scalar),
            target: IeeeFloatFormat::Binary64,
        };
        let proof = ProofNode {
            conclusion: goal,
            rule: ProofRule::IntegerFloatExact,
        };
        let transport = Transport {
            scalar_type: &Some,
            value: &|id, _| ValueId::new(id.get() + 10).map(Moved::Value),
            assumption: &|index, _| Ok(Cited::Index(index)),
            axiom: &Ok,
        };
        let moved = transport.proof_evidence(&proof).unwrap();
        assert_eq!(
            moved.conclusion,
            Proposition::IntegerIeeeFloatExact {
                source: ScalarTerm::value(ValueId::new(11).unwrap(), scalar),
                target: IeeeFloatFormat::Binary64,
            }
        );
        let context =
            PropositionContext::from_value_types([(ValueId::new(11).unwrap(), scalar)]).unwrap();
        proof_admission::accept_proof_evidence(&context, &moved.conclusion, &[], &[], &moved)
            .unwrap();
        let mut wrong = moved;
        let Proposition::IntegerIeeeFloatExact { target, .. } = &mut wrong.conclusion else {
            unreachable!()
        };
        *target = IeeeFloatFormat::Binary32;
        assert!(
            proof_admission::accept_proof_evidence(&context, &wrong.conclusion, &[], &[], &wrong)
                .is_err()
        );
    }
}
