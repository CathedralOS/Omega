    use crate::AcceptedProofRule;
    use crate::bounded_denotation::denote_bounded_proof_evidence;
    use mathematical_kernel::proof_evidence_assumption_closure;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use terminal_psi::{IntegerAffineWitness, ProofNode, ProofRule};

    #[test]
    fn quotient_and_remainder_dividend_bounds_derive_without_rule_axioms() {
        let i16_ty = IntegerType::new(IntegerSign::Signed, 16).unwrap();
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let r_id = ValueId::new(3).unwrap();
        let a = ScalarTerm::value(a_id, ScalarType::Integer(i16_ty));
        let b = ScalarTerm::value(b_id, ScalarType::Integer(i16_ty));
        let r = ScalarTerm::value(r_id, ScalarType::Integer(i16_ty));
        let lit = |v: i128| ScalarTerm::integer(i16_ty, IntegerValue::Signed(v)).unwrap();
        let ctx = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(i16_ty)),
            (b_id, ScalarType::Integer(i16_ty)),
            (r_id, ScalarType::Integer(i16_ty)),
        ])
        .unwrap();

        let quot_def = Proposition::Equal(
            r.clone(),
            ScalarTerm::ExactIntegerDivide {
                scalar_type: i16_ty,
                left: Box::new(a.clone()),
                right: Box::new(b.clone()),
            },
        );
        let witness = IntegerAffineWitness {
            root: a.clone(),
            target: r.clone(),
            definition_axioms: vec![0],
            literal_axioms: vec![None],
        };

        // 1. Quotient <= dividend (with L = 2 >= 0 and 0 < b): only {a, b, r, quot_def} in closure.
        let p_le = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(lit(2), a.clone()),
            Proposition::LessThan(lit(0), b.clone()),
        ]);
        let g_le = Proposition::LessOrEqual(r.clone(), a.clone());
        let proof_le = ProofNode {
            conclusion: g_le.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: p_le.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: witness.clone(),
            },
        };
        let d_le = denote_bounded_proof_evidence(
            &ctx,
            &g_le,
            std::slice::from_ref(&p_le),
            std::slice::from_ref(&quot_def),
            &proof_le,
        )
        .expect("non-strict quotient bound derives cleanly");
        assert!(
            d_le.rules
                .contains(&AcceptedProofRule::IntegerQuotientAtMostDividend)
        );
        assert_eq!(
            proof_evidence_assumption_closure(&d_le.arena, &d_le.proof_evidence).len(),
            3,
            "only a, b, and r may appear as signature assumptions"
        );

        // 2. Quotient < dividend (0 < a and 1 < b): zero rule_instance or law axioms.
        let p_lt = Proposition::Conjunction(vec![
            Proposition::LessThan(lit(0), a.clone()),
            Proposition::LessThan(lit(1), b.clone()),
        ]);
        let g_lt = Proposition::LessThan(r.clone(), a.clone());
        let proof_lt = ProofNode {
            conclusion: g_lt.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: p_lt.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: witness.clone(),
            },
        };
        let d_lt = denote_bounded_proof_evidence(
            &ctx,
            &g_lt,
            std::slice::from_ref(&p_lt),
            std::slice::from_ref(&quot_def),
            &proof_lt,
        )
        .expect("strict quotient bound derives cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&d_lt.arena, &d_lt.proof_evidence).len(),
            3
        );

        // 3. Negative twin: strict quotient decrease must fail when divisor is only > 0.
        let bad_lt = ProofNode {
            conclusion: g_lt.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: p_le.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: witness.clone(),
            },
        };
        assert!(
            denote_bounded_proof_evidence(
                &ctx,
                &g_lt,
                std::slice::from_ref(&p_le),
                std::slice::from_ref(&quot_def),
                &bad_lt,
            )
            .is_err()
        );

        // 4. Remainder within dividend (both upper clamping negative U -> 0 and lower clamping positive L -> 0).
        let rem_def = Proposition::Equal(
            r.clone(),
            ScalarTerm::ExactIntegerRemainder {
                scalar_type: i16_ty,
                left: Box::new(a.clone()),
                right: Box::new(b.clone()),
            },
        );
        for (div_bound, goal) in [
            (
                Proposition::LessOrEqual(a.clone(), lit(-5)),
                Proposition::LessOrEqual(r.clone(), lit(0)),
            ),
            (
                Proposition::LessOrEqual(lit(5), a.clone()),
                Proposition::LessOrEqual(lit(0), r.clone()),
            ),
            (
                Proposition::LessOrEqual(lit(-9), a.clone()),
                Proposition::LessOrEqual(lit(-9), r.clone()),
            ),
        ] {
            let p_rem = Proposition::Conjunction(vec![
                div_bound,
                Proposition::LessThan(b.clone(), lit(-1)),
            ]);
            let proof_rem = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: p_rem.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: witness.clone(),
                },
            };
            let d_rem = denote_bounded_proof_evidence(
                &ctx,
                &goal,
                std::slice::from_ref(&p_rem),
                std::slice::from_ref(&rem_def),
                &proof_rem,
            )
            .expect("remainder dividend bound derives cleanly");
            assert!(
                d_rem
                    .rules
                    .contains(&AcceptedProofRule::IntegerRemainderWithinDividend)
            );
            assert_eq!(
                proof_evidence_assumption_closure(&d_rem.arena, &d_rem.proof_evidence).len(),
                3
            );
        }
    }

    #[test]
    fn correlated_add_arbitrary_and_open_endpoints_derive_without_rule_axioms() {
        use crate::bounded_denotation::verify_bounded_proof_evidence;
        use mathematical_kernel::Budget;
        use semantic_vocabulary::IntegerMathTerm;

        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let pos_id = ValueId::new(1).unwrap();
        let start_id = ValueId::new(2).unwrap();
        let cap_id = ValueId::new(3).unwrap();
        let rem_id = ValueId::new(4).unwrap();
        let pos = ScalarTerm::value(pos_id, ScalarType::Integer(u64_ty));
        let start = ScalarTerm::value(start_id, ScalarType::Integer(u64_ty));
        let cap = ScalarTerm::value(cap_id, ScalarType::Integer(u64_ty));
        let rem = ScalarTerm::value(rem_id, ScalarType::Integer(u64_ty));
        let ulit = |v: u128| ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(v)).unwrap();
        let ctx = PropositionContext::from_value_types([
            (pos_id, ScalarType::Integer(u64_ty)),
            (start_id, ScalarType::Integer(u64_ty)),
            (cap_id, ScalarType::Integer(u64_ty)),
            (rem_id, ScalarType::Integer(u64_ty)),
        ])
        .unwrap();

        let add_target = ScalarTerm::ExactIntegerAdd {
            scalar_type: u64_ty,
            left: Box::new(pos.clone()),
            right: Box::new(start.clone()),
        };
        let math_add = IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::MathValue {
                source_type: u64_ty,
                value: pos_id,
            }),
            Box::new(IntegerMathTerm::MathValue {
                source_type: u64_ty,
                value: start_id,
            }),
        );

        // 1. Non-carrier literal endpoint (`8184`, as in windows_filesystem_reparse_data.omg):
        //    `pos <= rem` with `rem == 8184 - start` proves `pos + start <= 8184`.
        let sub_8184 = ScalarTerm::ExactIntegerSubtract {
            scalar_type: u64_ty,
            left: Box::new(ulit(8184)),
            right: Box::new(start.clone()),
        };
        let def_rem = Proposition::Equal(rem.clone(), sub_8184);
        let prem_upper = Proposition::LessOrEqual(pos.clone(), rem.clone());
        let goal_8184 = Proposition::IntegerMathLessOrEqual(
            math_add.clone(),
            IntegerMathTerm::literal(IntegerValue::Unsigned(8184)),
        );
        let checked = verify_bounded_proof_evidence(
            &ctx,
            &goal_8184,
            std::slice::from_ref(&prem_upper),
            std::slice::from_ref(&def_rem),
            &ProofNode {
                conclusion: goal_8184.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_upper.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: rem.clone(),
                        target: add_target.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("correlated add with non-carrier literal endpoint 8184 derives cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence).len(),
            3
        );

        // 2. Open variable endpoint (`cap`): `pos <= rem` with `rem == cap - start`
        //    proves `pos + start <= cap` (and lower orientation `cap <= pos + start`).
        let sub_cap = ScalarTerm::ExactIntegerSubtract {
            scalar_type: u64_ty,
            left: Box::new(cap.clone()),
            right: Box::new(start.clone()),
        };
        let def_cap_rem = Proposition::Equal(rem.clone(), sub_cap);
        let goal_cap = Proposition::IntegerMathLessOrEqual(
            math_add.clone(),
            IntegerMathTerm::MathValue {
                source_type: u64_ty,
                value: cap_id,
            },
        );
        verify_bounded_proof_evidence(
            &ctx,
            &goal_cap,
            std::slice::from_ref(&prem_upper),
            std::slice::from_ref(&def_cap_rem),
            &ProofNode {
                conclusion: goal_cap.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_upper.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: rem.clone(),
                        target: add_target.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("correlated add with open variable endpoint derives cleanly");

        // 3. Landed non-carrier variable endpoint: `cap == 8184`, `rem == cap - start`, `pos <= rem`
        //    proves `pos + start <= 8184`.
        let eq_cap_8184 = Proposition::Equal(cap, ulit(8184));
        let axioms = vec![eq_cap_8184, def_cap_rem];
        verify_bounded_proof_evidence(
            &ctx,
            &goal_8184,
            std::slice::from_ref(&prem_upper),
            &axioms,
            &ProofNode {
                conclusion: goal_8184.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_upper.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: rem.clone(),
                        target: add_target.clone(),
                        definition_axioms: vec![1],
                        literal_axioms: vec![Some(0)],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("correlated add with landed non-carrier endpoint derives cleanly");

        // Negative twin: `pos <= 8184 - start` cannot prove `pos + start <= 8183`.
        let bad_goal = Proposition::IntegerMathLessOrEqual(
            math_add,
            IntegerMathTerm::literal(IntegerValue::Unsigned(8183)),
        );
        assert!(
            verify_bounded_proof_evidence(
                &ctx,
                &bad_goal,
                std::slice::from_ref(&prem_upper),
                std::slice::from_ref(&def_rem),
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem_upper.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: rem,
                            target: add_target,
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn correlated_and_direct_remainder_bounds_derive_without_rule_axioms() {
        use crate::bounded_denotation::verify_bounded_proof_evidence;
        use mathematical_kernel::Budget;

        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let r_id = ValueId::new(3).unwrap();

        // 1. CorrelatedUnsignedRemainder: direct `a % b < b` from `0 < b` and defined `r = a % b` from `1 <= b`.
        let au = ScalarTerm::value(a_id, ScalarType::Integer(u32_ty));
        let bu = ScalarTerm::value(b_id, ScalarType::Integer(u32_ty));
        let ru = ScalarTerm::value(r_id, ScalarType::Integer(u32_ty));
        let ulit = |v: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(v)).unwrap();
        let uctx = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(u32_ty)),
            (b_id, ScalarType::Integer(u32_ty)),
            (r_id, ScalarType::Integer(u32_ty)),
        ])
        .unwrap();
        let urem = ScalarTerm::ExactIntegerRemainder {
            scalar_type: u32_ty,
            left: Box::new(au.clone()),
            right: Box::new(bu.clone()),
        };
        let p_pos = Proposition::LessThan(ulit(0), bu.clone());
        let g_direct = Proposition::LessThan(urem.clone(), bu.clone());
        let d_direct = verify_bounded_proof_evidence(
            &uctx,
            &g_direct,
            std::slice::from_ref(&p_pos),
            &[],
            &ProofNode {
                conclusion: g_direct.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: p_pos.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: bu.clone(),
                        target: urem.clone(),
                        definition_axioms: vec![],
                        literal_axioms: vec![],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("direct unsigned correlated remainder derives cleanly");
        assert!(
            d_direct
                .rules
                .contains(&AcceptedProofRule::IntegerAffineBound)
        );
        assert_eq!(
            proof_evidence_assumption_closure(&d_direct.arena, &d_direct.proof_evidence).len(),
            2
        );

        let udef = Proposition::Equal(ru.clone(), urem);
        let p_ge1 = Proposition::LessOrEqual(ulit(1), bu.clone());
        let g_def = Proposition::LessThan(ru.clone(), bu.clone());
        let d_def = verify_bounded_proof_evidence(
            &uctx,
            &g_def,
            std::slice::from_ref(&p_ge1),
            std::slice::from_ref(&udef),
            &ProofNode {
                conclusion: g_def.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: p_ge1.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: bu.clone(),
                        target: ru.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("defined unsigned correlated remainder derives cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&d_def.arena, &d_def.proof_evidence).len(),
            3
        );

        // 2. CorrelatedSignedRemainder: `r = a % b`, `0 <= a && 1 <= b` => `r < b`.
        let ai = ScalarTerm::value(a_id, ScalarType::Integer(i32_ty));
        let bi = ScalarTerm::value(b_id, ScalarType::Integer(i32_ty));
        let ri = ScalarTerm::value(r_id, ScalarType::Integer(i32_ty));
        let ilit = |v: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(v)).unwrap();
        let ictx = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(i32_ty)),
            (b_id, ScalarType::Integer(i32_ty)),
            (r_id, ScalarType::Integer(i32_ty)),
        ])
        .unwrap();
        let irem = ScalarTerm::ExactIntegerRemainder {
            scalar_type: i32_ty,
            left: Box::new(ai.clone()),
            right: Box::new(bi.clone()),
        };
        let idef = Proposition::Equal(ri.clone(), irem.clone());
        let p_signed = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(ilit(0), ai.clone()),
            Proposition::LessOrEqual(ilit(1), bi.clone()),
        ]);
        let g_signed = Proposition::LessThan(ri.clone(), bi.clone());
        let d_signed = verify_bounded_proof_evidence(
            &ictx,
            &g_signed,
            std::slice::from_ref(&p_signed),
            std::slice::from_ref(&idef),
            &ProofNode {
                conclusion: g_signed.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: p_signed.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: bi.clone(),
                        target: ri,
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("signed correlated remainder derives cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&d_signed.arena, &d_signed.proof_evidence).len(),
            3
        );

        // 3. DirectDivision (ExactIntegerRemainder): all 6 positive/negative divisor corners + negative twin.
        for (a_lo, a_hi, b_lo, b_hi, lower, expected) in [
            (0i128, 100, 3, 7, true, 0i128),
            (-4, 100, 3, 7, true, -4),
            (-20, 100, 3, 7, true, -6),
            (-20, 100, 1, 1, true, 0),
            (-20, 0, 3, 7, false, 0),
            (-20, 4, 3, 7, false, 4),
            (-20, 100, 3, 7, false, 6),
            (-20, 100, -7, -3, true, -6),
            (-20, 100, -7, -3, false, 6),
        ] {
            let p_a_lo = Proposition::LessOrEqual(ilit(a_lo), ai.clone());
            let p_a_hi = Proposition::LessOrEqual(ai.clone(), ilit(a_hi));
            let p_b_lo = Proposition::LessOrEqual(ilit(b_lo), bi.clone());
            let p_b_hi = Proposition::LessOrEqual(bi.clone(), ilit(b_hi));
            let parts = if lower {
                vec![p_a_lo, p_a_hi, p_b_lo, p_b_hi]
            } else {
                vec![p_a_hi, p_a_lo, p_b_hi, p_b_lo]
            };
            let prem = Proposition::Conjunction(parts);
            let goal = if lower {
                Proposition::LessOrEqual(ilit(expected), irem.clone())
            } else {
                Proposition::LessOrEqual(irem.clone(), ilit(expected))
            };
            let d = verify_bounded_proof_evidence(
                &ictx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ai.clone(),
                            target: irem.clone(),
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|e| {
                panic!("direct remainder ({a_lo}..={a_hi}) % ({b_lo}..={b_hi}) lower={lower} failed: {e:?}")
            });
            assert_eq!(
                proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
                2,
                "only a and b appear in the assumption closure"
            );
        }

        // Negative twin: tighter than `right_hi - 1` (`a % b <= 5` for `b in 3..=7`) is refused.
        let bad_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(ai.clone(), ilit(100)),
            Proposition::LessOrEqual(ilit(-20), ai.clone()),
            Proposition::LessOrEqual(bi.clone(), ilit(7)),
            Proposition::LessOrEqual(ilit(3), bi),
        ]);
        let bad_goal = Proposition::LessOrEqual(irem.clone(), ilit(5));
        assert!(
            verify_bounded_proof_evidence(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                &[],
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ai,
                            target: irem,
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn direct_multiply_and_quotient_bounds_derive_without_rule_axioms() {
        use crate::bounded_denotation::{BigInt, IntegerMathTerm, verify_bounded_proof_evidence};
        use mathematical_kernel::Budget;

        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let a = ScalarTerm::value(a_id, ScalarType::Integer(i32_ty));
        let b = ScalarTerm::value(b_id, ScalarType::Integer(i32_ty));
        let ilit = |v: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(v)).unwrap();
        let ctx = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(i32_ty)),
            (b_id, ScalarType::Integer(i32_ty)),
        ])
        .unwrap();

        // 1. DirectMultiply (ExactIntegerMultiply): all sign combinations (lower + upper).
        let mul_target = ScalarTerm::ExactIntegerMultiply {
            scalar_type: i32_ty,
            left: Box::new(a.clone()),
            right: Box::new(b.clone()),
        };
        let mul_math = IntegerMathTerm::Multiply(
            Box::new(IntegerMathTerm::MathValue {
                source_type: i32_ty,
                value: a_id,
            }),
            Box::new(IntegerMathTerm::MathValue {
                source_type: i32_ty,
                value: b_id,
            }),
        );
        let mul_cases = [
            // (a_lo, a_hi, b_lo, b_hi, lower, expected)
            (2, 5, 3, 7, true, 6i64),
            (2, 5, 3, 7, false, 35),
            (-5, 4, -3, 7, true, -35),
            (-5, 4, -3, 7, false, 28),
            (-8, -2, -6, -1, true, 2),
            (-8, -2, -6, -1, false, 48),
            (-4, -1, 3, 9, true, -36),
            (-4, -1, 3, 9, false, -3),
            (0, 0, -5, 5, true, 0),
            (0, 0, -5, 5, false, 0),
        ];
        for (a_lo, a_hi, b_lo, b_hi, lower, expected) in mul_cases {
            let parts = if lower {
                vec![
                    Proposition::LessOrEqual(ilit(a_lo), a.clone()),
                    Proposition::LessOrEqual(a.clone(), ilit(a_hi)),
                    Proposition::LessOrEqual(ilit(b_lo), b.clone()),
                    Proposition::LessOrEqual(b.clone(), ilit(b_hi)),
                ]
            } else {
                vec![
                    Proposition::LessOrEqual(a.clone(), ilit(a_hi)),
                    Proposition::LessOrEqual(ilit(a_lo), a.clone()),
                    Proposition::LessOrEqual(b.clone(), ilit(b_hi)),
                    Proposition::LessOrEqual(ilit(b_lo), b.clone()),
                ]
            };
            let prem = Proposition::Conjunction(parts);
            let lit = IntegerMathTerm::big_literal(&BigInt::from_i64(expected));
            let goal = if lower {
                Proposition::IntegerMathLessOrEqual(lit, mul_math.clone())
            } else {
                Proposition::IntegerMathLessOrEqual(mul_math.clone(), lit)
            };
            let d = verify_bounded_proof_evidence(
                &ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: a.clone(),
                            target: mul_target.clone(),
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|e| {
                panic!(
                    "direct multiply ({a_lo}..={a_hi}) * ({b_lo}..={b_hi}) lower={lower} failed: {e:?}"
                )
            });
            assert_eq!(
                proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
                2,
                "only a and b appear in the assumption closure"
            );
        }

        // 2. DirectDivision (ExactIntegerDivide): all 8 sign/direction quadrants including non-divisible corners.
        let quot_target = ScalarTerm::ExactIntegerDivide {
            scalar_type: i32_ty,
            left: Box::new(a.clone()),
            right: Box::new(b.clone()),
        };
        let quot_cases = [
            // Positive divisor:
            (7, 20, 3, 5, true, 1i128), // c > 0 lower
            (7, 20, 3, 5, false, 6),    // c >= 0 upper (strict, 20 < 7*3)
            (-20, -7, 3, 5, true, -6),  // c <= 0 lower (strict, -7*3 < -20)
            (-20, -7, 3, 5, false, -1), // c < 0 upper (non-strict, -7 <= -1*5)
            (-8, 8, 3, 5, true, -2),    // 0-spanning lower (strict, -3*3 < -8)
            (-8, 8, 3, 5, false, 2),    // 0-spanning upper (strict, 8 < 3*3)
            (-2, 2, 3, 5, true, 0),     // c == 0 lower (strict, -1*3 < -2)
            (-2, 2, 3, 5, false, 0),    // c == 0 upper (strict, 2 < 1*3)
            // Negative divisor:
            (-20, -7, -5, -3, true, 1), // c > 0 lower (non-strict, -7 <= 1*(-5))
            (-20, -7, -5, -3, false, 6), // c >= 0 upper (strict, 7*(-3) < -20)
            (7, 20, -5, -3, true, -6),  // c <= 0 lower (strict, 20 < -7*(-3))
            (7, 20, -5, -3, false, -1), // c < 0 upper (non-strict, (-1)*(-5) <= 7)
            (-8, 8, -5, -3, true, -2),  // 0-spanning neg-div lower
            (-8, 8, -5, -3, false, 2),  // 0-spanning neg-div upper
            (-2, 2, -5, -3, true, 0),   // c == 0 neg-div lower
            (-2, 2, -5, -3, false, 0),  // c == 0 neg-div upper
        ];
        for (a_lo, a_hi, b_lo, b_hi, lower, expected) in quot_cases {
            let parts = if lower {
                vec![
                    Proposition::LessOrEqual(ilit(a_lo), a.clone()),
                    Proposition::LessOrEqual(a.clone(), ilit(a_hi)),
                    Proposition::LessOrEqual(ilit(b_lo), b.clone()),
                    Proposition::LessOrEqual(b.clone(), ilit(b_hi)),
                ]
            } else {
                vec![
                    Proposition::LessOrEqual(a.clone(), ilit(a_hi)),
                    Proposition::LessOrEqual(ilit(a_lo), a.clone()),
                    Proposition::LessOrEqual(b.clone(), ilit(b_hi)),
                    Proposition::LessOrEqual(ilit(b_lo), b.clone()),
                ]
            };
            let prem = Proposition::Conjunction(parts);
            let goal = if lower {
                Proposition::LessOrEqual(ilit(expected), quot_target.clone())
            } else {
                Proposition::LessOrEqual(quot_target.clone(), ilit(expected))
            };
            let d = verify_bounded_proof_evidence(
                &ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: a.clone(),
                            target: quot_target.clone(),
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|e| {
                panic!(
                    "direct quotient ({a_lo}..={a_hi}) / ({b_lo}..={b_hi}) lower={lower} failed: {e:?}"
                )
            });
            assert_eq!(
                proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
                2,
                "only a and b appear in the assumption closure"
            );
        }

        // Negative twin: `a / b <= 5` when `a in 7..=20, b in 3..=5` (20 / 3 = 6 > 5) is refused.
        let bad_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(a.clone(), ilit(20)),
            Proposition::LessOrEqual(ilit(7), a.clone()),
            Proposition::LessOrEqual(b.clone(), ilit(5)),
            Proposition::LessOrEqual(ilit(3), b),
        ]);
        let bad_goal = Proposition::LessOrEqual(quot_target.clone(), ilit(5));
        assert!(
            verify_bounded_proof_evidence(
                &ctx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                &[],
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: a,
                            target: quot_target,
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn chain_exact_arithmetic_bitwise_and_relative_translation_derive_without_rule_axioms() {
        use crate::bounded_denotation::verify_bounded_proof_evidence;
        use mathematical_kernel::Budget;

        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let x_id = ValueId::new(1).unwrap();
        let v1_id = ValueId::new(2).unwrap();
        let v2_id = ValueId::new(3).unwrap();
        let v3_id = ValueId::new(4).unwrap();
        let lit_id = ValueId::new(5).unwrap();

        let xi = ScalarTerm::value(x_id, ScalarType::Integer(i32_ty));
        let v1i = ScalarTerm::value(v1_id, ScalarType::Integer(i32_ty));
        let v2i = ScalarTerm::value(v2_id, ScalarType::Integer(i32_ty));
        let v3i = ScalarTerm::value(v3_id, ScalarType::Integer(i32_ty));
        let liti = ScalarTerm::value(lit_id, ScalarType::Integer(i32_ty));
        let ilit = |v: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(v)).unwrap();
        let ictx = PropositionContext::from_value_types([
            (x_id, ScalarType::Integer(i32_ty)),
            (v1_id, ScalarType::Integer(i32_ty)),
            (v2_id, ScalarType::Integer(i32_ty)),
            (v3_id, ScalarType::Integer(i32_ty)),
            (lit_id, ScalarType::Integer(i32_ty)),
        ])
        .unwrap();

        let xu = ScalarTerm::value(x_id, ScalarType::Integer(u32_ty));
        let v1u = ScalarTerm::value(v1_id, ScalarType::Integer(u32_ty));
        let ulit = |v: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(v)).unwrap();
        let uctx = PropositionContext::from_value_types([
            (x_id, ScalarType::Integer(u32_ty)),
            (v1_id, ScalarType::Integer(u32_ty)),
        ])
        .unwrap();

        // 1. Multi-step exact chain with landed literal + negative multiply + divide:
        //    x <= 10, lit = 3, v1 = x + lit (<= 13), v2 = v1 * -2 (>= -26), v3 = v2 / 5 (>= -5).
        let axioms_chain = vec![
            Proposition::Equal(liti.clone(), ilit(3)),
            Proposition::Equal(
                v1i.clone(),
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: i32_ty,
                    left: Box::new(xi.clone()),
                    right: Box::new(liti.clone()),
                },
            ),
            Proposition::Equal(
                v2i.clone(),
                ScalarTerm::ExactIntegerMultiply {
                    scalar_type: i32_ty,
                    left: Box::new(v1i.clone()),
                    right: Box::new(ilit(-2)),
                },
            ),
            Proposition::Equal(
                v3i.clone(),
                ScalarTerm::ExactIntegerDivide {
                    scalar_type: i32_ty,
                    left: Box::new(v2i.clone()),
                    right: Box::new(ilit(5)),
                },
            ),
        ];
        let prem_chain = Proposition::LessOrEqual(xi.clone(), ilit(10));
        let goal_chain = Proposition::LessOrEqual(ilit(-5), v3i.clone());
        let d_chain = verify_bounded_proof_evidence(
            &ictx,
            &goal_chain,
            std::slice::from_ref(&prem_chain),
            &axioms_chain,
            &ProofNode {
                conclusion: goal_chain.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_chain.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: xi.clone(),
                        target: v3i.clone(),
                        definition_axioms: vec![1, 2, 3],
                        literal_axioms: vec![Some(0), None, None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("multi-step exact arithmetic chain derives cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&d_chain.arena, &d_chain.proof_evidence).len(),
            5,
            "only x, v1, v2, v3, lit appear in the assumption closure"
        );

        // 2. Strict translation + inverse exact add: `x < 10`, `x = v1 + 3` => `v1 < 7`.
        let inv_ax = vec![Proposition::Equal(
            xi.clone(),
            ScalarTerm::ExactIntegerAdd {
                scalar_type: i32_ty,
                left: Box::new(v1i.clone()),
                right: Box::new(ilit(3)),
            },
        )];
        let prem_lt = Proposition::LessThan(xi.clone(), ilit(10));
        let goal_lt = Proposition::LessThan(v1i.clone(), ilit(7));
        let d_inv = verify_bounded_proof_evidence(
            &ictx,
            &goal_lt,
            std::slice::from_ref(&prem_lt),
            &inv_ax,
            &ProofNode {
                conclusion: goal_lt.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_lt.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: xi.clone(),
                        target: v1i.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("strict inverse add chain derives cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&d_inv.arena, &d_inv.proof_evidence).len(),
            2
        );

        // 3. Relative translation (positive & negative net displacement):
        //    `x <= x`, `v1 = x + 5`, `v2 = v1 - 2` => `x < v2`.
        let rel_pos_ax = vec![
            Proposition::Equal(
                v1i.clone(),
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: i32_ty,
                    left: Box::new(xi.clone()),
                    right: Box::new(ilit(5)),
                },
            ),
            Proposition::Equal(
                v2i.clone(),
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: i32_ty,
                    left: Box::new(v1i.clone()),
                    right: Box::new(ilit(2)),
                },
            ),
        ];
        let prem_refl = Proposition::LessOrEqual(xi.clone(), xi.clone());
        let goal_rel_pos = Proposition::LessThan(xi.clone(), v2i.clone());
        let d_rel_pos = verify_bounded_proof_evidence(
            &ictx,
            &goal_rel_pos,
            std::slice::from_ref(&prem_refl),
            &rel_pos_ax,
            &ProofNode {
                conclusion: goal_rel_pos.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_refl.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: xi.clone(),
                        target: v2i.clone(),
                        definition_axioms: vec![0, 1],
                        literal_axioms: vec![None, None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("positive relative translation derives cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&d_rel_pos.arena, &d_rel_pos.proof_evidence).len(),
            3
        );

        // 4. Bitwise AND mask (signed Truth-rooted upper & lower) and Bitwise OR image (signed negative, signed nonneg, lower):
        let and_ax = vec![Proposition::Equal(
            v1i.clone(),
            ScalarTerm::IntegerBitwiseAnd {
                scalar_type: i32_ty,
                left: Box::new(xi.clone()),
                right: Box::new(ilit(0x3f)),
            },
        )];
        for goal in [
            Proposition::LessOrEqual(ilit(0), v1i.clone()),
            Proposition::LessOrEqual(v1i.clone(), ilit(0x3f)),
        ] {
            let d = verify_bounded_proof_evidence(
                &ictx,
                &goal,
                &[],
                &and_ax,
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: Proposition::Truth,
                            rule: ProofRule::Primitive(terminal_psi::PrimitiveJudgment::Truth),
                        }),
                        witness: IntegerAffineWitness {
                            root: xi.clone(),
                            target: v1i.clone(),
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("signed bitwise AND mask bound derives cleanly");
            assert_eq!(
                proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
                2
            );
        }

        let or_ax = vec![Proposition::Equal(
            v1i.clone(),
            ScalarTerm::IntegerBitwiseOr {
                scalar_type: i32_ty,
                left: Box::new(xi.clone()),
                right: Box::new(ilit(5)),
            },
        )];
        for (prem, goal) in [
            (
                Proposition::LessOrEqual(ilit(-10), xi.clone()),
                Proposition::LessOrEqual(ilit(-10), v1i.clone()),
            ),
            (
                Proposition::LessOrEqual(xi.clone(), ilit(-2)),
                Proposition::LessOrEqual(v1i.clone(), ilit(-1)),
            ),
            (
                Proposition::LessOrEqual(xi.clone(), ilit(6)),
                Proposition::LessOrEqual(v1i.clone(), ilit(7)),
            ),
        ] {
            let d = verify_bounded_proof_evidence(
                &ictx,
                &goal,
                std::slice::from_ref(&prem),
                &or_ax,
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: xi.clone(),
                            target: v1i.clone(),
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("signed bitwise OR image bound derives cleanly");
            assert_eq!(
                proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
                2
            );
        }

        // 5. Unsigned remainder chain (both DividendIntersection and TotalImage upper bounds):
        let rem_ax = vec![Proposition::Equal(
            v1u.clone(),
            ScalarTerm::ExactIntegerRemainder {
                scalar_type: u32_ty,
                left: Box::new(xu.clone()),
                right: Box::new(ulit(10)),
            },
        )];
        let prem_u = Proposition::LessOrEqual(xu.clone(), ulit(4));
        for bound in [4u128, 9u128] {
            let goal_u = Proposition::LessOrEqual(v1u.clone(), ulit(bound));
            let d = verify_bounded_proof_evidence(
                &uctx,
                &goal_u,
                std::slice::from_ref(&prem_u),
                &rem_ax,
                &ProofNode {
                    conclusion: goal_u.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem_u.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: xu.clone(),
                            target: v1u.clone(),
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("unsigned remainder chain derives cleanly");
            assert_eq!(
                proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
                2
            );
        }

        // Negative twin: tighter than `0x3f` for `x & 0x3f` is refused.
        let bad_goal = Proposition::LessOrEqual(v1i.clone(), ilit(0x3e));
        assert!(
            verify_bounded_proof_evidence(
                &ictx,
                &bad_goal,
                &[],
                &and_ax,
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: Proposition::Truth,
                            rule: ProofRule::Primitive(terminal_psi::PrimitiveJudgment::Truth),
                        }),
                        witness: IntegerAffineWitness {
                            root: xi,
                            target: v1i,
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn direct_saturating_add_sub_and_multiply_derive_without_rule_axioms() {
        use crate::{Budget, verify_bounded_proof_evidence};
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let uvar = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(u8_ty));
        let ivar = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(i8_ty));
        let ulit = |n: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(n)).unwrap();
        let ilit = |n: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(n)).unwrap();
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();
        let (ux, uy) = (uvar(1), uvar(2));
        let (ix, iy) = (ivar(1), ivar(2));

        let check_direct = |ctx: &PropositionContext,
                            target: ScalarTerm,
                            root: ScalarTerm,
                            prem: Proposition,
                            goal: Proposition| {
            let d = verify_bounded_proof_evidence(
                ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root,
                            target,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("direct saturating bound derives cleanly");
            assert_eq!(
                proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
                2,
                "must depend only on the 2 integer variables (zero rule/numeral axioms)"
            );
        };

        // 1. Unsigned saturating add: x <= 200 && y <= 100 |- sat_add(x, y) <= 255,
        //    and 150 <= x && 150 <= y |- 255 <= sat_add(x, y).
        let u_add = ScalarTerm::SaturatingIntegerAdd {
            scalar_type: u8_ty,
            left: Box::new(ux.clone()),
            right: Box::new(uy.clone()),
        };
        check_direct(
            &uctx,
            u_add.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), ulit(200)),
                Proposition::LessOrEqual(uy.clone(), ulit(100)),
            ]),
            Proposition::LessOrEqual(u_add.clone(), ulit(255)),
        );
        check_direct(
            &uctx,
            u_add.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ulit(150), ux.clone()),
                Proposition::LessOrEqual(ulit(150), uy.clone()),
            ]),
            Proposition::LessOrEqual(ulit(255), u_add),
        );

        // 2. Signed saturating add: x <= -80 && y <= -80 |- sat_add(x, y) <= -128.
        let i_add = ScalarTerm::SaturatingIntegerAdd {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_add.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), ilit(-80)),
                Proposition::LessOrEqual(iy.clone(), ilit(-80)),
            ]),
            Proposition::LessOrEqual(i_add, ilit(-128)),
        );

        // 3. Unsigned saturating sub: x <= 10 && 20 <= y |- sat_sub(x, y) <= 0,
        //    and 50 <= x && y <= 20 |- 30 <= sat_sub(x, y).
        let u_sub = ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: u8_ty,
            left: Box::new(ux.clone()),
            right: Box::new(uy.clone()),
        };
        check_direct(
            &uctx,
            u_sub.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), ulit(10)),
                Proposition::LessOrEqual(ulit(20), uy.clone()),
            ]),
            Proposition::LessOrEqual(u_sub.clone(), ulit(0)),
        );
        check_direct(
            &uctx,
            u_sub.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ulit(50), ux.clone()),
                Proposition::LessOrEqual(uy.clone(), ulit(20)),
            ]),
            Proposition::LessOrEqual(ulit(30), u_sub),
        );

        // 4. Signed saturating sub: 100 <= x && y <= -50 |- 127 <= sat_sub(x, y).
        let i_sub = ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_sub.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ilit(100), ix.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(-50)),
            ]),
            Proposition::LessOrEqual(ilit(127), i_sub),
        );

        // 5. Signed saturating multiply: -20 <= x <= 10 && -10 <= y <= 20 |- -128 <= sat_mul(x, y) <= 127.
        let i_mul = ScalarTerm::SaturatingIntegerMultiply {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_mul.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ilit(-20), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), ilit(10)),
                Proposition::LessOrEqual(ilit(-10), iy.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(20)),
            ]),
            Proposition::LessOrEqual(ilit(-128), i_mul.clone()),
        );
        check_direct(
            &ictx,
            i_mul.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), ilit(10)),
                Proposition::LessOrEqual(ilit(-20), ix.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(20)),
                Proposition::LessOrEqual(ilit(-10), iy.clone()),
            ]),
            Proposition::LessOrEqual(i_mul.clone(), ilit(127)),
        );

        // 6. Negative twin: claiming tighter upper bound 126 when product reaches 200 -> 127 fails.
        let bad_goal = Proposition::LessOrEqual(i_mul.clone(), ilit(126));
        let bad_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(ix.clone(), ilit(10)),
            Proposition::LessOrEqual(ilit(-20), ix.clone()),
            Proposition::LessOrEqual(iy.clone(), ilit(20)),
            Proposition::LessOrEqual(ilit(-10), iy),
        ]);
        assert!(
            verify_bounded_proof_evidence(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                &[],
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix,
                            target: i_mul,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn direct_wrapping_add_sub_and_multiply_derive_without_rule_axioms() {
        use crate::{Budget, verify_bounded_proof_evidence};
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let uvar = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(u8_ty));
        let ivar = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(i8_ty));
        let ulit = |n: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(n)).unwrap();
        let ilit = |n: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(n)).unwrap();
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();
        let (ux, uy) = (uvar(1), uvar(2));
        let (ix, iy) = (ivar(1), ivar(2));

        let check_direct = |ctx: &PropositionContext,
                            target: ScalarTerm,
                            root: ScalarTerm,
                            prem: Proposition,
                            goal: Proposition| {
            let d = verify_bounded_proof_evidence(
                ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root,
                            target,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("direct wrapping bound derives cleanly");
            assert_eq!(
                proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
                2,
                "must depend only on the 2 integer variables (zero rule/numeral axioms)"
            );
        };

        // 1. Unsigned wrapping add: 10 <= x <= 100 && 20 <= y <= 150 |- 30 <= wrap_add(x, y) <= 250.
        let u_add = ScalarTerm::WrappingIntegerAdd {
            scalar_type: u8_ty,
            left: Box::new(ux.clone()),
            right: Box::new(uy.clone()),
        };
        check_direct(
            &uctx,
            u_add.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ulit(10), ux.clone()),
                Proposition::LessOrEqual(ux.clone(), ulit(100)),
                Proposition::LessOrEqual(ulit(20), uy.clone()),
                Proposition::LessOrEqual(uy.clone(), ulit(150)),
            ]),
            Proposition::LessOrEqual(ulit(30), u_add.clone()),
        );
        check_direct(
            &uctx,
            u_add.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), ulit(100)),
                Proposition::LessOrEqual(ulit(10), ux.clone()),
                Proposition::LessOrEqual(uy.clone(), ulit(150)),
                Proposition::LessOrEqual(ulit(20), uy.clone()),
            ]),
            Proposition::LessOrEqual(u_add, ulit(250)),
        );

        // 2. Signed wrapping subtract: -50 <= x <= 50 && -40 <= y <= 60 |- -110 <= wrap_sub(x, y) <= 90.
        let i_sub = ScalarTerm::WrappingIntegerSubtract {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_sub.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ilit(-50), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), ilit(50)),
                Proposition::LessOrEqual(ilit(-40), iy.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(60)),
            ]),
            Proposition::LessOrEqual(ilit(-110), i_sub.clone()),
        );
        check_direct(
            &ictx,
            i_sub.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), ilit(50)),
                Proposition::LessOrEqual(ilit(-50), ix.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(60)),
                Proposition::LessOrEqual(ilit(-40), iy.clone()),
            ]),
            Proposition::LessOrEqual(i_sub, ilit(90)),
        );

        // 3. Signed wrapping multiply: -10 <= x <= 10 && -12 <= y <= 12 |- -120 <= wrap_mul(x, y) <= 120.
        let i_mul = ScalarTerm::WrappingIntegerMultiply {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_mul.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ilit(-10), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), ilit(10)),
                Proposition::LessOrEqual(ilit(-12), iy.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(12)),
            ]),
            Proposition::LessOrEqual(ilit(-120), i_mul.clone()),
        );
        check_direct(
            &ictx,
            i_mul.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), ilit(10)),
                Proposition::LessOrEqual(ilit(-10), ix.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(12)),
                Proposition::LessOrEqual(ilit(-12), iy.clone()),
            ]),
            Proposition::LessOrEqual(i_mul.clone(), ilit(120)),
        );

        // 4. Negative twin: interval that wraps (-20 * 10 = -200 < -128) is refused.
        let bad_goal = Proposition::LessOrEqual(i_mul.clone(), ilit(120));
        let bad_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(ix.clone(), ilit(10)),
            Proposition::LessOrEqual(ilit(-20), ix.clone()),
            Proposition::LessOrEqual(iy.clone(), ilit(10)),
            Proposition::LessOrEqual(ilit(-10), iy),
        ]);
        assert!(
            verify_bounded_proof_evidence(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                &[],
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix,
                            target: i_mul,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn chain_saturating_and_wrapping_bounds_derive_without_rule_axioms() {
        use crate::{Budget, verify_bounded_proof_evidence};
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let ux = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty));
        let uy = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty));
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ix = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty));
        let iy = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty));
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();
        let u = |v: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(v)).unwrap();
        let s = |v: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(v)).unwrap();

        let assert_chain_clean = |label: &str,
                                  ctx: &PropositionContext,
                                  root: &ScalarTerm,
                                  target: &ScalarTerm,
                                  def: Proposition,
                                  prem: Proposition,
                                  goal: Proposition,
                                  expected_carrier_bounds: usize| {
            let assumptions = [prem.clone()];
            let semantic_axioms = [def];
            let proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem,
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: root.clone(),
                        target: target.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            };
            let checked = verify_bounded_proof_evidence(
                ctx,
                &goal,
                &assumptions,
                &semantic_axioms,
                &proof,
                &mut Budget::default(),
            )
            .unwrap_or_else(|err| panic!("{label} failed: {err:?}"));
            assert!(
                checked
                    .rules
                    .contains(&AcceptedProofRule::IntegerAffineBound),
                "{label}: expected IntegerAffineBound in rules"
            );
            let closure = proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence);
            assert_eq!(
                closure.len(),
                2 + expected_carrier_bounds,
                "{label}: expected 2 variables + {expected_carrier_bounds} carrier bound(s) in assumption closure (zero rule/numeral axioms), got {closure:?}",
            );
            for &decl_idx in &closure {
                let decl = &checked.proof_evidence.signature[decl_idx as usize];
                assert!(
                    !matches!(
                        checked.arena.get(decl.ty),
                        mathematical_kernel::Term::Pi { .. }
                    ),
                    "{label}: unexpected rule_instance Pi assumption at decl {decl_idx}"
                );
            }
        };

        // 1. Unsigned SaturatingIntegerAdd chain (clamped upper & unclamped lower).
        let u_sat_add_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::SaturatingIntegerAdd {
                scalar_type: u8_ty,
                left: Box::new(ux.clone()),
                right: Box::new(u(50)),
            },
        );
        assert_chain_clean(
            "u8 sat_add clamped upper",
            &uctx,
            &ux,
            &uy,
            u_sat_add_def.clone(),
            Proposition::LessOrEqual(ux.clone(), u(220)),
            Proposition::LessOrEqual(uy.clone(), u(255)),
            0,
        );
        assert_chain_clean(
            "u8 sat_add unclamped lower",
            &uctx,
            &ux,
            &uy,
            u_sat_add_def,
            Proposition::LessOrEqual(u(10), ux.clone()),
            Proposition::LessOrEqual(u(60), uy.clone()),
            0,
        );

        // 2. Unsigned SaturatingIntegerSubtract chain (clamped lower & unclamped upper).
        let u_sat_sub_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type: u8_ty,
                left: Box::new(ux.clone()),
                right: Box::new(u(20)),
            },
        );
        assert_chain_clean(
            "u8 sat_sub clamped lower",
            &uctx,
            &ux,
            &uy,
            u_sat_sub_def.clone(),
            Proposition::LessOrEqual(u(10), ux.clone()),
            Proposition::LessOrEqual(u(0), uy.clone()),
            0,
        );
        assert_chain_clean(
            "u8 sat_sub unclamped upper",
            &uctx,
            &ux,
            &uy,
            u_sat_sub_def,
            Proposition::LessOrEqual(ux.clone(), u(100)),
            Proposition::LessOrEqual(uy.clone(), u(80)),
            0,
        );

        // 3. Signed SaturatingIntegerSubtract chain (clamped lower).
        let i_sat_sub_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(50)),
            },
        );
        assert_chain_clean(
            "i8 sat_sub clamped lower",
            &ictx,
            &ix,
            &iy,
            i_sat_sub_def,
            Proposition::LessOrEqual(s(-100), ix.clone()),
            Proposition::LessOrEqual(s(-128), iy.clone()),
            0,
        );

        // 4. Forward WrappingIntegerAdd chain (safe upper, and lower with headroom).
        let u_wrap_add_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::WrappingIntegerAdd {
                scalar_type: u8_ty,
                left: Box::new(ux.clone()),
                right: Box::new(u(10)),
            },
        );
        assert_chain_clean(
            "u8 wrap_add safe upper",
            &uctx,
            &ux,
            &uy,
            u_wrap_add_def.clone(),
            Proposition::LessOrEqual(ux.clone(), u(200)),
            Proposition::LessOrEqual(uy.clone(), u(210)),
            1,
        );
        assert_chain_clean(
            "u8 wrap_add lower with headroom",
            &uctx,
            &ux,
            &uy,
            u_wrap_add_def.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(u(10), ux.clone()),
                Proposition::LessOrEqual(ux.clone(), u(245)),
            ]),
            Proposition::LessOrEqual(u(20), uy.clone()),
            1,
        );

        // 5. Forward WrappingIntegerSubtract chain (safe lower, and upper with headroom).
        let u_wrap_sub_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::WrappingIntegerSubtract {
                scalar_type: u8_ty,
                left: Box::new(ux.clone()),
                right: Box::new(u(10)),
            },
        );
        assert_chain_clean(
            "u8 wrap_sub safe lower",
            &uctx,
            &ux,
            &uy,
            u_wrap_sub_def.clone(),
            Proposition::LessOrEqual(u(20), ux.clone()),
            Proposition::LessOrEqual(u(10), uy.clone()),
            1,
        );
        assert_chain_clean(
            "u8 wrap_sub upper with headroom",
            &uctx,
            &ux,
            &uy,
            u_wrap_sub_def,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), u(200)),
                Proposition::LessOrEqual(u(10), ux.clone()),
            ]),
            Proposition::LessOrEqual(uy.clone(), u(190)),
            1,
        );

        // 6. Backward WrappingAddBackward chain: `ux = uy.wrapping_add(10)`.
        let u_wrap_back_def = Proposition::Equal(
            ux.clone(),
            ScalarTerm::WrappingIntegerAdd {
                scalar_type: u8_ty,
                left: Box::new(uy.clone()),
                right: Box::new(u(10)),
            },
        );
        assert_chain_clean(
            "u8 wrap_add_backward safe lower via case split",
            &uctx,
            &ux,
            &uy,
            u_wrap_back_def.clone(),
            Proposition::LessOrEqual(u(30), ux.clone()),
            Proposition::LessOrEqual(u(20), uy.clone()),
            1,
        );
        assert_chain_clean(
            "u8 wrap_add_backward upper with headroom",
            &uctx,
            &ux,
            &uy,
            u_wrap_back_def,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), u(200)),
                Proposition::LessOrEqual(uy.clone(), u(245)),
            ]),
            Proposition::LessOrEqual(uy.clone(), u(190)),
            1,
        );

        // 7. Relative translation (`Branch R`) with WrappingIntegerAdd + headroom.
        assert_chain_clean(
            "u8 wrap_add relative translation",
            &uctx,
            &ux,
            &uy,
            u_wrap_add_def,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), ux.clone()),
                Proposition::LessOrEqual(ux.clone(), u(245)),
            ]),
            Proposition::LessThan(ux.clone(), uy.clone()),
            1,
        );
    }

    #[test]
    fn shift_bounds_derive_without_rule_axioms() {
        use crate::{Budget, verify_bounded_proof_evidence};
        use bignum::BigInt;
        use semantic_vocabulary::IntegerMathTerm;
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let u = |v: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(v)).unwrap();
        let s = |v: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(v)).unwrap();
        let ux = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty));
        let uc = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty));
        let uy = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(u8_ty));
        let ix = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty));
        let ic = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty));
        let iy = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(i8_ty));
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();

        let assert_no_pi = |label: &str,
                            ctx: &PropositionContext,
                            prem: Proposition,
                            axioms: &[Proposition],
                            witness: IntegerAffineWitness,
                            goal: Proposition| {
            let checked = verify_bounded_proof_evidence(
                ctx,
                &goal,
                std::slice::from_ref(&prem),
                axioms,
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness,
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|err| panic!("{label} failed: {err:?}"));
            let closure = proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence);
            for &decl_idx in &closure {
                let decl = &checked.proof_evidence.signature[decl_idx as usize];
                assert!(
                    !matches!(
                        checked.arena.get(decl.ty),
                        mathematical_kernel::Term::Pi { .. }
                    ),
                    "{label}: unexpected rule_instance Pi assumption at decl {decl_idx}"
                );
            }
        };

        // 1. Direct left shift (signed negative lower & positive upper with bounded count).
        let ishl = ScalarTerm::ExactIntegerShiftLeft {
            value_type: i8_ty,
            count_type: u8_ty,
            value: Box::new(ix.clone()),
            count: Box::new(ic.clone()),
        };
        let math_ishl = IntegerMathTerm::ShiftLeft {
            value: Box::new(IntegerMathTerm::MathValue {
                source_type: i8_ty,
                value: ValueId::new(1).unwrap(),
            }),
            count: Box::new(IntegerMathTerm::MathValue {
                source_type: u8_ty,
                value: ValueId::new(2).unwrap(),
            }),
        };
        assert_no_pi(
            "i8 direct shl negative lower",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(s(-5), ix.clone()),
                Proposition::LessOrEqual(u(1), ic.clone()),
                Proposition::LessOrEqual(ic.clone(), u(3)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: ishl.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::big_literal(&BigInt::from_i64(-40)),
                math_ishl.clone(),
            ),
        );
        assert_no_pi(
            "i8 direct shl positive upper",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), s(7)),
                Proposition::LessOrEqual(u(1), ic.clone()),
                Proposition::LessOrEqual(ic.clone(), u(3)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: ishl,
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::IntegerMathLessOrEqual(
                math_ishl,
                IntegerMathTerm::big_literal(&BigInt::from_i64(56)),
            ),
        );

        // 2. Direct right shift (signed negative floor division & unsigned bounded count).
        let ishr = ScalarTerm::ExactIntegerShiftRight {
            value_type: i8_ty,
            count_type: u8_ty,
            value: Box::new(ix.clone()),
            count: Box::new(ic.clone()),
        };
        assert_no_pi(
            "i8 direct shr negative lower (-3 >> 1 == -2)",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(s(-3), ix.clone()),
                Proposition::LessOrEqual(u(1), ic.clone()),
                Proposition::LessOrEqual(ic.clone(), u(3)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: ishr.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(s(-2), ishr.clone()),
        );
        assert_no_pi(
            "i8 direct shr negative upper (-9 >> 2 == -3)",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), s(-9)),
                Proposition::LessOrEqual(u(1), ic.clone()),
                Proposition::LessOrEqual(ic.clone(), u(2)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: ishr.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(ishr.clone(), s(-3)),
        );

        // 3. Chain ShiftLeft and ShiftRight (unsigned & signed).
        let u_shl_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::ExactIntegerShiftLeft {
                value_type: u8_ty,
                count_type: u8_ty,
                value: Box::new(ux.clone()),
                count: Box::new(u(2)),
            },
        );
        assert_no_pi(
            "u8 chain shl upper",
            &uctx,
            Proposition::LessOrEqual(ux.clone(), u(30)),
            std::slice::from_ref(&u_shl_def),
            IntegerAffineWitness {
                root: ux.clone(),
                target: uy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(uy.clone(), u(120)),
        );
        let i_shr_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::ExactIntegerShiftRight {
                value_type: i8_ty,
                count_type: u8_ty,
                value: Box::new(ix.clone()),
                count: Box::new(u(1)),
            },
        );
        assert_no_pi(
            "i8 chain shr negative upper (-3 >> 1 == -2)",
            &ictx,
            Proposition::LessOrEqual(ix.clone(), s(-3)),
            std::slice::from_ref(&i_shr_def),
            IntegerAffineWitness {
                root: ix.clone(),
                target: iy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(iy.clone(), s(-2)),
        );

        // 4. Negative twin: tighter shift bound (-3 >> 1 <= -3) is refused.
        let bad_goal = Proposition::LessOrEqual(iy.clone(), s(-3));
        let bad_prem = Proposition::LessOrEqual(ix.clone(), s(-3));
        assert!(
            verify_bounded_proof_evidence(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                std::slice::from_ref(&i_shr_def),
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix,
                            target: iy,
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
        let _ = (uc, ishr);
    }

    #[test]
    fn wrapping_and_saturating_division_bounds_derive_without_rule_axioms() {
        use crate::{Budget, PrimitiveJudgment, verify_bounded_proof_evidence};
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let u = |v: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(v)).unwrap();
        let s = |v: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(v)).unwrap();
        let ux = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty));
        let ud = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty));
        let uy = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(u8_ty));
        let ix = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty));
        let id = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty));
        let iy = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(i8_ty));
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();

        let assert_no_pi = |label: &str,
                            ctx: &PropositionContext,
                            prem: Proposition,
                            axioms: &[Proposition],
                            witness: IntegerAffineWitness,
                            goal: Proposition| {
            let checked = verify_bounded_proof_evidence(
                ctx,
                &goal,
                std::slice::from_ref(&prem),
                axioms,
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness,
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|err| panic!("{label}: {err:?}"));
            let closure = proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence);
            for &decl_idx in &closure {
                let decl = &checked.proof_evidence.signature[decl_idx as usize];
                assert!(
                    !matches!(
                        checked.arena.get(decl.ty),
                        mathematical_kernel::Term::Pi { .. }
                    ),
                    "{label}: unexpected rule_instance Pi assumption at decl {decl_idx}"
                );
            }
        };

        // 1. Direct 4-corner unsigned WrappingIntegerDivide.
        let u_wrap_div = ScalarTerm::WrappingIntegerDivide {
            scalar_type: u8_ty,
            left: Box::new(ux.clone()),
            right: Box::new(ud.clone()),
        };
        assert_no_pi(
            "u8 direct wrapping div lower",
            &uctx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(u(20), ux.clone()),
                Proposition::LessOrEqual(ux.clone(), u(200)),
                Proposition::LessOrEqual(u(2), ud.clone()),
                Proposition::LessOrEqual(ud.clone(), u(5)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ux.clone(),
                target: u_wrap_div.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(u(4), u_wrap_div.clone()),
        );

        // 2. Direct 4-corner signed WrappingIntegerDivide (positive and negative divisors).
        let i_wrap_div = ScalarTerm::WrappingIntegerDivide {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(id.clone()),
        };
        assert_no_pi(
            "i8 direct wrapping div positive divisor",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(s(10), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), s(127)),
                Proposition::LessOrEqual(s(2), id.clone()),
                Proposition::LessOrEqual(id.clone(), s(5)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: i_wrap_div.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(s(2), i_wrap_div.clone()),
        );
        assert_no_pi(
            "i8 direct wrapping div negative divisor (avoiding MIN / -1)",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(s(-100), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), s(-20)),
                Proposition::LessOrEqual(s(-5), id.clone()),
                Proposition::LessOrEqual(id.clone(), s(-2)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: i_wrap_div.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(s(4), i_wrap_div.clone()),
        );

        // 3. Chained signed SaturatingIntegerDivide with negative divisor.
        let i_sat_neg_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::SaturatingIntegerDivide {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(-2)),
            },
        );
        assert_no_pi(
            "i8 chain saturating div negative divisor",
            &ictx,
            Proposition::LessOrEqual(ix.clone(), s(-20)),
            std::slice::from_ref(&i_sat_neg_def),
            IntegerAffineWitness {
                root: ix.clone(),
                target: iy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(s(10), iy.clone()),
        );

        // 4. Chained signed WrappingIntegerDivide (positive + negative divisor).
        let i_wrap_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::WrappingIntegerDivide {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(10)),
            },
        );
        assert_no_pi(
            "i8 chain wrapping div positive divisor",
            &ictx,
            Proposition::LessOrEqual(s(20), ix.clone()),
            std::slice::from_ref(&i_wrap_def),
            IntegerAffineWitness {
                root: ix.clone(),
                target: iy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(s(2), iy.clone()),
        );
        let i_wrap_neg_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::WrappingIntegerDivide {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(-2)),
            },
        );
        assert_no_pi(
            "i8 chain wrapping div negative divisor",
            &ictx,
            Proposition::LessOrEqual(s(20), ix.clone()),
            std::slice::from_ref(&i_wrap_neg_def),
            IntegerAffineWitness {
                root: ix.clone(),
                target: iy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(iy.clone(), s(-10)),
        );

        // 5. Chained signed SaturatingIntegerDivide with Truth-rooted upper bound.
        let i_sat_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::SaturatingIntegerDivide {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(10)),
            },
        );
        let truth_goal = Proposition::LessOrEqual(iy.clone(), s(12));
        let checked_truth = verify_bounded_proof_evidence(
            &ictx,
            &truth_goal,
            &[],
            std::slice::from_ref(&i_sat_def),
            &ProofNode {
                conclusion: truth_goal.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                    }),
                    witness: IntegerAffineWitness {
                        root: ix.clone(),
                        target: iy.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("i8 chain saturating div truth-rooted strict upper");
        for &decl_idx in
            &proof_evidence_assumption_closure(&checked_truth.arena, &checked_truth.proof_evidence)
        {
            let decl = &checked_truth.proof_evidence.signature[decl_idx as usize];
            assert!(
                !matches!(
                    checked_truth.arena.get(decl.ty),
                    mathematical_kernel::Term::Pi { .. }
                ),
                "i8 chain saturating div truth-rooted strict upper: unexpected Pi assumption"
            );
        }

        // 6. Negative twins: tighter bound and signed wrapping MIN / -1 overflow are refused.
        let bad_goal = Proposition::LessOrEqual(s(3), iy.clone());
        let bad_prem = Proposition::LessOrEqual(s(20), ix.clone());
        assert!(
            verify_bounded_proof_evidence(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                std::slice::from_ref(&i_wrap_def),
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix.clone(),
                            target: iy.clone(),
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );

        let overflow_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(s(-128), ix.clone()),
            Proposition::LessOrEqual(ix.clone(), s(-20)),
            Proposition::LessOrEqual(s(-4), id.clone()),
            Proposition::LessOrEqual(id.clone(), s(-1)),
        ]);
        let overflow_goal = Proposition::LessOrEqual(s(5), i_wrap_div.clone());
        assert!(
            verify_bounded_proof_evidence(
                &ictx,
                &overflow_goal,
                std::slice::from_ref(&overflow_prem),
                &[],
                &ProofNode {
                    conclusion: overflow_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: overflow_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix,
                            target: i_wrap_div,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
        let _ = uy;
    }

    #[test]
    fn direct_wrapping_wide_carriers_stay_within_default_budget() {
        use crate::{Budget, verify_bounded_proof_evidence};
        for ty in [
            IntegerType::new(IntegerSign::Signed, 16).unwrap(),
            IntegerType::new(IntegerSign::Signed, 32).unwrap(),
            IntegerType::new(IntegerSign::Signed, 64).unwrap(),
        ] {
            let var = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(ty));
            let lit = |n: i128| ScalarTerm::integer(ty, IntegerValue::Signed(n)).unwrap();
            let ctx = PropositionContext::from_value_types([
                (ValueId::new(1).unwrap(), ScalarType::Integer(ty)),
                (ValueId::new(2).unwrap(), ScalarType::Integer(ty)),
            ])
            .unwrap();
            let (x, y) = (var(1), var(2));
            let add = ScalarTerm::WrappingIntegerAdd {
                scalar_type: ty,
                left: Box::new(x.clone()),
                right: Box::new(y.clone()),
            };
            let prem = Proposition::Conjunction(vec![
                Proposition::LessOrEqual(x.clone(), lit(10)),
                Proposition::LessOrEqual(lit(-10), x.clone()),
                Proposition::LessOrEqual(y.clone(), lit(1)),
                Proposition::LessOrEqual(lit(1), y.clone()),
            ]);
            let goal = Proposition::LessOrEqual(add.clone(), lit(11));
            verify_bounded_proof_evidence(
                &ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: x.clone(),
                            target: add.clone(),
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("wide wrapping add bound verifies within default conversion budget");

            let bad_goal = Proposition::LessOrEqual(add.clone(), lit(10));
            assert!(
                verify_bounded_proof_evidence(
                    &ctx,
                    &bad_goal,
                    std::slice::from_ref(&prem),
                    &[],
                    &ProofNode {
                        conclusion: bad_goal.clone(),
                        rule: ProofRule::IntegerAffineBound {
                            root_bound: std::sync::Arc::new(ProofNode {
                                conclusion: prem.clone(),
                                rule: ProofRule::Assumption { index: 0 },
                            }),
                            witness: IntegerAffineWitness {
                                root: x,
                                target: add,
                                definition_axioms: Vec::new(),
                                literal_axioms: Vec::new(),
                            },
                        },
                    },
                    &mut Budget::default(),
                )
                .is_err()
            );
        }
    }

    #[test]
    fn wide_carrier_multiply_bounds_verify_with_naf_reduction() {
        use crate::{Budget, verify_bounded_proof_evidence};
        let ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let var = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(ty));
        let lit = |n: i128| ScalarTerm::integer(ty, IntegerValue::Signed(n)).unwrap();
        let ctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(ty)),
        ])
        .unwrap();
        let (x, y) = (var(1), var(2));
        let check = |target: ScalarTerm, prem: Proposition, goal: Proposition| {
            verify_bounded_proof_evidence(
                &ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: x.clone(),
                            target,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
        };

        // Saturating i64::MIN..=i64::MAX * i64::MIN..=i64::MAX exercises
        // `(2^63 - 1) * (2^63 - 1)` through the NAF trailing-ones collapse.
        let sat_mul = ScalarTerm::SaturatingIntegerMultiply {
            scalar_type: ty,
            left: Box::new(x.clone()),
            right: Box::new(y.clone()),
        };
        let full_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(x.clone(), lit(i64::MAX as i128)),
            Proposition::LessOrEqual(lit(i64::MIN as i128), x.clone()),
            Proposition::LessOrEqual(y.clone(), lit(i64::MAX as i128)),
            Proposition::LessOrEqual(lit(i64::MIN as i128), y.clone()),
        ]);
        check(
            sat_mul.clone(),
            full_prem.clone(),
            Proposition::LessOrEqual(sat_mul.clone(), lit(i64::MAX as i128)),
        )
        .expect("full-range saturating i64 multiply upper bound must verify");
        assert!(
            check(
                sat_mul.clone(),
                full_prem.clone(),
                Proposition::LessOrEqual(sat_mul, lit((i64::MAX - 1) as i128)),
            )
            .is_err(),
            "tighter saturating upper bound must be refused"
        );

        // Wrapping multiply with a non-trivial run-of-ones bound fits in i64
        // when paired with a small constant factor; out-of-range wrapping is refused.
        let wrap_mul = ScalarTerm::WrappingIntegerMultiply {
            scalar_type: ty,
            left: Box::new(x.clone()),
            right: Box::new(y.clone()),
        };
        let mixed_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(x.clone(), lit(0x7fff_0000_ffff)),
            Proposition::LessOrEqual(lit(-7), x.clone()),
            Proposition::LessOrEqual(y.clone(), lit(15)),
            Proposition::LessOrEqual(lit(15), y.clone()),
        ]);
        check(
            wrap_mul.clone(),
            mixed_prem.clone(),
            Proposition::LessOrEqual(wrap_mul.clone(), lit(0x7fff_0000_ffff_i128 * 15)),
        )
        .expect("in-range wrapping multiply with repeated constant corners must verify");
        assert!(
            check(
                wrap_mul.clone(),
                mixed_prem,
                Proposition::LessOrEqual(wrap_mul.clone(), lit(0x7fff_0000_ffff_i128 * 15 - 1)),
            )
            .is_err(),
            "tighter wrapping multiply upper bound must be refused"
        );
        assert!(
            check(
                wrap_mul.clone(),
                full_prem,
                Proposition::LessOrEqual(wrap_mul, lit(i64::MAX as i128)),
            )
            .is_err(),
            "out-of-range wrapping multiply over full i64 carrier must be refused"
        );
    }
