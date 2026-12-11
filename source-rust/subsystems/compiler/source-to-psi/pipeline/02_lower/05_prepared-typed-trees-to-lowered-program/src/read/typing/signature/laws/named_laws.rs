//! Read a finite theorem with the same universe and term binders as its
//! mathematical definitions. Its transition supplies the constructor cases.
//! The checker must find a proof in each case and verify the whole recursor.
use super::named_definitions::NamedBinder;
use super::*;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::machine::Machine;
use terminal_check_tables::mathematics::AppliedLawCase;

impl Converter<'_, '_> {
    pub(super) fn named_law(
        &mut self,
        id: MachineId,
        machine: &Machine,
        expression: ExpressionHandle,
    ) -> Checked<Vec<u32>> {
        let program = self.program;
        let typed = program.typed;
        if self.satisfactions.iter().any(|row| row.machine == id) {
            return Err(reject_signature(
                id,
                "named theorem with a separate requirement",
            ));
        }
        let state = typed
            .machine_states(machine)
            .first()
            .ok_or_else(|| foreign_signature(id, "theorem lacks its entry"))?;
        let (levels, mut scope) = self.named_binders(id, typed.machine_type_parameters(machine))?;
        let parameters = typed.state_parameters.span_or_empty(state.parameters);
        for formal in parameters.iter() {
            let ty = self.named_reference(id, &scope, &levels, formal.type_reference)?;
            scope.push(NamedBinder {
                symbol: formal.symbol,
                ty,
                binding: super::named_definitions::NamedBinding::Parameter,
            });
        }
        let level_arity = index(id, levels.len())?;
        let goal = self.named_term(id, &scope, &levels, expression, None)?;
        let domains: Vec<_> = scope.iter().map(|binder| binder.ty).collect();
        let formals = self.formals(id)?;
        let body = self.body(id)?;
        let script = self.script(id, body, &formals)?;
        let proof = match script {
            LawProof::Cases {
                formal: 0,
                cases,
                mutual,
                ..
            } if parameters.len() == 1 && mutual.is_empty() => {
                self.named_cases(id, level_arity, &domains, goal, cases)?
            }
            LawProof::Direct(case) if case.citations.is_empty() && case.split.is_none() => {
                LawProof::Direct(case)
            }
            _ => {
                return Err(reject_signature(
                    id,
                    "named theorem needs a finite dispatch on its erased input",
                ));
            }
        };
        let mut statement = goal;
        for &domain in domains.iter().rev() {
            statement = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: statement,
            });
        }
        let names = program.machine_names(id)?;
        let text = program.clause_text(&[], expression);
        let law = index(id, self.signature.laws.len())?;
        let entry = self.push(
            Declaration::assumption(level_arity, statement),
            SignatureEntryKind::Statement { law },
            names.machine.clone(),
        );
        let formal_names = scope.iter().map(|b| self.name(b.symbol)).collect();
        self.signature.laws.push(Law {
            machine: machine.symbol,
            clause: 0,
            statement: entry,
            formals: domains,
            premises: Vec::new(),
            goal,
            declared: None,
            proof,
            formal_names,
            machine_name: names.machine.clone(),
            text: names.authored(&text),
            source: text.source.or(names.declared),
        });
        Ok(vec![law])
    }

    fn named_cases(
        &mut self,
        id: MachineId,
        level_arity: u32,
        domains: &[TermHandle],
        goal: TermHandle,
        scripts: Vec<LawCase>,
    ) -> Checked<LawProof> {
        let &ty = domains
            .last()
            .ok_or_else(|| foreign_signature(id, "named theorem lacks its subject domain"))?;
        let sum = self.applied_sum(id, ty)?;
        if self.generic[sum.shape].2.cases() != scripts.len() {
            return Err(foreign_signature(
                id,
                "named theorem case count disagrees with its generic sum",
            ));
        }
        // The motive replaces the last (subject) binder. Its other free
        // variables cross the subject still present in the outer context.
        let level = self.domain_level(id, level_arity, domains, goal)?;
        let ty_here = shift(&mut self.signature.arena, ty, 0, 1);
        let landing = shift(&mut self.signature.arena, goal, 1, 1);
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: ty_here,
            body: landing,
        });
        let mut levels = Vec::with_capacity(sum.levels.len() + 1);
        levels.extend_from_slice(&sum.levels);
        levels.push(level);
        let eliminate = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + index(id, scripts.len())?,
            levels,
        });
        let mut arguments = Vec::with_capacity(sum.arguments.len() + 1);
        for &arg in &sum.arguments {
            arguments.push(shift(&mut self.signature.arena, arg, 0, 1));
        }
        arguments.push(motive);
        let eliminator = self.signature.arena.apply_arguments(eliminate, &arguments);
        let mut cases = Vec::with_capacity(scripts.len());
        let typed = self.program.typed;
        let data = typed
            .unique_data_definition_by_symbol(sum.source)
            .ok_or_else(|| foreign_signature(id, "theorem case lacks its data declaration"))?;
        let declarations = typed.data_members(data);
        for (position, script) in scripts.into_iter().enumerate() {
            let Some(crate::source_state::data::DataMember::Variant(case)) =
                declarations.get(position)
            else {
                return Err(foreign_signature(id, "theorem case lacks its constructor"));
            };
            let name = self.name(case.symbol);
            let payload = self.named_payload_types(id, &sum, ty, position)?;
            let payload_arity = index(id, payload.len())?;
            let shape_fields = self.generic[sum.shape]
                .2
                .fields(position)
                .ok_or_else(|| foreign_signature(id, "theorem case lacks its fields"))?;
            let hypothesis_count = shape_fields
                .iter()
                .filter(|kind| **kind == GenericPlainField::Recursive)
                .count();
            let mut domains = Vec::with_capacity(payload.len() + hypothesis_count);
            for (i, ty) in payload.into_iter().enumerate() {
                domains.push(shift(&mut self.signature.arena, ty, 0, i as u32 + 1));
            }
            let mut hypotheses = vec![None; domains.len()];
            if hypothesis_count > 0 {
                let mut recursive_rank = 0usize;
                for (field, kind) in shape_fields.iter().enumerate() {
                    if *kind != GenericPlainField::Recursive {
                        continue;
                    }
                    // A minor premise binds every payload, followed by the
                    // motive applied to each recursive child in field order.
                    let depth = index(id, domains.len())?;
                    let child = self
                        .signature
                        .arena
                        .insert(Term::Variable(depth - 1 - field as u32));
                    let motive = shift(&mut self.signature.arena, motive, 0, depth);
                    domains.push(self.signature.arena.insert(Term::Apply {
                        function: motive,
                        argument: child,
                    }));
                    hypotheses[field] = Some(self.signature.arena.insert(Term::Variable(index(
                        id,
                        hypothesis_count - 1 - recursive_rank,
                    )?)));
                    recursive_rank += 1;
                }
            }
            let arity = index(id, domains.len())?;
            let constructor = sum.first + 1 + index(id, position)?;
            let head = self.signature.arena.insert(Term::Constant {
                declaration: constructor,
                levels: sum.levels.clone(),
            });
            let param_arg_count = sum.arguments.len();
            let mut args = Vec::with_capacity(param_arg_count + payload_arity as usize);
            for &arg in &sum.arguments {
                args.push(shift(&mut self.signature.arena, arg, 0, arity + 1));
            }
            for i in 0..payload_arity {
                args.push(self.variable(arity - 1 - i));
            }
            let value = self.signature.arena.apply_arguments(head, &args);
            let landing = shift(&mut self.signature.arena, goal, 1, arity + 1);
            let goal = mathematical_kernel::substitute(&mut self.signature.arena, landing, value);
            let mut operands = Vec::with_capacity(1 + payload_arity as usize);
            operands.push(value);
            operands.extend_from_slice(&args[param_arg_count..]);
            cases.push(AppliedLawCase {
                name,
                domains,
                goal,
                operands,
                hypotheses,
                script,
            });
        }
        let subject = self.variable(0);
        Ok(LawProof::AppliedCases {
            eliminator,
            subject,
            cases,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::laws::test_support::*;
    use super::*;
    use crate::body::Signature;
    use crate::source_state::data::{DataDefinition, DataField, DataMember};
    use crate::source_state::name::Identifier;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn named_laws_distinguishes_foreign_identities_and_violations() {
        let (mut typed, syms) = build_typed_trees();
        let members = typed
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: syms.pair_a,
                name: Identifier::from("a"),
                ..Default::default()
            })]);
        typed.push_data_definition(DataDefinition {
            symbol: syms.pair,
            members,
            ..Default::default()
        });

        let mut program = new_program(&typed);
        let mut bodies = IdTable::default();
        let m1 = add_machine(
            &mut program,
            &mut bodies,
            syms.m1,
            Signature::unread(),
            empty_body(Vec::new()),
            "thm",
            None,
        );
        let satisfactions = vec![Satisfaction {
            machine: m1,
            declaring_trait: syms.trait_sym,
            requirement: syms.req_sym,
            scope: Vec::new(),
            group: None,
            ensures: Vec::new(),
        }];

        let empty_machine = Machine {
            symbol: syms.m1,
            name: Identifier::from("thm"),
            ..Default::default()
        };

        // Honest Unsupported: named theorem with a separate trait requirement.
        let mut conv_sat = new_converter(&program, &bodies, &satisfactions);
        let err = conv_sat
            .named_law(m1, &empty_machine, ExpressionHandle::default())
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        // ForeignIdentity: named theorem machine lacks its entry state.
        let mut converter = new_converter(&program, &bodies, &[]);
        let err = converter
            .named_law(m1, &empty_machine, ExpressionHandle::default())
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: named_cases with empty domains slice.
        let dummy = converter.variable(0);
        let err = converter
            .named_cases(m1, 0, &[], dummy, Vec::new())
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // Build a minimal GenericPlainData with 1 parameter and 2 cases.
        let shape = GenericPlainData::new(1, vec![vec![], vec![GenericPlainField::Parameter(0)]])
            .expect("valid generic shape");
        let type0 = converter
            .signature
            .arena
            .insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let former_ty = converter.signature.arena.insert(Term::Pi {
            domain: type0,
            codomain: type0,
        });
        let first_missing = converter.push(
            Declaration::assumption(1, former_ty),
            SignatureEntryKind::GenericData {
                declaration: syms.nat,
            },
            "Nat".to_owned(),
        );
        converter
            .generic
            .push((syms.nat, first_missing, shape.clone()));
        let applied_missing = {
            let head = converter.signature.arena.insert(Term::Constant {
                declaration: first_missing,
                levels: vec![Level::Constant(0)],
            });
            let arg = converter.signature.arena.insert(Term::Two);
            converter.signature.arena.insert(Term::Apply {
                function: head,
                argument: arg,
            })
        };

        // ForeignIdentity: scripts.len() disagrees with GenericPlainData::cases().
        let err = converter
            .named_cases(m1, 0, &[applied_missing], type0, vec![LawCase::default()])
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: sum.source missing from typed data definitions.
        let err = converter
            .named_cases(
                m1,
                0,
                &[applied_missing],
                type0,
                vec![LawCase::default(), LawCase::default()],
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: data member is a Field instead of a Variant.
        let first_field = converter.push(
            Declaration::assumption(1, former_ty),
            SignatureEntryKind::GenericData {
                declaration: syms.pair,
            },
            "Pair".to_owned(),
        );
        converter.generic.push((syms.pair, first_field, shape));
        let applied_field = {
            let head = converter.signature.arena.insert(Term::Constant {
                declaration: first_field,
                levels: vec![Level::Constant(0)],
            });
            let arg = converter.signature.arena.insert(Term::Two);
            converter.signature.arena.insert(Term::Apply {
                function: head,
                argument: arg,
            })
        };
        let err = converter
            .named_cases(
                m1,
                0,
                &[applied_field],
                type0,
                vec![LawCase::default(), LawCase::default()],
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);
    }
}
