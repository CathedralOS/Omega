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
            return Err(reject_signature(
                id,
                "theorem needs one arm per constructor",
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
        let mut levels = sum.levels.clone();
        levels.push(level);
        let eliminate = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + index(id, scripts.len())?,
            levels,
        });
        let mut arguments: Vec<_> = sum
            .arguments
            .iter()
            .map(|&arg| shift(&mut self.signature.arena, arg, 0, 1))
            .collect();
        arguments.push(motive);
        let eliminator = self.signature.arena.apply_arguments(eliminate, &arguments);
        let mut cases = Vec::with_capacity(scripts.len());
        let typed = self.program.typed;
        let data = typed
            .unique_data_definition_by_symbol(sum.source)
            .ok_or_else(|| foreign_signature(id, "theorem case lacks its data declaration"))?;
        let declarations = typed.data_members(data);
        for (position, script) in scripts.into_iter().enumerate() {
            let crate::source_state::data::DataMember::Variant(case) = &declarations[position]
            else {
                return Err(foreign_signature(id, "theorem case lacks its constructor"));
            };
            let name = self.name(case.symbol);
            let payload = self.named_payload_types(id, &sum, ty, position)?;
            let payload_arity = index(id, payload.len())?;
            let mut domains: Vec<_> = payload
                .into_iter()
                .enumerate()
                .map(|(i, ty)| shift(&mut self.signature.arena, ty, 0, i as u32 + 1))
                .collect();
            let mut hypotheses = vec![None; domains.len()];
            let recursive = self.generic[sum.shape]
                .2
                .fields(position)
                .ok_or_else(|| foreign_signature(id, "theorem case lacks its fields"))?
                .iter()
                .enumerate()
                .filter_map(|(field, kind)| {
                    (*kind == GenericPlainField::Recursive).then_some(field)
                });
            let hypothesis_count = recursive.clone().count();
            for (i, field) in recursive.enumerate() {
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
                hypotheses[field] = Some(
                    self.signature
                        .arena
                        .insert(Term::Variable(index(id, hypothesis_count - 1 - i)?)),
                );
            }
            let arity = index(id, domains.len())?;
            let constructor = sum.first + 1 + index(id, position)?;
            let head = self.signature.arena.insert(Term::Constant {
                declaration: constructor,
                levels: sum.levels.clone(),
            });
            let mut args: Vec<_> = sum
                .arguments
                .iter()
                .map(|&arg| shift(&mut self.signature.arena, arg, 0, arity + 1))
                .collect();
            let fields: Vec<_> = (0..payload_arity)
                .map(|i| self.variable(arity - 1 - i))
                .collect();
            args.extend_from_slice(&fields);
            let value = self.signature.arena.apply_arguments(head, &args);
            let landing = shift(&mut self.signature.arena, goal, 1, arity + 1);
            let goal = mathematical_kernel::substitute(&mut self.signature.arena, landing, value);
            let mut operands = vec![value];
            operands.extend(fields);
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
