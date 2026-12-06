use super::*;

impl<'p> Converter<'p, '_> {
    pub(super) fn family(
        &mut self,
        carrier: u32,
        relation: u32,
    ) -> mathematical_kernel::QuotientFamily {
        let level = self
            .type_level(carrier)
            .expect("quotient formation checked its carrier");
        let mut ty = self.signature.declarations[relation as usize].ty;
        for _ in 0..2 {
            let Term::Pi { codomain, .. } = self.signature.arena.get(ty) else {
                unreachable!("the declared quotient relation takes two representatives");
            };
            ty = codomain;
        }
        let Term::Sort(Sort::Type(relation_level)) = self.signature.arena.get(ty) else {
            unreachable!("the declared quotient relation returns a type");
        };
        mathematical_kernel::QuotientFamily {
            levels: [level, relation_level],
            carrier: self.constant(carrier),
            relation: self.constant(relation),
        }
    }

    /// Declares a quotient of mathematical data: its relation as a
    /// definition over two values of the carrier, the quotient as the
    /// kernel's quotient of the two, and each law of the selected
    /// equivalence as the sealed statement its machine must have proved.
    pub(super) fn quotient(
        &mut self,
        id: MachineId,
        quotient: &crate::read::quotients::QuotientRecord,
    ) -> Checked<u32> {
        let carrier = self.data(id, quotient.carrier)?;
        let ty = self.constant(carrier);
        let open = [self.variable(1), self.variable(0)];
        let formula = self.equality(id, &quotient.formula, &open, None)?;
        let level = self
            .type_level(carrier)
            .ok_or_else(|| foreign_signature(id, "quotient carrier has no type universe"))?;
        let relation_level = self.domain_level(id, 0, &[ty, ty], formula)?;
        let arena = &mut self.signature.arena;
        let universe = arena.insert(Term::Sort(Sort::Type(
            level.maximum(relation_level.clone()),
        )));
        let relation_universe = arena.insert(Term::Sort(Sort::Type(relation_level)));
        let (mut related, mut relation_type) = (formula, relation_universe);
        for _ in 0..2 {
            related = arena.insert(Term::Lambda {
                domain: ty,
                body: related,
            });
            relation_type = arena.insert(Term::Pi {
                domain: ty,
                codomain: relation_type,
            });
        }
        index(id, self.signature.declarations.len() + 2)?;
        let relation = self.push(
            Declaration::definition(0, relation_type, related),
            SignatureEntryKind::Function {
                machine: quotient.relation,
                cases: None,
            },
            quotient.relation_name.clone(),
        );
        let family = self.family(carrier, relation);
        let body = family.quotient(&mut self.signature.arena);
        let entry = self.push(
            Declaration::definition(0, universe, body),
            SignatureEntryKind::Quotient {
                declaration: quotient.declaration,
                carrier,
                relation,
                laws: [0; 4],
                type_identity: quotient.identity.clone(),
            },
            self.name(quotient.declaration),
        );
        self.data.push((quotient.record, entry));
        let laws = self.equivalence(id, quotient, carrier, relation)?;
        if let SignatureEntryKind::Quotient { laws: stored, .. } =
            &mut self.signature.entries[entry as usize].kind
        {
            *stored = laws;
        }
        Ok(entry)
    }

    /// The four laws of the `MereEquivalence` a quotient selects. Each row's
    /// machine must have proved exactly the sealed statement of its law
    /// about this relation: for all values of the carrier, `R a a`; from
    /// `R a b`, `R b a`; from `R a b` and `R b c`, `R a c`; and for all
    /// `a, b` and `p, q: R a b`, `Id (R a b) p q` (`IsMere(R(a, b))`).
    /// Returns `[propositional, reflexive, symmetric, transitive]` statement
    /// entry indices for effectivity.
    pub(super) fn equivalence(
        &mut self,
        id: MachineId,
        quotient: &crate::read::quotients::QuotientRecord,
        carrier: u32,
        relation: u32,
    ) -> Checked<[u32; 4]> {
        let program = self.program;
        let mut entries = [0u32; 4];
        for (slot, (name, count)) in [
            ("proofs_agree", 2u32),
            ("reflexive", 1),
            ("symmetric", 2),
            ("transitive", 3),
        ]
        .into_iter()
        .enumerate()
        {
            let row = quotient
                .rows
                .iter()
                .find(|(row, _)| row == name)
                .map(|(_, machine)| *machine)
                .ok_or_else(|| {
                    reject_signature(id, "quotient's equivalence lacks a law of its relation")
                })?;
            let (machine, _) = program
                .symbols
                .iter()
                .find(|(_, known)| **known == row)
                .ok_or_else(|| foreign_signature(id, "quotient's equivalence law was not read"))?;
            let laws = self.laws(machine)?;
            let &[law] = laws.as_slice() else {
                return Err(reject_signature(
                    machine,
                    "row of a quotient's equivalence that states other than one law",
                ));
            };
            let ty = self.constant(carrier);
            let stated = &self.signature.laws[law as usize];
            // A row may also take the binders of the relation's arrow, after
            // the values it relates (`pointwise`).
            let binders = stated.formals.len().checked_sub(count as usize);
            if binders.is_none()
                || !stated.formals[..count as usize]
                    .iter()
                    .all(|&formal| self.signature.arena.structurally_equal(formal, ty))
            {
                return Err(reject_signature(
                    machine,
                    "row of a quotient's equivalence over other than values of its carrier",
                ));
            }
            let binders = binders.unwrap_or(0) as u32;
            entries[slot] = stated.statement;
            let related = self.constant(relation);
            let holds = |converter: &mut Self, left: u32, right: u32| {
                let left = converter.variable(count - 1 - left);
                let right = converter.variable(count - 1 - right);
                converter
                    .signature
                    .arena
                    .apply_arguments(related, &[left, right])
            };
            let (premises, goal) = match name {
                "proofs_agree" => {
                    let prop = holds(self, 0, 1);
                    let arena = &mut self.signature.arena;
                    let prop_1 = mathematical_kernel::shift(arena, prop, 0, 1);
                    let prop_2 = mathematical_kernel::shift(arena, prop, 0, 2);
                    let p = arena.insert(Term::Variable(1));
                    let q = arena.insert(Term::Variable(0));
                    let eq = arena.insert(Term::Id {
                        ty: prop_2,
                        left: p,
                        right: q,
                    });
                    let inner_pi = arena.insert(Term::Pi {
                        domain: prop_1,
                        codomain: eq,
                    });
                    let is_mere = arena.insert(Term::Pi {
                        domain: prop,
                        codomain: inner_pi,
                    });
                    (Vec::new(), is_mere)
                }
                "reflexive" => (Vec::new(), holds(self, 0, 0)),
                "symmetric" => (vec![holds(self, 0, 1)], holds(self, 1, 0)),
                _ => (
                    vec![holds(self, 0, 1), holds(self, 1, 2)],
                    holds(self, 0, 2),
                ),
            };
            let refusal = format!(
                "the proved equality is not the `{name}` law that the quotient `{}` needs of `{}`",
                self.name(quotient.declaration),
                quotient.relation_name,
            );
            if binders > 0 {
                entries[slot] =
                    self.pointwise(id, law, vec![ty; count as usize], premises, goal, binders)?;
                continue;
            }
            self.signature.laws[law as usize].declared = Some(DeclaredLaw {
                premises,
                goal,
                refusal,
            });
        }
        Ok(entries)
    }

    /// The statement a declaration needs, as a law of its own proved from
    /// the row law `row`, which takes the binders of the needed
    /// conclusion's arrow as its last `binders` formals
    /// (`wiki/spec/proofs/mathematical_bindings.md`, "Pointwise theorem
    /// citations"). Returns the new statement's entry. The kernel checks
    /// the proof, so a row that proves something else fails it.
    pub(super) fn pointwise(
        &mut self,
        id: MachineId,
        row: u32,
        formals: Vec<TermHandle>,
        premises: Vec<TermHandle>,
        goal: TermHandle,
        binders: u32,
    ) -> Checked<u32> {
        let law = index(id, self.signature.laws.len())?;
        index(id, self.signature.declarations.len() + 1)?;
        let mut statement = self.implication(&premises, goal);
        for &domain in formals.iter().rev() {
            statement = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: statement,
            });
        }
        let cited = &self.signature.laws[row as usize];
        let (machine, clause, row_statement) = (cited.machine, cited.clause, cited.statement);
        let (formal_names, machine_name, text, source) = (
            cited.formal_names[..formals.len()].to_vec(),
            cited.machine_name.clone(),
            cited.text.clone(),
            cited.source,
        );
        let entry = self.push(
            Declaration::assumption(0, statement),
            SignatureEntryKind::Statement { law },
            machine_name.clone(),
        );
        self.signature.laws.push(Law {
            machine,
            clause,
            statement: entry,
            formals,
            premises,
            goal,
            declared: None,
            proof: LawProof::Pointwise {
                row: row_statement,
                binders,
            },
            formal_names,
            machine_name,
            text,
            source,
        });
        Ok(entry)
    }
}
