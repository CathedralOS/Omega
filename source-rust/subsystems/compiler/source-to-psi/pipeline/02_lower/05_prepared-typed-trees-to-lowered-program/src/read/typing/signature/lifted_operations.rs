use super::*;

impl<'p> Converter<'p, '_> {
    /// Judges a machine whose body is one `Quotient::lift` or
    /// `Quotient::define`: an operation on a quotient given by an operation
    /// on its representatives.
    ///
    /// The operation has one answer per class only if it takes related
    /// representatives to related results, and it may be applied to a class
    /// only if what this machine requires gives what the operation requires
    /// of every representative. Each selected theorem must have proved
    /// exactly the statement that says so, which is recorded on its law for
    /// stage 06 to compare. Where `Quotient::lift` selects no transport
    /// theorem, and for `Quotient::define`, the second statement is owed
    /// here as a law of this machine, proved with no citation.
    ///
    /// Nothing is defined here. A term that applies the machine reads it as
    /// a definition (`lifted_function`).
    pub(super) fn lifted(&mut self, id: MachineId, lifted: &LiftedOperation) -> Checked<()> {
        if self
            .begin(
                id,
                false,
                "quotient operation that reaches itself through its theorems",
            )?
            .is_some()
        {
            return Ok(());
        }
        let outer = (
            std::mem::take(&mut self.callable_scope),
            std::mem::take(&mut self.held),
        );
        let read = self.read_lifted(id, lifted);
        (self.callable_scope, self.held) = outer;
        self.finish(id, false, read.map(|()| ((), Read::Lifted)))
    }

    /// An operation on a quotient as a definition, so that a term may
    /// apply it: the kernel's `lift` of the operation on representatives,
    /// at the class the machine takes. The operation is judged first, so
    /// its congruence theorem's statement is declared and sealed before the
    /// definition cites it.
    ///
    /// `lift` gives a function out of one quotient into a set, from a
    /// function on representatives that takes related values to equal
    /// results. So the operation must take one class, or two (`lift` out of
    /// the first of a `lift` out of the second, [`Self::lifted_pair`]),
    /// require nothing of its representatives (that needs the dependent
    /// eliminator), and return a class (the quotient is a set) or plain
    /// data (a set by Hedberg's theorem). Its congruence is then
    /// `respect`, through soundness when the result is a class.
    pub(super) fn lifted_function(
        &mut self,
        id: MachineId,
        lifted: &LiftedOperation,
    ) -> Checked<u32> {
        self.lifted(id, lifted)?;
        match self.begin(
            id,
            true,
            "operation lifted to a quotient that applies itself",
        )? {
            None => {}
            Some(Read::Function(entry)) => return Ok(entry),
            Some(_) => {
                return Err(reject_signature(
                    id,
                    "term that calls a machine with no result",
                ));
            }
        }
        let outer = (
            std::mem::take(&mut self.callable_scope),
            std::mem::take(&mut self.held),
        );
        let read = self.read_lifted_function(id, lifted);
        (self.callable_scope, self.held) = outer;
        self.finish(id, true, read.map(|entry| (entry, Read::Function(entry))))
    }

    pub(super) fn read_lifted_function(
        &mut self,
        id: MachineId,
        lifted: &LiftedOperation,
    ) -> Checked<u32> {
        let program = self.program;
        let LiftShape {
            operation,
            formals,
            classes,
            result,
            result_entry,
            result_class,
            defined,
            ..
        } = self.lift_shape(id, lifted)?;
        let private = program.machine_signature(operation)?;
        if !private.requires.is_empty() || !private.membership_requires.is_empty() {
            return Err(reject_signature(
                id,
                "term that applies an operation lifted to a quotient whose operation on \
                 representatives requires something of them",
            ));
        }
        // The class formals, each passed to every parameter that takes its
        // class: one, or two curried one inside the other.
        let mut taken: Vec<(u32, (u32, u32))> = Vec::new();
        let mut paired = 0;
        for (parameter, class) in classes.iter().enumerate() {
            let Some(class) = *class else {
                continue;
            };
            paired += 1;
            let LiftArgument::Formal(formal) = lifted.arguments[parameter] else {
                return Err(reject_signature(id, "quotient operation computes a class"));
            };
            if !taken.iter().any(|&(known, _)| known == formal) {
                taken.push((formal, class));
            }
        }
        if taken.is_empty() || taken.len() > 2 {
            return Err(reject_signature(
                id,
                "term that applies an operation lifted to a quotient that takes other than \
                 one or two classes",
            ));
        }
        // The fibers of `lift` must be a set.
        let sets = match result_class {
            Some((carrier, relation)) => {
                let family = self.family(carrier, relation);
                family.law(
                    &mut self.signature.arena,
                    mathematical_kernel::QUOTIENT_SET,
                    Vec::new(),
                    &[],
                )
            }
            None => match &self.signature.entries[result_entry as usize].kind {
                SignatureEntryKind::Data { shape, .. } => {
                    let shape = shape.clone();
                    shape
                        .is_set(&mut self.signature.arena, result_entry)
                        .ok_or_else(|| {
                            reject_signature(
                                id,
                                "term that applies an operation lifted to a quotient whose result \
                                 is data with a payload",
                            )
                        })?
                }
                _ => {
                    return Err(reject_signature(
                        id,
                        "term that applies an operation lifted to a quotient whose result is \
                         neither a class nor data",
                    ));
                }
            },
        };
        // The congruence theorem: for two representatives of the class and
        // one value of each other argument, from related representatives
        // alone, related (or equal) results. Stage 06 checks that it states
        // exactly that (`seal`), and the kernel checks this definition's
        // use of it.
        let congruence = self.selected(id, lifted.congruence)?;
        let &[law] = self.laws(congruence)?.as_slice() else {
            return Err(reject_signature(
                congruence,
                "congruence theorem of a quotient operation that states other than one law",
            ));
        };
        let stated = &self.signature.laws[law as usize];
        let pointwise = self
            .pointwise_laws
            .iter()
            .find(|&&(known, _)| known == law)
            .map(|&(_, entry)| entry);
        if pointwise.is_none() && stated.premises.len() != paired {
            return Err(reject_signature(
                congruence,
                "congruence theorem of a quotient operation that requires more than related \
                 representatives",
            ));
        }
        let statement = pointwise.unwrap_or(stated.statement);
        let result_level = self
            .type_level(result_entry)
            .ok_or_else(|| foreign_signature(id, "quotient lift result has no type universe"))?;
        if let &[first, second] = taken.as_slice() {
            let term = self.lifted_pair(
                id,
                lifted,
                &formals,
                &classes,
                [first, second],
                (result, sets, result_class, result_level),
                defined,
                statement,
            )?;
            return self.push_lifted(id, &formals, result, term);
        }
        let (taken, (carrier, relation)) = taken[0];
        let family = self.family(carrier, relation);

        // Under the machine's formals and `under` binders more: each
        // formal's value, and the representative `representative` of the
        // class formal.
        let count = formals.len() as u32;
        let at =
            |converter: &mut Self, under: u32, representative: u32| -> Checked<Vec<TermHandle>> {
                let values: Vec<_> = (0..count)
                    .map(|formal| converter.variable(count - 1 - formal + under))
                    .collect();
                let mut representatives = vec![None; formals.len()];
                representatives[taken as usize] = Some(converter.variable(representative));
                converter.lift_actuals(id, lifted, &classes, &values, &representatives)
            };
        let apply = |converter: &mut Self, arguments: &[TermHandle]| {
            let function = converter.constant(defined);
            converter
                .signature
                .arena
                .apply_arguments(function, arguments)
        };
        let carrier_type = self.constant(carrier);
        // `f = λ a. F(..)`, or the class of that when the result is one.
        let at_a = at(self, 1, 0)?;
        let mut value = apply(self, &at_a);
        if let Some((carrier, relation)) = result_class {
            let result_family = self.family(carrier, relation);
            value = result_family.project(&mut self.signature.arena, value);
        }
        let f = self.signature.arena.insert(Term::Lambda {
            domain: carrier_type,
            body: value,
        });
        // `respect = λ a b (r: R a b). ..`: the congruence at `a` and `b`
        // for each class, the other arguments as passed, and `r` for each
        // class.
        let (at_left, at_right) = (at(self, 3, 2)?, at(self, 3, 1)?);
        let mut cited = Vec::with_capacity(classes.len() + paired + paired);
        for (parameter, class) in classes.iter().enumerate() {
            cited.push(at_left[parameter]);
            if class.is_some() {
                cited.push(at_right[parameter]);
            }
        }
        for _ in 0..paired {
            cited.push(self.variable(0));
        }
        let theorem = self.constant(statement);
        let mut respected = self.signature.arena.apply_arguments(theorem, &cited);
        if let Some((carrier, relation)) = result_class {
            let (left, right) = (apply(self, &at_left), apply(self, &at_right));
            let result_family = self.family(carrier, relation);
            respected = result_family.sound(&mut self.signature.arena, left, right, respected);
        }
        let related = {
            let relation = self.constant(relation);
            let (a, b) = (self.variable(1), self.variable(0));
            self.signature.arena.apply_arguments(relation, &[a, b])
        };
        let mut respect = respected;
        for domain in [related, carrier_type, carrier_type] {
            respect = self.signature.arena.insert(Term::Lambda {
                domain,
                body: respect,
            });
        }
        let lift = family.law(
            &mut self.signature.arena,
            mathematical_kernel::QUOTIENT_LIFT,
            vec![result_level],
            &[result, sets, f, respect],
        );
        let class = self.variable(count - 1 - taken);
        let term = self.signature.arena.apply_arguments(lift, &[class]);
        self.push_lifted(id, &formals, result, term)
    }

    /// Declares the definition of a lifted operation: `term`, under the
    /// machine's formals, closed by a lambda for each.
    pub(super) fn push_lifted(
        &mut self,
        id: MachineId,
        formals: &[(TermHandle, u32)],
        result: TermHandle,
        mut term: TermHandle,
    ) -> Checked<u32> {
        let program = self.program;
        let mut ty = result;
        for &(domain, _) in formals.iter().rev() {
            term = self
                .signature
                .arena
                .insert(Term::Lambda { domain, body: term });
            ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: ty,
            });
        }
        let symbol = program.machine_symbol(id)?;
        index(id, self.signature.declarations.len() + 1)?;
        let name = self.name(symbol);
        Ok(self.push(
            Declaration::definition(0, ty, term),
            SignatureEntryKind::Function {
                machine: symbol,
                cases: None,
            },
            name,
        ))
    }

    /// An operation that takes two classes, as the kernel's `lift` out of
    /// the first of an operation that lifts out of the second.
    ///
    /// With the first class's representative `a` fixed, the inner operation
    /// `g a = λ b. F(a, b)` respects the second relation by the congruence
    /// theorem at `a` and `a` (by the first relation's reflexivity). The
    /// outer operation `λ a. lift (g a) y` respects the first relation:
    /// for related `a` and `a'`, `lift (g a)` and `lift (g a')` agree at
    /// every class of the second quotient (`QUOTIENT_UNIQUE`), since at the
    /// class of `b` both compute (`QUOTIENT_LIFT_BETA`) to results the
    /// congruence theorem at `b` and `b` relates.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lifted_pair(
        &mut self,
        id: MachineId,
        lifted: &LiftedOperation,
        formals: &[(TermHandle, u32)],
        classes: &[Option<(u32, u32)>],
        [
            (outer, (outer_carrier, outer_relation)),
            (inner, (inner_carrier, inner_relation)),
        ]: [(u32, (u32, u32)); 2],
        (result, sets, result_class, result_level): (
            TermHandle,
            TermHandle,
            Option<(u32, u32)>,
            Level,
        ),
        defined: u32,
        statement: u32,
    ) -> Checked<TermHandle> {
        let count = formals.len() as u32;
        let reflexive = |converter: &Self, carrier: u32, relation: u32| {
            converter
                .signature
                .entries
                .iter()
                .find_map(|entry| match entry.kind {
                    SignatureEntryKind::Quotient {
                        carrier: known,
                        relation: by,
                        laws,
                        ..
                    } if known == carrier && by == relation => Some(laws[1]),
                    _ => None,
                })
                .ok_or_else(|| {
                    foreign_signature(id, "quotient operation over a class with no quotient")
                })
        };
        let (outer_reflexive, inner_reflexive) = (
            reflexive(self, outer_carrier, outer_relation)?,
            reflexive(self, inner_carrier, inner_relation)?,
        );
        let outer_family = self.family(outer_carrier, outer_relation);
        let inner_family = self.family(inner_carrier, inner_relation);
        let level = || vec![result_level.clone()];

        // The operation's arguments under the formals and `depth` binders
        // more, with representatives `a` and `b` of the two classes.
        let actuals = |converter: &mut Self, depth: u32, a: u32, b: u32| {
            let values: Vec<_> = (0..count)
                .map(|formal| converter.variable(count - 1 - formal + depth))
                .collect();
            let mut representatives = vec![None; formals.len()];
            representatives[outer as usize] = Some(converter.variable(a));
            representatives[inner as usize] = Some(converter.variable(b));
            converter.lift_actuals(id, lifted, classes, &values, &representatives)
        };
        let raw = |converter: &mut Self, arguments: &[TermHandle]| {
            let function = converter.constant(defined);
            converter
                .signature
                .arena
                .apply_arguments(function, arguments)
        };
        let value = |converter: &mut Self, arguments: &[TermHandle]| {
            let mut value = raw(converter, arguments);
            if let Some((carrier, relation)) = result_class {
                let family = converter.family(carrier, relation);
                value = family.project(&mut converter.signature.arena, value);
            }
            value
        };
        // The congruence theorem from `left` to `right`, with evidence
        // `outer_evidence` for the first class and `inner_evidence` for the
        // second: an identity of the results.
        let congruence = |converter: &mut Self,
                          left: &[TermHandle],
                          right: &[TermHandle],
                          outer_evidence: TermHandle,
                          inner_evidence: TermHandle| {
            let mut cited = Vec::with_capacity(classes.len() * 3);
            for (parameter, class) in classes.iter().enumerate() {
                cited.push(left[parameter]);
                if class.is_some() {
                    cited.push(right[parameter]);
                }
            }
            for (parameter, class) in classes.iter().enumerate() {
                if class.is_some() {
                    cited.push(match lifted.arguments[parameter] {
                        LiftArgument::Formal(formal) if formal == outer => outer_evidence,
                        _ => inner_evidence,
                    });
                }
            }
            let theorem = converter.constant(statement);
            let mut respected = converter.signature.arena.apply_arguments(theorem, &cited);
            if let Some((carrier, relation)) = result_class {
                let (left, right) = (raw(converter, left), raw(converter, right));
                let family = converter.family(carrier, relation);
                respected = family.sound(&mut converter.signature.arena, left, right, respected);
            }
            respected
        };
        let lambda = |converter: &mut Self, domain: TermHandle, body: TermHandle| {
            converter
                .signature
                .arena
                .insert(Term::Lambda { domain, body })
        };
        let related = |converter: &mut Self, relation: u32| {
            let relation = converter.constant(relation);
            let (left, right) = (converter.variable(1), converter.variable(0));
            converter
                .signature
                .arena
                .apply_arguments(relation, &[left, right])
        };
        // `g a = λ b. F(a, b)` and its congruence `λ b b' r. ..`, under
        // `depth` binders with the first representative at `a`.
        let inner_parts = |converter: &mut Self, depth: u32, a: u32| -> Checked<[TermHandle; 2]> {
            let inner_type = converter.constant(inner_carrier);
            let at = actuals(converter, depth + 1, a + 1, 0)?;
            let body = value(converter, &at);
            let operation = lambda(converter, inner_type, body);
            let left = actuals(converter, depth + 3, a + 3, 2)?;
            let right = actuals(converter, depth + 3, a + 3, 1)?;
            let reflexive = converter.constant(outer_reflexive);
            let representative = converter.variable(a + 3);
            let reflexive = converter
                .signature
                .arena
                .apply_arguments(reflexive, &[representative]);
            let evidence = converter.variable(0);
            let mut respect = congruence(converter, &left, &right, reflexive, evidence);
            let related = related(converter, inner_relation);
            for domain in [related, inner_type, inner_type] {
                respect = lambda(converter, domain, respect);
            }
            Ok([operation, respect])
        };
        // `lift (g a)`, a function out of the second quotient.
        let inner_section = |converter: &mut Self, depth: u32, a: u32| -> Checked<TermHandle> {
            let [operation, respect] = inner_parts(converter, depth, a)?;
            Ok(inner_family.law(
                &mut converter.signature.arena,
                mathematical_kernel::QUOTIENT_LIFT,
                level(),
                &[result, sets, operation, respect],
            ))
        };
        // Its point computation at the class of `b`.
        let inner_point =
            |converter: &mut Self, depth: u32, a: u32, b: u32| -> Checked<TermHandle> {
                let [operation, respect] = inner_parts(converter, depth, a)?;
                let representative = converter.variable(b);
                Ok(inner_family.law(
                    &mut converter.signature.arena,
                    mathematical_kernel::QUOTIENT_LIFT_BETA,
                    level(),
                    &[result, sets, operation, respect, representative],
                ))
            };
        let inner_class =
            |converter: &mut Self, depth: u32| converter.variable(count - 1 - inner + depth);

        // `λ a. lift (g a) y`.
        let outer_type = self.constant(outer_carrier);
        let section = inner_section(self, 1, 0)?;
        let class = inner_class(self, 1);
        let body = self.signature.arena.apply_arguments(section, &[class]);
        let operation = lambda(self, outer_type, body);

        // `λ a a' r. unique (λ_. B) (λ_. setB) (lift (g a)) (lift (g a')) h y`
        // with `h = λ b. lift_beta(g a, b) · congruence · lift_beta(g a', b)⁻¹`.
        let (a, a_prime, evidence, b) = (3, 2, 1, 0);
        let inner_type = self.constant(inner_carrier);
        let representative = self.variable(b);
        let projected = inner_family.project(&mut self.signature.arena, representative);
        let left_section = inner_section(self, 4, a)?;
        let right_section = inner_section(self, 4, a_prime)?;
        let left_class = self
            .signature
            .arena
            .apply_arguments(left_section, &[projected]);
        let right_class = self
            .signature
            .arena
            .apply_arguments(right_section, &[projected]);
        let left_actuals = actuals(self, 4, a, b)?;
        let right_actuals = actuals(self, 4, a_prime, b)?;
        let left_value = value(self, &left_actuals);
        let right_value = value(self, &right_actuals);
        let outer_evidence = self.variable(evidence);
        let reflexive = self.constant(inner_reflexive);
        let representative = self.variable(b);
        let inner_evidence = self
            .signature
            .arena
            .apply_arguments(reflexive, &[representative]);
        let step = congruence(
            self,
            &left_actuals,
            &right_actuals,
            outer_evidence,
            inner_evidence,
        );
        let right_point = inner_point(self, 4, a_prime, b)?;
        let back = outer_family.identity_law(
            &mut self.signature.arena,
            mathematical_kernel::QUOTIENT_ID_SYM,
            result_level.clone(),
            &[result, right_class, right_value, right_point],
        );
        let across = outer_family.identity_law(
            &mut self.signature.arena,
            mathematical_kernel::QUOTIENT_ID_TRANS,
            result_level.clone(),
            &[result, left_value, right_value, right_class, step, back],
        );
        let left_point = inner_point(self, 4, a, b)?;
        let agrees = outer_family.identity_law(
            &mut self.signature.arena,
            mathematical_kernel::QUOTIENT_ID_TRANS,
            result_level.clone(),
            &[
                result,
                left_class,
                left_value,
                right_class,
                left_point,
                across,
            ],
        );
        let agrees = lambda(self, inner_type, agrees);
        let inner_quotient = inner_family.quotient(&mut self.signature.arena);
        let family = lambda(self, inner_quotient, result);
        let fibers = lambda(self, inner_quotient, sets);
        let left_section = inner_section(self, 3, 2)?;
        let right_section = inner_section(self, 3, 1)?;
        let class = inner_class(self, 3);
        let mut respect = inner_family.law(
            &mut self.signature.arena,
            mathematical_kernel::QUOTIENT_UNIQUE,
            level(),
            &[family, fibers, left_section, right_section, agrees, class],
        );
        let related = related(self, outer_relation);
        // The statement it proves: for related `a` and `a'`, the outer
        // operation agrees at them.
        let left = self.signature.arena.apply_arguments(left_section, &[class]);
        let right = self
            .signature
            .arena
            .apply_arguments(right_section, &[class]);
        let mut statement = self.signature.arena.insert(Term::Id {
            ty: result,
            left,
            right,
        });
        for domain in [related, outer_type, outer_type] {
            respect = lambda(self, domain, respect);
            statement = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: statement,
            });
        }
        // Declared on its own, closed over the formals, so that the kernel
        // checks it once and a goal compares the definition by its name.
        for &(domain, _) in formals.iter().rev() {
            respect = lambda(self, domain, respect);
            statement = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: statement,
            });
        }
        let symbol = self.program.machine_symbol(id)?;
        index(id, self.signature.declarations.len() + 1)?;
        let name = format!("{}::respects", self.name(symbol));
        let proof = self.push(
            Declaration::definition(0, statement, respect),
            SignatureEntryKind::Proof { machine: symbol },
            name,
        );
        let proof = self.constant(proof);
        let arguments: Vec<_> = (0..count)
            .map(|formal| self.variable(count - 1 - formal))
            .collect();
        let respect = self.signature.arena.apply_arguments(proof, &arguments);
        let lift = outer_family.law(
            &mut self.signature.arena,
            mathematical_kernel::QUOTIENT_LIFT,
            level(),
            &[result, sets, operation, respect],
        );
        let class = self.variable(count - 1 - outer);
        Ok(self.signature.arena.apply_arguments(lift, &[class]))
    }

    pub(super) fn lifted_operation(&self, id: MachineId) -> Option<&'p LiftedOperation> {
        let program = self.program;
        program
            .lifted_operations
            .iter()
            .find(|(machine, _)| *machine == id)
            .map(|(_, lifted)| lifted)
    }

    /// The machine a quotient operation selects, by its symbol.
    pub(super) fn selected(&self, id: MachineId, symbol: SymbolHandle) -> Checked<MachineId> {
        self.program
            .symbols
            .iter()
            .find(|(_, known)| **known == symbol)
            .map(|(machine, _)| machine)
            .ok_or_else(|| {
                foreign_signature(id, "quotient operation selects a machine that was not read")
            })
    }

    /// How an operation on a quotient passes its formals to the operation
    /// on representatives, and which of the types on either side are
    /// classes of which.
    pub(super) fn lift_shape(
        &mut self,
        id: MachineId,
        lifted: &LiftedOperation,
    ) -> Checked<LiftShape> {
        let program = self.program;
        let operation = self.selected(id, lifted.representative)?;
        let public = program.machine_signature(id)?;
        let private = program.machine_signature(operation)?;
        if !public.ensures.is_empty() || public.has_structural_guarantees() {
            return Err(reject_signature(
                id,
                "quotient operation that states a guarantee of its own",
            ));
        }
        let formals = self.formals(id)?;
        let parameters = self.formals(operation)?;
        if lifted.arguments.len() != parameters.len() {
            return Err(reject_signature(
                id,
                "quotient operation with the wrong number of arguments",
            ));
        }
        // When each formal goes to exactly one parameter as it is, every
        // clause of either machine can be stated for the other: a transport
        // theorem and `Quotient::define` need that.
        let mut receives = vec![None; formals.len()];
        let mut bijective = true;
        for (parameter, argument) in lifted.arguments.iter().enumerate() {
            match argument {
                &LiftArgument::Formal(formal) => {
                    let received = receives.get_mut(formal as usize).ok_or_else(|| {
                        foreign_signature(id, "quotient operation lost one of its formals")
                    })?;
                    bijective &= received.replace(parameter).is_none();
                }
                LiftArgument::Computed(_) => bijective = false,
            }
        }
        let receives = receives
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .filter(|_| bijective);
        if lifted.define
            && (receives.is_none()
                || lifted.arguments.iter().enumerate().any(|(parameter, argument)| {
                    !matches!(argument, &LiftArgument::Formal(formal) if formal == parameter as u32)
                }))
        {
            return Err(reject_signature(
                id,
                "`Quotient::define` that does not pass each formal in its place",
            ));
        }
        // What a type of this machine is to the type the operation has in
        // its place: the same type, or a quotient of it by this relation.
        let class = |converter: &Self, outer: u32, inner: u32| -> Checked<Option<(u32, u32)>> {
            if outer == inner {
                return Ok(None);
            }
            match converter.signature.entries[outer as usize].kind {
                SignatureEntryKind::Quotient {
                    carrier, relation, ..
                } if carrier == inner => Ok(Some((carrier, relation))),
                _ => Err(reject_signature(
                    id,
                    "quotient operation whose representative takes or returns another type",
                )),
            }
        };
        let mut classes = Vec::with_capacity(parameters.len());
        for (parameter, argument) in lifted.arguments.iter().enumerate() {
            let outer = match argument {
                &LiftArgument::Formal(formal) => {
                    formals
                        .get(formal as usize)
                        .ok_or_else(|| {
                            foreign_signature(id, "quotient operation lost one of its formals")
                        })?
                        .1
                }
                LiftArgument::Computed(value) => {
                    let value_type = value.result.ok_or_else(|| {
                        reject_signature(
                            id,
                            "computed argument of a quotient operation with no value",
                        )
                    })?;
                    let (_, entry) = self.ty(id, value_type)?;
                    if entry != parameters[parameter].1 {
                        return Err(reject_signature(
                            id,
                            "computed argument of a quotient operation that is no value of its \
                             parameter's type: a class is passed only as a formal",
                        ));
                    }
                    entry
                }
            };
            classes.push(class(self, outer, parameters[parameter].1)?);
        }
        let (result, result_entry) = self.ty(
            id,
            public
                .result
                .ok_or_else(|| reject_signature(id, "quotient operation without a result"))?,
        )?;
        let (_, value_entry) = self.ty(
            operation,
            private.result.ok_or_else(|| {
                reject_signature(id, "quotient operation over a machine with no result")
            })?,
        )?;
        let result_class = class(self, result_entry, value_entry)?;
        let defined = self.function(operation)?;
        Ok(LiftShape {
            operation,
            formals,
            parameters,
            receives,
            classes,
            result,
            result_entry,
            result_class,
            defined,
        })
    }

    pub(super) fn read_lifted(&mut self, id: MachineId, lifted: &LiftedOperation) -> Checked<()> {
        let program = self.program;
        let LiftShape {
            operation,
            formals,
            parameters,
            receives,
            classes,
            result,
            result_class,
            defined,
            ..
        } = self.lift_shape(id, lifted)?;
        let public = program.machine_signature(id)?;
        let private = program.machine_signature(operation)?;
        let name = self.name(lifted.representative);

        // The theorems are stated for two representatives of every class
        // and one value of every other argument, in the operation's order.
        let paired = classes.iter().any(Option::is_some);
        let count: u32 = classes
            .iter()
            .map(|class| if class.is_some() { 2 } else { 1 })
            .sum();
        let mut binders = Vec::with_capacity(count as usize);
        let (mut left, mut right) = (
            Vec::with_capacity(classes.len()),
            Vec::with_capacity(classes.len()),
        );
        for (class, &(ty, _)) in classes.iter().zip(&parameters) {
            let first = self.variable(count - 1 - binders.len() as u32);
            binders.push(ty);
            left.push(first);
            if class.is_some() {
                let second = self.variable(count - 1 - binders.len() as u32);
                binders.push(ty);
                right.push(second);
            } else {
                right.push(first);
            }
        }
        let sides: &[&[TermHandle]] = if paired { &[&left, &right] } else { &[&left] };
        // What the operation requires of each side's representatives.
        self.held.clear();
        let mut legal = Vec::with_capacity(sides.len() * private.requires.len());
        for side in sides {
            for clause in &private.requires {
                let premise = self.equality(operation, clause, side, None)?;
                legal.push(premise);
                self.held.push(HeldPremise {
                    ty: premise,
                    proof: None,
                });
            }
        }
        // Congruence: related arguments, both calls legal, related results.
        let mut premises = Vec::with_capacity(classes.len() + legal.len());
        for (parameter, class) in classes.iter().enumerate() {
            if let &Some((_, relation)) = class {
                let related = self.constant(relation);
                premises.push(
                    self.signature
                        .arena
                        .apply_arguments(related, &[left[parameter], right[parameter]]),
                );
            }
        }
        premises.extend(&legal);
        let function = self.constant(defined);
        let values = [
            self.signature.arena.apply_arguments(function, &left),
            self.signature.arena.apply_arguments(function, &right),
        ];
        let goal = match result_class {
            Some((_, relation)) => {
                let related = self.constant(relation);
                self.signature.arena.apply_arguments(related, &values)
            }
            None => self.signature.arena.insert(Term::Id {
                ty: result,
                left: values[0],
                right: values[1],
            }),
        };
        let own = self.name(program.machine_symbol(id)?);
        let congruence = self.selected(id, lifted.congruence)?;
        let &[law] = self.theorem(id, congruence)?.as_slice() else {
            return Err(reject_signature(
                congruence,
                "congruence theorem of a quotient operation that states other than one law",
            ));
        };
        self.seal(
            congruence,
            law,
            &binders,
            &premises,
            goal,
            format!(
                "the proved equality is not the congruence `{own}` needs: from related \
                 arguments and what `{name}` requires of each, related results of `{name}`"
            ),
        )?;

        // What this machine requires, stated of `values`, one term per
        // formal (a class for a class formal).
        let required = |converter: &mut Self, values: &[TermHandle]| -> Checked<Vec<TermHandle>> {
            let mut clauses = Vec::with_capacity(public.requires.len());
            for clause in &public.requires {
                let premise = converter.equality(id, clause, values, None)?;
                clauses.push(premise);
                converter.held.push(HeldPremise {
                    ty: premise,
                    proof: None,
                });
            }
            Ok(clauses)
        };
        if let Some(transport) = lifted.transport {
            // Transport: what this machine requires of both sides gives
            // each thing the operation requires, in the same order. It is
            // stated over the congruence's binders, so each formal must
            // reach exactly one of them.
            let Some(receives) = &receives else {
                return Err(reject_signature(
                    id,
                    "transport theorem of a quotient operation that computes, repeats or leaves \
                     out an argument: such a lift owes its transport itself",
                ));
            };
            self.held.clear();
            let mut premises = Vec::with_capacity(sides.len() * public.requires.len());
            let mut values = Vec::with_capacity(receives.len());
            for side in sides {
                values.clear();
                for &parameter in receives {
                    values.push(match classes[parameter] {
                        Some((carrier, relation)) => {
                            let family = self.family(carrier, relation);
                            family.project(&mut self.signature.arena, side[parameter])
                        }
                        None => side[parameter],
                    });
                }
                premises.extend(required(self, &values)?);
            }
            let transport = self.selected(id, transport)?;
            let laws = self.theorem(id, transport)?;
            if laws.len() != legal.len() {
                return Err(reject_signature(
                    transport,
                    "transport theorem of a quotient operation that does not state each thing its representative requires, for each side",
                ));
            }
            let message = format!(
                "the proved equality is not the transport `{own}` needs: from what \
                 `{own}` requires of each class, what `{name}` requires of its \
                 representative"
            );
            for (law, &goal) in laws.into_iter().zip(&legal) {
                self.seal(transport, law, &binders, &premises, goal, message.clone())?;
            }
            return Ok(());
        }
        // No transport theorem: the same, for one representative of each
        // class formal and every other formal as it is, owed here.
        // `Quotient::define` owes the converse too.
        let count = formals.len() as u32;
        let mut context = Vec::with_capacity(formals.len());
        let mut values = Vec::with_capacity(formals.len());
        let mut representatives = Vec::with_capacity(formals.len());
        for (formal, &(ty, entry)) in formals.iter().enumerate() {
            let variable = self.variable(count - 1 - formal as u32);
            match self.signature.entries[entry as usize].kind {
                SignatureEntryKind::Quotient {
                    carrier, relation, ..
                } => {
                    context.push(self.constant(carrier));
                    let family = self.family(carrier, relation);
                    values.push(family.project(&mut self.signature.arena, variable));
                    representatives.push(Some(variable));
                }
                _ => {
                    context.push(ty);
                    values.push(variable);
                    representatives.push(None);
                }
            }
        }
        self.held.clear();
        let asked = required(self, &values)?;
        let actuals = self.lift_actuals(id, lifted, &classes, &values, &representatives)?;
        let mut needed = Vec::with_capacity(private.requires.len());
        for clause in &private.requires {
            let premise = self.equality(operation, clause, &actuals, None)?;
            needed.push(premise);
            self.held.push(HeldPremise {
                ty: premise,
                proof: None,
            });
        }
        if !needed.is_empty() {
            let needed_message = format!("what `{name}` requires of a representative");
            for &goal in &needed {
                self.owe(id, &context, &asked, goal, needed_message.clone())?;
            }
        }
        if lifted.define && !asked.is_empty() {
            let define_message = format!("what `{own}` requires, from what `{name}` requires");
            for &goal in &asked {
                self.owe(id, &context, &needed, goal, define_message.clone())?;
            }
        }
        Ok(())
    }

    /// The term each parameter of the operation on representatives
    /// receives: a formal's value as it is, or a class formal's
    /// representative where the parameter takes one, or a computed
    /// argument read over the formals' `values`.
    pub(super) fn lift_actuals(
        &mut self,
        id: MachineId,
        lifted: &LiftedOperation,
        classes: &[Option<(u32, u32)>],
        values: &[TermHandle],
        representatives: &[Option<TermHandle>],
    ) -> Checked<Vec<TermHandle>> {
        let has_computed = lifted
            .arguments
            .iter()
            .any(|argument| matches!(argument, LiftArgument::Computed(_)));
        let (slots, aliases) = if has_computed {
            (
                values
                    .iter()
                    .map(|&term| {
                        Some(Bound {
                            term,
                            field: None,
                            applied: None,
                        })
                    })
                    .collect(),
                (0..values.len()).collect(),
            )
        } else {
            (Vec::new(), Vec::new())
        };
        let scope = Scope {
            slots: &slots,
            aliases: &aliases,
            case: None,
            recursion: None,
            depth: 0,
            induction: false,
            value: None,
        };
        let mut actuals = Vec::with_capacity(lifted.arguments.len());
        for (parameter, argument) in lifted.arguments.iter().enumerate() {
            actuals.push(match argument {
                &LiftArgument::Formal(formal) => {
                    let formal = formal as usize;
                    match classes[parameter] {
                        Some(_) => {
                            representatives
                                .get(formal)
                                .copied()
                                .flatten()
                                .ok_or_else(|| {
                                    foreign_signature(
                                        id,
                                        "quotient operation lost a class's representative",
                                    )
                                })?
                        }
                        None => *values.get(formal).ok_or_else(|| {
                            foreign_signature(id, "quotient operation lost one of its formals")
                        })?,
                    }
                }
                LiftArgument::Computed(value) => self.expression(id, value, &scope)?.term,
            });
        }
        Ok(actuals)
    }
}
