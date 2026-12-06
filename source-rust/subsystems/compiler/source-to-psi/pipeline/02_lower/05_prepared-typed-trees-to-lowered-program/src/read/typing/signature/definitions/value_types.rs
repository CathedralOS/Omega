use super::*;

impl<'p> Converter<'p, '_> {
    /// A record with no cases whose fields are all mathematical data, as the
    /// product of their types.
    pub(super) fn product(&mut self, id: MachineId, record: StructuralTypeId) -> Checked<u32> {
        let program = self.program;
        let declared = program.record_type(id, record)?;
        let source = program.record_source(id, record)?;
        if declared.fields().is_empty() || !declared.cases().is_empty() {
            return Err(reject_signature(
                id,
                "mathematical declaration over a type other than data that contains itself \
                 or a record of such data",
            ));
        }
        let mut fields = Vec::with_capacity(declared.fields().len());
        let mut record_level = Level::Constant(0);
        for field in declared.fields() {
            let (domain, level) =
                self.record_field_domain(id, field.value_type, &source.fields, &fields, false)?;
            fields.push(domain);
            record_level = record_level.maximum(level);
        }
        let (&last, before) = fields.split_last().expect("checked not empty");
        let mut ty = last;
        // Each domain was read under its preceding fields, so a variable
        // already names its binder in this right-nested dependent pair.
        for &domain in before.iter().rev() {
            ty = self.signature.arena.insert(Term::Sigma {
                domain,
                codomain: ty,
            });
        }
        // A strict predicate contributes its checked proof to the record,
        // boxed into Type. Ordinary relevant fields retain their own identity.
        let mut constraints = Vec::new();
        if declared
            .requires
            .iter()
            .any(|clause| matches!(clause, Proposition::Squash(_)))
        {
            let payload = self.variable(0);
            let values: Vec<_> = (0..fields.len())
                .map(|at| {
                    self.signature
                        .arena
                        .tuple_component(payload, at, fields.len())
                })
                .collect();
            let inputs = self.record_inputs(id, record, payload, &values)?;
            let outer = (
                std::mem::take(&mut self.held),
                std::mem::take(&mut self.callable_scope),
                std::mem::take(&mut self.bound_values),
            );
            let read: Checked<()> = (|| {
                for clause in &declared.requires {
                    if matches!(clause, Proposition::Squash(_)) {
                        let condition = self.equality_at(id, clause, &[], None, &inputs)?;
                        constraints.push(self.signature.arena.insert(Term::Box { ty: condition }));
                    }
                }
                Ok(())
            })();
            (self.held, self.callable_scope, self.bound_values) = outer;
            read?;
        }
        if let Some(codomain) = self.signature.arena.product_type(&constraints) {
            record_level = record_level.maximum(self.domain_level(id, 0, &[ty], codomain)?);
            ty = self.signature.arena.insert(Term::Sigma {
                domain: ty,
                codomain,
            });
        }
        index(id, self.signature.declarations.len() + 1)?;
        let universe = self
            .signature
            .arena
            .insert(Term::Sort(Sort::Type(record_level)));
        let name = self.name(source.declaration);
        let entry = self.push(
            Declaration::definition(0, universe, ty),
            SignatureEntryKind::Record {
                declaration: source.declaration,
                fields,
                strict_conditions: constraints.len(),
                type_identity: declared.identity.clone(),
            },
            name,
        );
        self.data.push((record, entry));
        Ok(entry)
    }

    /// A field's type may refer to a type witness stored in an earlier field,
    /// including when it occurs in a stored function's domain or result.
    pub(super) fn record_field_domain(
        &mut self,
        id: MachineId,
        value: ValueType,
        names: &[SymbolHandle],
        previous: &[TermHandle],
        callable_operand: bool,
    ) -> Checked<(TermHandle, Level)> {
        let program = self.program;
        if program.logical_parameter(value).is_some() {
            // The placeholder record for a rigid type has no fields. Its
            // mathematical domain is the type bound by the enclosing law.
            let (domain, _) = self.ty(id, value)?;
            return Ok((domain, Level::Constant(0)));
        }
        let arena = &mut self.signature.arena;
        if let ValueType::Record(record, ..) = value {
            if callable_operand && value != ValueType::record(record) {
                return Err(reject_signature(
                    id,
                    "callable argument outside the plain mathematical carrier",
                ));
            }
            if let Some((domain, _)) = program
                .mathematical_fields
                .iter()
                .find(|(_, ty)| *ty == record)
            {
                use crate::read::mathematics::FieldDomain;
                return match *domain {
                    FieldDomain::Universe(n) => {
                        let level = Level::Constant(n);
                        let sort = arena.insert(Term::Sort(Sort::Type(level.clone())));
                        Ok((
                            sort,
                            level.successor().ok_or_else(|| {
                                reject_signature(id, "record universe level overflow")
                            })?,
                        ))
                    }
                    FieldDomain::Witness(symbol) => {
                        let (at, domain) = names
                            .iter()
                            .zip(previous)
                            .enumerate()
                            .find_map(|(at, (&field, &domain))| {
                                (field == symbol).then_some((at, domain))
                            })
                            .ok_or_else(|| {
                                reject_signature(
                                    id,
                                    "field type must be an earlier type in this record",
                                )
                            })?;
                        let Term::Sort(Sort::Type(level)) = arena.get(domain) else {
                            return Err(reject_signature(
                                id,
                                "dependent field names a value outside a type universe",
                            ));
                        };
                        Ok((self.variable(index(id, previous.len() - 1 - at)?), level))
                    }
                };
            }
            if callable_operand {
                let source = program.record_source(id, record)?;
                if !program
                    .typed
                    .unique_data_definition_by_symbol(source.declaration)
                    .is_some_and(|data| {
                        data.requires_facts.is_empty() && program.is_mathematical_data(data)
                    })
                {
                    return Err(reject_signature(
                        id,
                        "callable argument outside the plain mathematical carrier",
                    ));
                }
            }
            let entry = self.data(id, record)?;
            let declared_ty = self.signature.declarations[entry as usize].ty;
            let Term::Sort(Sort::Type(level)) = self.signature.arena.get(declared_ty) else {
                return Err(foreign_signature(
                    id,
                    "record field declaration is not a type",
                ));
            };
            return Ok((self.constant(entry), level));
        }
        if !callable_operand
            && let ValueType::Scalar(integer @ ScalarType::Integer(_), _) = value
            && value == ValueType::plain(integer)
        {
            let (domain, _) = self.value_ty(id, value)?;
            return Ok((domain, Level::Constant(0)));
        }
        let ValueType::Scalar(ScalarType::Callable(contract), _) = value else {
            return Err(reject_signature(
                id,
                "record field or callable operand outside the mathematical stratum",
            ));
        };
        let row = program.callables.contracts.get(contract).ok_or_else(|| {
            foreign_signature(id, "mathematical argument lost its callable contract")
        })?;
        let signature = &row.signature;
        if !signature.requires.is_empty()
            || !signature.erased.is_empty()
            || !signature.borrowed.is_empty()
            || signature.crashes != crate::body::CrashCeiling::DeclaredNone
            || !row.envelope.service_reach.is_empty()
            || !row.envelope.invocations.is_empty()
            || row.envelope.blocks
            || row.envelope.suspends
            || !matches!(&row.envelope.termination,
                terminal_psi::TerminalCallableTermination::Terminates { premises } if premises.is_empty())
        {
            return Err(reject_signature(
                id,
                "callable argument without an unconditional mathematical denotation",
            ));
        }
        let result = signature
            .result
            .ok_or_else(|| reject_signature(id, "mathematical stored callable without a result"))?;
        if signature.parameters.is_empty() {
            return Err(reject_signature(
                id,
                "mathematical stored callable without a parameter",
            ));
        }
        let (mut body, mut level) = self.record_field_domain(id, result, names, previous, true)?;
        for &parameter in signature.parameters.iter().rev() {
            let (domain, argument_level) =
                self.record_field_domain(id, parameter, names, previous, true)?;
            let codomain = shift(&mut self.signature.arena, body, 0, 1);
            body = self.signature.arena.insert(Term::Pi { domain, codomain });
            level = level.maximum(argument_level);
        }
        Ok((body, level))
    }

    /// The field at this position of a value of the record at `entry`.
    pub(super) fn component(
        &mut self,
        id: MachineId,
        entry: u32,
        value: TermHandle,
        field: usize,
    ) -> Checked<TermHandle> {
        let SignatureEntryKind::Record {
            fields,
            strict_conditions,
            ..
        } = &self.signature.entries[entry as usize].kind
        else {
            return Err(reject_signature(
                id,
                "field of mathematical data that is not a record",
            ));
        };
        let value = if *strict_conditions == 0 {
            value
        } else {
            self.signature.arena.insert(Term::Fst { pair: value })
        };
        let count = fields.len();
        if field >= count {
            return Err(foreign_signature(id, "field position outside its record"));
        }
        Ok(self.signature.arena.tuple_component(value, field, count))
    }

    pub(super) fn shape(&self, data: u32) -> PlainData {
        match &self.signature.entries[data as usize].kind {
            SignatureEntryKind::Data { shape, .. } => shape.clone(),
            _ => unreachable!("a data entry was recorded with its shape"),
        }
    }

    /// The entry of `bool`, declaring it the first time.
    pub(super) fn boolean(&mut self, id: MachineId) -> Checked<u32> {
        if let Some(entry) = self.boolean {
            return Ok(entry);
        }
        index(id, self.signature.declarations.len() + 1)?;
        let universe = self
            .signature
            .arena
            .insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let two = self.signature.arena.insert(Term::Two);
        let entry = self.push(
            Declaration::definition(0, universe, two),
            SignatureEntryKind::Boolean,
            "bool".to_owned(),
        );
        self.boolean = Some(entry);
        Ok(entry)
    }

    /// A field or theorem operand needs the function type's own entry. The
    /// codomain's entry does not give projections and identities a Pi type.
    pub(super) fn function_type(
        &mut self,
        id: MachineId,
        contract: semantic_vocabulary::CallableContractId,
    ) -> Checked<u32> {
        if let Some(&(_, entry)) = self.function_types.iter().find(|(key, _)| *key == contract) {
            return Ok(entry);
        }
        let (ty, level) = self.record_field_domain(
            id,
            ValueType::plain(ScalarType::Callable(contract)),
            &[],
            &[],
            false,
        )?;
        let name = self
            .program
            .callables
            .contracts
            .get(contract)
            .ok_or_else(|| {
                foreign_signature(id, "mathematical argument lost its callable contract")
            })?
            .identity
            .clone();
        let universe = self.signature.arena.insert(Term::Sort(Sort::Type(level)));
        index(id, self.signature.declarations.len() + 1)?;
        let entry = self.push(
            Declaration::definition(0, universe, ty),
            SignatureEntryKind::FunctionType,
            name,
        );
        self.function_types.push((contract, entry));
        Ok(entry)
    }

    /// The closed kernel type of a formal or a result: data, or a plain
    /// `bool`, which an admitted total computation may return
    /// (mathematical_bindings.md). Every other scalar is refused.
    pub(super) fn ty(
        &mut self,
        id: MachineId,
        value_type: ValueType,
    ) -> Checked<(TermHandle, u32)> {
        if let Some(rigid) = self.program.logical_parameter(value_type) {
            let position = rigid.0 as usize;
            let symbol = *self
                .program
                .mathematical_type_binders
                .get(position)
                .ok_or_else(|| {
                    foreign_signature(id, "mathematical type parameter has no source binder")
                })?;
            let entry = match self.type_parameters[position] {
                Some(entry) => entry,
                None => {
                    let ty = self
                        .signature
                        .arena
                        .insert(Term::Sort(Sort::Type(Level::Constant(0))));
                    let entry = self.push(
                        Declaration::assumption(0, ty),
                        SignatureEntryKind::TypeParameter {
                            declaration: symbol,
                        },
                        self.name(symbol),
                    );
                    self.type_parameters[position] = Some(entry);
                    entry
                }
            };
            return Ok((self.constant(entry), entry));
        }
        if value_type == ValueType::plain(ScalarType::Boolean) {
            let entry = self.boolean(id)?;
            return Ok((self.constant(entry), entry));
        }
        let ValueType::Record(record, ..) = value_type else {
            return Err(reject_signature(
                id,
                "mathematical declaration over a type other than data that contains itself",
            ));
        };
        let entry = self.data(id, record)?;
        Ok((self.constant(entry), entry))
    }

    /// The closed kernel type of a formal or of a payload field: what `ty`
    /// reads, or a fixed-width integer, which is the integer it holds. A
    /// definition only passes such a value along: no result is one, and its
    /// arithmetic is not read.
    pub(super) fn value_ty(
        &mut self,
        id: MachineId,
        value_type: ValueType,
    ) -> Checked<(TermHandle, u32)> {
        if let ValueType::Scalar(ScalarType::Integer(_), _) = value_type {
            let carrier = self.declare_integers(id)?;
            return Ok((self.constant(carrier), carrier));
        }
        // Each parameter binds one argument of the stored mathematical function.
        if let ValueType::Scalar(ScalarType::Callable(contract), _) = value_type {
            let signature = self
                .program
                .callables
                .contracts
                .get(contract)
                .map(|row| row.signature.clone())
                .ok_or_else(|| foreign_signature(id, "stored callable lost its contract"))?;
            let Some(result) = signature.result else {
                return Err(reject_signature(
                    id,
                    "mathematical stored callable without a result",
                ));
            };
            if signature.parameters.is_empty()
                || !signature.erased.is_empty()
                || !signature.borrowed.is_empty()
            {
                return Err(reject_signature(
                    id,
                    "mathematical stored callable without plain parameters",
                ));
            }
            let (mut body, entry) = self.value_ty(id, result)?;
            for &parameter in signature.parameters.iter().rev() {
                let (domain, _) = self.value_ty(id, parameter)?;
                let codomain = shift(&mut self.signature.arena, body, 0, 1);
                body = self.signature.arena.insert(Term::Pi { domain, codomain });
            }
            return Ok((body, entry));
        }
        self.ty(id, value_type)
    }

    pub(super) fn formals(&mut self, id: MachineId) -> Checked<Vec<(TermHandle, u32)>> {
        let signature = self.program.machine_signature(id)?;
        if !signature.membership_requires.is_empty() {
            return Err(reject_signature(
                id,
                "mathematical use needs a checked argument witness for a routed input membership",
            ));
        }
        let named = self
            .program
            .symbols
            .get(id)
            .and_then(|symbol| self.program.typed.machine_by_symbol(*symbol))
            .is_some_and(|machine| self.program.named_law_clause(machine).is_some());
        if (!signature.erased.is_empty() && !named) || !signature.borrowed.is_empty() {
            return Err(reject_signature(
                id,
                "mathematical machine with an erased or borrowed formal",
            ));
        }
        // A premise of a law is a hypothesis of its proof and an obligation
        // at each citation. A premise of a definition is an obligation at
        // each call (`owed`). A machine that states nothing and returns
        // nothing has no reader for one.
        if !signature.requires.is_empty() && !self.states_law(id) && signature.result.is_none() {
            return Err(reject_signature(
                id,
                "mathematical machine with a premise that states no law",
            ));
        }
        signature
            .parameters
            .clone()
            .into_iter()
            .map(|formal| self.value_ty(id, formal))
            .collect()
    }

    /// Which law of operands, if any, the requirement this machine satisfies
    /// states: associativity or commutativity of an operation, or
    /// distributivity of one over another. Read without the machine's body.
    pub(super) fn requires_operand_law(
        &mut self,
        satisfaction: &Satisfaction,
    ) -> Checked<Option<terminal_check_tables::mathematics::OperandLaw>> {
        let id = satisfaction.machine;
        let [clause] = satisfaction.ensures.as_slice() else {
            return Ok(None);
        };
        let formals = self.formals(id)?;
        let count = formals.len();
        let open: Vec<_> = (0..count)
            .map(|formal| self.variable((count - 1 - formal) as u32))
            .collect();
        let mut statement = self.equality(id, clause, &open, Some(satisfaction))?;
        for &(formal, _) in formals.iter().rev() {
            statement = self.signature.arena.insert(Term::Pi {
                domain: formal,
                codomain: statement,
            });
        }
        Ok(operand_law(&self.signature.arena, statement).map(|(_, law)| law))
    }

    pub(super) fn declare(&mut self, id: MachineId) -> Checked<()> {
        if let Some(lifted) = self.lifted_operation(id) {
            return self.lifted(id, lifted);
        }
        let program = self.program;
        if let Some((_, theorem)) = program
            .family_theorems
            .iter()
            .find(|(machine, _)| *machine == id)
        {
            if self
                .begin(id, false, "theorem over indexed data that reaches itself")?
                .is_some()
            {
                return Ok(());
            }
            let read = self.family_laws(id, theorem);
            return self.finish(id, false, read.map(|laws| ((), Read::Laws(laws))));
        }
        let result = self.program.machine_signature(id)?.result;
        match result {
            None => self.laws(id).map(|_| ()),
            // A machine that returns a value and states a law is a law. It
            // is a definition too where a term applies it or its statement
            // names its result, and is read as one there: a law may return
            // a value only so that it can be called as a statement, and its
            // body is then an argument, not a definition.
            Some(_) if self.states_law(id) => self.laws(id).map(|_| ()),
            // A nested machine that states nothing is read where it is
            // called, whether or not it returns a value.
            Some(_) if self.helper(id) => self.laws(id).map(|_| ()),
            Some(_) => self.function(id).map(|_| ()),
        }
    }

    /// Whether the machine states an equality, its own or its requirement's.
    pub(super) fn states_law(&self, id: MachineId) -> bool {
        self.program
            .signatures
            .get(id)
            .is_some_and(|signature| !signature.ensures.is_empty())
            || self
                .satisfactions
                .iter()
                .any(|satisfaction| satisfaction.machine == id && !satisfaction.ensures.is_empty())
    }

    /// Whether one of the machine's own equalities names its result.
    pub(super) fn names_result(&self, id: MachineId) -> bool {
        self.program.signatures.get(id).is_some_and(|signature| {
            let result = signature.parameters.len() as u64 + 1;
            signature.ensures.iter().any(|clause| {
                matches!(clause, Proposition::DeclarationIdentity(identity)
                if identity.values.iter().any(|value| matches!(
                    &value.operand,
                    ClauseOperand::Input(subject)
                        if subject.path().is_empty() && subject.root().get() == result
                )))
            })
        })
    }

    /// Whether the machine is declared inside another and states no law. Such
    /// a machine is a step of its parent's argument or of its parent's value:
    /// it is read in place, with its formals standing for the call's
    /// arguments, so a recursive call it makes is still the parent's.
    pub(super) fn helper(&self, id: MachineId) -> bool {
        !self.states_law(id)
            && self
                .program
                .symbols
                .get(id)
                .is_some_and(|symbol| self.program.enclosing_machine(*symbol).is_some())
    }

    pub(super) fn track(&mut self, function: bool) -> &mut IdTable<MachineId, Read> {
        if function {
            &mut self.functions
        } else {
            &mut self.machines
        }
    }

    pub(super) fn begin(
        &mut self,
        id: MachineId,
        function: bool,
        cycle: &'static str,
    ) -> Checked<Option<Read>> {
        let state = self
            .track(function)
            .get(id)
            .cloned()
            .ok_or_else(|| foreign_signature(id, "mathematical machine outside this reader"))?;
        match state {
            Read::Unread => {
                *self.track(function).get_mut(id).expect("row read above") = Read::Reading;
                Ok(None)
            }
            Read::Reading => Err(reject_signature(id, cycle)),
            Read::Refused => Err(reject_signature(
                id,
                "use of a mathematical machine that is refused above",
            )),
            known => Ok(Some(known)),
        }
    }

    pub(super) fn finish<T>(
        &mut self,
        id: MachineId,
        function: bool,
        read: Checked<(T, Read)>,
    ) -> Checked<T> {
        let (value, state) = match read {
            Ok((value, state)) => (Ok(value), state),
            Err(refusal) => (Err(refusal), Read::Refused),
        };
        *self.track(function).get_mut(id).expect("row read at begin") = state;
        value
    }
}
