use super::*;

impl<'p> Converter<'p, '_> {
    /// The entry of a data declaration that contains itself, declaring it and
    /// its cases the first time.
    pub(super) fn data(&mut self, id: MachineId, record: StructuralTypeId) -> Checked<u32> {
        if let Some(&(_, entry)) = self.data.iter().find(|(known, _)| *known == record) {
            return Ok(entry);
        }
        let program = self.program;
        if let Some(quotient) = program
            .quotients
            .iter()
            .find(|quotient| quotient.record == record)
        {
            return self.quotient(id, quotient);
        }
        let source = program.record_source(id, record)?;
        // An erased finite sum may already have a checked mathematical
        // declaration. Read its nominal body at this same application.
        let named_sum = self
            .generic
            .iter()
            .any(|(symbol, _, _)| *symbol == source.declaration);
        if program.self_containing.binary_search(&record).is_err() && !named_sum {
            if self.declaring.contains(&record) {
                return Err(reject_signature(
                    id,
                    "record depends on its own unfinished mathematical type",
                ));
            }
            self.declaring.push(record);
            let entry = self.product(id, record);
            self.declaring.pop();
            return entry;
        }
        let declared = program.record_type(id, record)?;
        // A payload that is itself data being declared further up is a
        // recursion through another declaration: a mutual block, which this
        // reader does not declare.
        if self.declaring.contains(&record) {
            return Err(reject_signature(
                id,
                "data that contains itself through another declaration",
            ));
        }
        let block = self.record_block(record);
        if block.len() > 1 {
            return self.mutual_data(id, record, &block);
        }
        // Generic data is declared once from its template when the kernel
        // can state the template with a uniform parameter per type
        // parameter. Otherwise the application is declared as written, as
        // data of its own: a template field `Seq<T>` of `Tagged<T>` is a
        // `Seq<u64>` payload of `Tagged<u64>`.
        let generic = source
            .application
            .as_ref()
            .is_some_and(|application| !application.substitutions.is_empty())
            && program.generic_template_fields(source.declaration).is_ok();
        self.declaring.push(record);
        let read = if generic {
            self.generic_application(id, record)
        } else {
            self.plain_data(id, record)
        };
        self.declaring.pop();
        let (shape, declarations) = read?;
        let first = index(id, self.signature.declarations.len())?;
        index(id, self.signature.declarations.len() + declarations.len())?;
        let entry = PlainData::data_entry(first);
        let name = if source
            .application
            .as_ref()
            .is_some_and(|application| !application.substitutions.is_empty())
        {
            declared.identity.clone()
        } else {
            self.name(source.declaration)
        };
        for (offset, declaration) in declarations.into_iter().enumerate() {
            let position = first + offset as u32;
            let case = position
                .checked_sub(entry + 1)
                .and_then(|case| source.cases.get(case as usize).map(|found| (case, found.0)));
            let (kind, entry_name) = match case {
                _ if position == entry => (
                    SignatureEntryKind::Data {
                        declaration: source.declaration,
                        shape: shape.clone(),
                        type_identity: declared.identity.clone(),
                    },
                    name.clone(),
                ),
                Some((case, symbol)) => (
                    SignatureEntryKind::Constructor { data: entry, case },
                    format!("{name}::{}", self.name(symbol)),
                ),
                None => (SignatureEntryKind::Encoding { data: entry }, name.clone()),
            };
            self.push(declaration, kind, entry_name);
        }
        self.data.push((record, entry));
        Ok(entry)
    }

    /// The mutual block of the record of data that contains itself
    /// `record`: the records of such data that its fields reach, directly
    /// or through stored callables, and that reach it back, in record order.
    /// The block is read from records, not declarations, so a closed
    /// application of generic data is a member as the program uses it:
    /// `Seq<Rose>` with `Rose` when `Rose` holds a `Seq<Rose>` (a nested
    /// inductive), and `Tree<u64>` with `Forest<u64>` when the generic
    /// `Tree<T>` and `Forest<T>` hold each other.
    pub(super) fn record_block(&self, record: StructuralTypeId) -> Vec<StructuralTypeId> {
        let reached = self.reached_records(record);
        let mut block: Vec<StructuralTypeId> = reached
            .into_iter()
            .filter(|&other| other == record || self.reached_records(other).contains(&record))
            .collect();
        block.sort_unstable();
        block
    }

    /// The records of data that contains itself that the cases of `record`
    /// reach, `record` first.
    pub(super) fn reached_records(&self, record: StructuralTypeId) -> Vec<StructuralTypeId> {
        let program = self.program;
        let mut reached = vec![record];
        let mut at = 0;
        while let Some(&next) = reached.get(at) {
            at += 1;
            let Some(declared) = program.records.get(next) else {
                continue;
            };
            for field in declared.cases().iter().flat_map(|case| &case.fields) {
                self.named_records(field.value_type, &mut reached, 0);
            }
        }
        reached
    }

    /// Adds each record of data that contains itself that `ty` is or that a
    /// callable of it takes or returns, however deeply.
    pub(super) fn named_records(
        &self,
        ty: ValueType,
        named: &mut Vec<StructuralTypeId>,
        depth: u32,
    ) {
        let program = self.program;
        if let ValueType::Record(record, ..) = ty {
            if program.self_containing.binary_search(&record).is_ok() && !named.contains(&record) {
                named.push(record);
            }
            return;
        }
        let ValueType::Scalar(ScalarType::Callable(contract), _) = ty else {
            return;
        };
        let Some(row) = program.callables.contracts.get(contract) else {
            return;
        };
        if depth < 16 {
            for &inner in row
                .signature
                .parameters
                .iter()
                .chain(row.signature.result.iter())
            {
                self.named_records(inner, named, depth + 1);
            }
        }
    }

    /// Declares the mutual block of data that contains itself through the
    /// other records of `records` (`record_block`), one native inductive
    /// block: each member's type, every member's constructors and each
    /// member's recursor. A field of a member is a recursive child of that
    /// member, and any other field a payload. Returns `record`'s entry.
    pub(super) fn mutual_data(
        &mut self,
        id: MachineId,
        record: StructuralTypeId,
        records: &[StructuralTypeId],
    ) -> Checked<u32> {
        let program = self.program;
        if records.iter().any(|record| self.declaring.contains(record)) {
            return Err(reject_signature(
                id,
                "mutual block of data whose payload contains the block",
            ));
        }
        self.declaring.extend(records.iter().copied());
        let read = (|| {
            let mut members = Vec::with_capacity(records.len());
            for (own, &member) in records.iter().enumerate() {
                let declared = program.record_type(id, member)?;
                let mut cases = Vec::with_capacity(declared.cases().len());
                for case in declared.cases() {
                    let mut fields = Vec::with_capacity(case.fields.len());
                    for field in &case.fields {
                        fields.push(self.data_field(id, field.value_type, records, own)?);
                    }
                    cases.push(fields);
                }
                members.push(cases);
            }
            PlainData::block(members).ok_or_else(|| {
                reject_signature(id, "mutual block of data with a member without a case")
            })
        })();
        self.declaring
            .truncate(self.declaring.len() - records.len());
        let shapes = read?;
        let first = index(id, self.signature.declarations.len())?;
        let declarations = shapes[0].declarations(&mut self.signature.arena, first);
        index(id, self.signature.declarations.len() + declarations.len())?;
        let mut kinds = Vec::with_capacity(declarations.len());
        let mut names = Vec::with_capacity(records.len());
        for (member, &member_record) in records.iter().enumerate() {
            let declared = program.record_type(id, member_record)?;
            let source = program.record_source(id, member_record)?;
            // A closed application of generic data is named by its type, as
            // one declared on its own is.
            let applied = source
                .application
                .as_ref()
                .is_some_and(|application| !application.substitutions.is_empty());
            names.push(if applied {
                declared.identity.clone()
            } else {
                self.name(source.declaration)
            });
            kinds.push((
                SignatureEntryKind::Data {
                    declaration: source.declaration,
                    shape: shapes[member].clone(),
                    type_identity: declared.identity.clone(),
                },
                names[member].clone(),
            ));
        }
        for (member, &member_record) in records.iter().enumerate() {
            let source = program.record_source(id, member_record)?;
            for (case, (symbol, _)) in source.cases.iter().enumerate() {
                kinds.push((
                    SignatureEntryKind::Constructor {
                        data: first + member as u32,
                        case: case as u32,
                    },
                    format!("{}::{}", names[member], self.name(*symbol)),
                ));
            }
        }
        for (member, name) in names.iter().enumerate() {
            kinds.push((
                SignatureEntryKind::Encoding {
                    data: first + member as u32,
                },
                name.clone(),
            ));
        }
        if kinds.len() != declarations.len() {
            return Err(foreign_signature(
                id,
                "mutual block of data whose cases differ from its declarations",
            ));
        }
        for (declaration, (kind, name)) in declarations.into_iter().zip(kinds) {
            self.push(declaration, kind, name);
        }
        for (member, &member_record) in records.iter().enumerate() {
            self.data.push((member_record, first + member as u32));
        }
        let at = records
            .iter()
            .position(|&member| member == record)
            .expect("the record is a member of its own block");
        Ok(first + at as u32)
    }

    /// What a field of type `value_type` of member `own` of the block whose
    /// members' records are `records`, in order, holds: a member, a callable
    /// to a member, which holds a child for each argument, or a payload of
    /// its own kernel type. A callable whose parameter names the block is a
    /// negative occurrence and is refused, as is one whose result holds the
    /// block inside another type.
    pub(super) fn data_field(
        &mut self,
        id: MachineId,
        value_type: ValueType,
        records: &[StructuralTypeId],
        own: usize,
    ) -> Checked<PlainField> {
        let member = |ty: ValueType| {
            records
                .iter()
                .position(|&other| ty == ValueType::record(other))
        };
        if let Some(at) = member(value_type) {
            return Ok(if at == own {
                PlainField::Recursive
            } else {
                PlainField::Member(at as u32)
            });
        }
        if let ValueType::Scalar(ScalarType::Callable(contract), _) = value_type
            && self.mentions_block(value_type, records, 0)
        {
            let signature = self
                .program
                .callables
                .contracts
                .get(contract)
                .map(|row| row.signature.clone())
                .ok_or_else(|| foreign_signature(id, "stored callable lost its contract"))?;
            if signature
                .parameters
                .iter()
                .any(|&parameter| self.mentions_block(parameter, records, 0))
            {
                return Err(reject_signature(
                    id,
                    "data that contains itself as the input of a stored callable: a negative occurrence",
                ));
            }
            let Some(at) = signature.result.and_then(member) else {
                return Err(reject_signature(
                    id,
                    "data that contains itself inside the result of a stored callable",
                ));
            };
            let (&[parameter], true, true) = (
                signature.parameters.as_slice(),
                signature.erased.is_empty(),
                signature.borrowed.is_empty(),
            ) else {
                return Err(reject_signature(
                    id,
                    "data that contains itself through a stored callable of other than one plain parameter",
                ));
            };
            let argument = self.value_ty(id, parameter)?.0;
            return Ok(PlainField::Function {
                argument,
                member: at as u32,
            });
        }
        Ok(PlainField::Payload(self.value_ty(id, value_type)?.0))
    }

    /// Whether a type is a member of the block, or a callable that takes or
    /// returns one, however deeply.
    pub(super) fn mentions_block(
        &self,
        ty: ValueType,
        records: &[StructuralTypeId],
        depth: u32,
    ) -> bool {
        if records
            .iter()
            .any(|&record| ty == ValueType::record(record))
        {
            return true;
        }
        let ValueType::Scalar(ScalarType::Callable(contract), _) = ty else {
            return false;
        };
        let Some(row) = self.program.callables.contracts.get(contract) else {
            return false;
        };
        depth < 16
            && row
                .signature
                .parameters
                .iter()
                .chain(row.signature.result.iter())
                .any(|&inner| self.mentions_block(inner, records, depth + 1))
    }

    /// The cases of plain data that contains itself, each field either the
    /// data itself or a payload of a type the signature declares, and its
    /// declarations from the next free entry on.
    pub(super) fn plain_data(
        &mut self,
        id: MachineId,
        record: StructuralTypeId,
    ) -> Checked<(PlainData, Vec<Declaration>)> {
        let declared = self.program.record_type(id, record)?;
        let mut cases = Vec::with_capacity(declared.cases().len());
        for case in declared.cases() {
            let mut fields = Vec::with_capacity(case.fields.len());
            for field in &case.fields {
                fields.push(self.data_field(id, field.value_type, &[record], 0)?);
            }
            cases.push(fields);
        }
        let shape = PlainData::new(cases)
            .ok_or_else(|| reject_signature(id, "data that contains itself without a case"))?;
        let first = index(id, self.signature.declarations.len())?;
        let declarations = shape.declarations(&mut self.signature.arena, first);
        Ok((shape, declarations))
    }

    /// An application of generic data that contains itself (`Seq<u64>`): the
    /// generic declaration at the application's type arguments. The generic
    /// declaration is declared the first time, from its template, as one
    /// inductive block with a uniform parameter per type parameter; the
    /// application's entries are definitions equal to that block's at the
    /// arguments, from the next free entry on.
    pub(super) fn generic_application(
        &mut self,
        id: MachineId,
        record: StructuralTypeId,
    ) -> Checked<(PlainData, Vec<Declaration>)> {
        let program = self.program;
        let declared = program.record_type(id, record)?;
        let source = program.record_source(id, record)?;
        let (parameters, template) = program
            .generic_template_fields(source.declaration)
            .map_err(|what| reject_signature(id, what))?;
        if template.len() != declared.cases().len()
            || template
                .iter()
                .zip(declared.cases())
                .any(|(fields, case)| fields.len() != case.fields.len())
        {
            return Err(foreign_signature(
                id,
                "application of generic data whose cases differ from its template",
            ));
        }
        // Each type argument, read from a field the template gives that
        // parameter's type; and each field whose type names no parameter,
        // the same at every application.
        let mut arguments = vec![None; parameters as usize];
        let mut closed = Vec::with_capacity(template.len());
        for (fields, case) in template.iter().zip(declared.cases()) {
            let mut row = Vec::with_capacity(fields.len());
            for (kind, field) in fields.iter().zip(&case.fields) {
                row.push(match *kind {
                    TemplateField::Recursive => {
                        if field.value_type != ValueType::record(record) {
                            return Err(reject_signature(
                                id,
                                "application of generic data whose recursive field is another type",
                            ));
                        }
                        GenericPlainField::Recursive
                    }
                    TemplateField::Parameter(position) => {
                        let ty = self.value_ty(id, field.value_type)?.0;
                        match arguments[position as usize] {
                            Some(known) if !self.signature.arena.structurally_equal(known, ty) => {
                                return Err(reject_signature(
                                    id,
                                    "application of generic data at two types for one parameter",
                                ));
                            }
                            _ => arguments[position as usize] = Some(ty),
                        }
                        GenericPlainField::Parameter(position)
                    }
                    TemplateField::Closed => {
                        GenericPlainField::Closed(self.value_ty(id, field.value_type)?.0)
                    }
                });
            }
            closed.push(row);
        }
        let arguments: Vec<TermHandle> =
            arguments
                .into_iter()
                .collect::<Option<_>>()
                .ok_or_else(|| {
                    reject_signature(
                        id,
                        "generic mathematical data with a parameter no field holds",
                    )
                })?;
        let (entry, generic) = self.generic_block(id, source.declaration, parameters, closed)?;
        let recursor_type = self.signature.declarations[(entry + generic.width() - 1) as usize].ty;
        let first = index(id, self.signature.declarations.len())?;
        let levels = arguments
            .iter()
            .map(|&argument| self.domain_level(id, 0, &[], argument))
            .collect::<Checked<Vec<_>>>()?;
        generic
            .instance(
                &mut self.signature.arena,
                entry,
                recursor_type,
                first,
                &arguments,
                &levels,
            )
            .ok_or_else(|| {
                reject_signature(id, "application of generic data the kernel cannot state")
            })
    }

    /// The kernel declares a generic sum once, whether a caller supplies closed
    /// element types or variables bound in a mathematical definition.
    pub(super) fn generic_block(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        parameters: u32,
        cases: Vec<Vec<GenericPlainField>>,
    ) -> Checked<(u32, GenericPlainData)> {
        let shape = GenericPlainData::new(parameters, cases).ok_or_else(|| {
            reject_signature(id, "generic mathematical data without a well-formed case")
        })?;
        if let Some((_, entry, known)) = self.generic.iter().find(|(name, ..)| *name == symbol) {
            if *known != shape {
                return Err(reject_signature(
                    id,
                    "application of generic data whose closed fields differ from the template's",
                ));
            }
            return Ok((*entry, shape));
        }
        let first = index(id, self.signature.declarations.len())?;
        index(
            id,
            self.signature.declarations.len() + shape.width() as usize,
        )?;
        let name = self.name(symbol);
        let declarations = shape.declarations(&mut self.signature.arena, first);
        for (offset, declaration) in declarations.into_iter().enumerate() {
            let kind = if offset == 0 {
                SignatureEntryKind::GenericData {
                    declaration: symbol,
                }
            } else {
                SignatureEntryKind::Encoding { data: first }
            };
            self.push(declaration, kind, name.clone());
        }
        self.generic.push((symbol, first, shape.clone()));
        Ok((first, shape))
    }

    /// The universe in which a closed carrier was declared.
    pub(super) fn type_level(&self, entry: u32) -> Option<Level> {
        let ty = self.signature.declarations.get(entry as usize)?.ty;
        match self.signature.arena.get(ty) {
            Term::Sort(Sort::Type(level)) => Some(level),
            _ => None,
        }
    }

    /// Form a dependent type in exactly the context of its free variables.
    /// The inferred level also accounts for outer universes in stored evidence.
    pub(super) fn term_context(
        &self,
        level_arity: u32,
        binders: impl IntoIterator<Item = TermHandle>,
    ) -> mathematical_kernel::Context {
        let mut context = mathematical_kernel::Context::with_level_arity(level_arity)
            .with_signature(mathematical_kernel::Signature::from_declarations(
                self.signature.declarations.clone(),
            ));
        for binder in binders {
            context = context.extend(binder);
        }
        context
    }

    pub(super) fn domain_level(
        &mut self,
        id: MachineId,
        level_arity: u32,
        binders: &[TermHandle],
        domain: TermHandle,
    ) -> Checked<Level> {
        let context = self.term_context(level_arity, binders.iter().copied());
        match mathematical_kernel::infer_sort(
            &mut self.signature.arena,
            &context,
            domain,
            &mut Default::default(),
        ) {
            Ok(Sort::Type(level)) => Ok(level),
            _ => Err(reject_signature(
                id,
                "mathematical domain has no type universe",
            )),
        }
    }
}
