use super::members::{foreign, reject_unpositioned};
use super::*;

impl Program<'_> {
    pub(in crate::read) fn record_value_indices(
        &self,
        id: MachineId,
        record: StructuralTypeId,
    ) -> Checked<Vec<(SymbolHandle, StructuralFieldId, ScalarType)>> {
        let data = self.data_type(id, record)?;
        if data.erased.is_empty() {
            return Ok(Vec::new());
        }
        let source = self.source(id, record)?;
        let mut found = Vec::new();
        for (symbol, erased) in source.erased.iter().zip(&data.erased) {
            if erased.value_index {
                let scalar = erased.value_type.scalar().ok_or_else(|| {
                    reject_unpositioned(id, "value index without a scalar carrier")
                })?;
                found.push((*symbol, erased.id, scalar));
            }
        }
        Ok(found)
    }

    pub(super) fn value_index_argument_references(
        &self,
        id: MachineId,
        record: StructuralTypeId,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<
        Vec<(
            StructuralFieldId,
            ScalarType,
            crate::source_state::types::TypeReferenceHandle,
            std::sync::Arc<crate::source_state::SourceTypeScope>,
        )>,
    > {
        let indices = self.record_value_indices(id, record)?;
        if indices.is_empty() {
            return Ok(Vec::new());
        }
        let foreign_type = |what| foreign(id, what);
        let mut supplied = self
            .source_scope
            .supplied_type_reference(self.typed, reference)
            .map_err(foreign_type)?;
        loop {
            let unconstrained = self
                .typed
                .type_reference_table
                .unconstrained_type_reference(supplied.reference);
            let semantic = self.semantic_reference(unconstrained, id)?;
            let next = supplied
                .scope
                .supplied_type_reference(self.typed, semantic)
                .map_err(foreign_type)?;
            match self
                .typed
                .type_reference_table
                .type_reference(next.reference)
            {
                TypeReferenceNode::Named { symbol, .. } => {
                    if let Some(origin) = self
                        .typed
                        .data_definition_by_symbol(*symbol)
                        .and_then(|data| data.generic_instance)
                    {
                        supplied = crate::source_state::SourceTypeApplication {
                            reference: origin,
                            scope: next.scope,
                            substitutions: Vec::new(),
                        };
                        continue;
                    }
                    return Err(foreign_type(
                        "value-indexed record application lost its generic arguments",
                    ));
                }
                TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } => {
                    let template = self
                        .typed
                        .unique_data_definition_by_symbol(*base_symbol)
                        .ok_or_else(|| {
                            foreign_type("value-indexed record application lost its template")
                        })?;
                    let parameters = self.typed.data_type_parameters(template);
                    let args = self
                        .typed
                        .type_reference_table
                        .type_reference_handles(*arguments);
                    if parameters.len() != args.len() {
                        return Err(foreign_type(
                            "value-indexed record application has an incomplete argument tuple",
                        ));
                    }
                    let mut out = Vec::with_capacity(indices.len());
                    for (param_symbol, field_id, scalar_type) in indices {
                        let (_, &arg) = parameters
                            .iter()
                            .zip(args)
                            .find(|(parameter, _)| parameter.symbol == param_symbol)
                            .ok_or_else(|| {
                                foreign_type(
                                    "value-indexed record application missed a value binder",
                                )
                            })?;
                        out.push((field_id, scalar_type, arg, next.scope.clone()));
                    }
                    return Ok(out);
                }
                _ => {
                    return Err(foreign_type(
                        "value-indexed record application is not a generic record type",
                    ));
                }
            }
        }
    }

    pub(in crate::read) fn value_index_expressions(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        record: StructuralTypeId,
        reference: crate::source_state::types::TypeReferenceHandle,
        source: SourceOrigin,
    ) -> Checked<Vec<(StructuralFieldId, Expression)>> {
        let arguments = self.value_index_argument_references(id, record, reference)?;
        let mut out = Vec::with_capacity(arguments.len());
        for (field_id, scalar_type, arg, arg_scope) in arguments {
            let outer = std::mem::replace(&mut self.source_scope, arg_scope);
            let read = self.read_value_index_expression(id, slots, arg, scalar_type, source);
            self.source_scope = outer;
            out.push((field_id, read?));
        }
        Ok(out)
    }

    pub(in crate::read) fn require_value_indices(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        operand: Expression,
        destination_reference: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<Expression> {
        let Some(ValueType::Record(record, _, _)) = operand.result else {
            return Ok(operand);
        };
        if !self
            .data_type(id, record)?
            .erased
            .iter()
            .any(|erased| erased.value_index)
        {
            return Ok(operand);
        }
        let source = operand.source;
        let indices = self
            .value_index_expressions(id, slots, record, destination_reference, source)?
            .into_iter()
            .map(|(field, expr)| (field, crate::body::ValueIndexExpectation::Expression(expr)))
            .collect::<Vec<_>>();
        if indices.is_empty() {
            return Ok(operand);
        }
        let result = operand.result;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::RequireValueIndices {
                operand: Box::new(operand),
                indices,
            },
            result,
            source,
        })
    }

    pub(super) fn read_value_index_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        argument: crate::source_state::types::TypeReferenceHandle,
        expected: ScalarType,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let supplied = self
            .source_scope
            .supplied_type_reference(self.typed, argument)
            .map_err(|detail| foreign(id, detail))?;
        let reference = supplied.reference;
        match self.typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
                if let Some(slot_index) = slots.iter().rposition(|slot| slot.symbol == *symbol) {
                    let slot = &slots[slot_index];
                    if slot.value_type.scalar().is_none() {
                        return Err(crate::reject(
                            id,
                            source,
                            "value index argument must have its binder's scalar type",
                        ));
                    }
                    if slot.value_type != ValueType::plain(expected) {
                        return Err(crate::reject(
                            id,
                            source,
                            "value index argument has another scalar carrier than its binder",
                        ));
                    }
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(slot_index),
                        result: Some(ValueType::plain(expected)),
                        source,
                    });
                }
            }
            TypeReferenceNode::ConstExpression(expr) => {
                if let Ok(term) = self.erased_term(id, slots, *expr, Some(expected)) {
                    if term.result != Some(ValueType::plain(expected)) {
                        return Err(crate::reject(
                            id,
                            source,
                            "value index argument has another scalar carrier than its binder",
                        ));
                    }
                    return Ok(term);
                }
            }
            _ => {}
        }
        let term = self.bound_scalar_value(id, expected, reference, true)?;
        match term {
            semantic_vocabulary::ScalarTerm::Integer { value, .. } => Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Integer(value),
                result: Some(ValueType::plain(expected)),
                source,
            }),
            semantic_vocabulary::ScalarTerm::Boolean(value) => Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(value),
                result: Some(ValueType::plain(expected)),
                source,
            }),
            semantic_vocabulary::ScalarTerm::Value { .. } => {
                if let TypeReferenceNode::Named { symbol, .. } =
                    self.typed.type_reference_table.type_reference(reference)
                    && let Some(slot_index) = slots.iter().rposition(|slot| slot.symbol == *symbol)
                {
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(slot_index),
                        result: Some(ValueType::plain(expected)),
                        source,
                    });
                }
                Err(crate::reject(
                    id,
                    source,
                    "value index references an unavailable scalar input",
                ))
            }
            _ => Err(crate::reject(
                id,
                source,
                "value index did not resolve to a scalar term",
            )),
        }
    }

    pub(in crate::read) fn field_value_index_clauses(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        root: semantic_vocabulary::PlaceId,
        prefix: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        record: StructuralTypeId,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<Vec<semantic_vocabulary::Proposition>> {
        let arguments = self.value_index_argument_references(id, record, reference)?;
        let mut clauses = Vec::with_capacity(arguments.len());
        for (field_id, scalar_type, arg, arg_scope) in arguments {
            let outer = std::mem::replace(&mut self.source_scope, arg_scope);
            let expected = (|| -> Checked<semantic_vocabulary::ScalarTerm> {
                let supplied = self
                    .source_scope
                    .supplied_type_reference(self.typed, arg)
                    .map_err(|detail| foreign(id, detail))?;
                let reference = supplied.reference;
                match self.typed.type_reference_table.type_reference(reference) {
                    TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
                        if let Some((_, term)) =
                            scope.bound.iter().find(|(bound, _)| bound == symbol)
                        {
                            if term.scalar_type() != scalar_type {
                                return Err(crate::reject(
                                    id,
                                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                                    "value index argument has another scalar carrier than its binder",
                                ));
                            }
                            return Ok(term.clone());
                        }
                        if let Some(position) =
                            scope.slots.iter().rposition(|slot| slot.symbol == *symbol)
                        {
                            let slot = &scope.slots[position];
                            if slot.value_type != ValueType::plain(scalar_type) {
                                return Err(crate::reject(
                                    id,
                                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                                    "value index argument has another scalar carrier than its binder",
                                ));
                            }
                            if let Some(value) = scope.values.get(position).copied().flatten() {
                                return Ok(semantic_vocabulary::ScalarTerm::value(
                                    value,
                                    scalar_type,
                                ));
                            }
                        }
                    }
                    TypeReferenceNode::ConstExpression(expr) => {
                        if let Ok(term) = self.clause_term(
                            id,
                            scope,
                            *expr,
                            crate::read::clause_terms::ClauseUse::Scalar(Some(scalar_type)),
                        ) && let Ok((term, supplied)) = term.scalar(id)
                        {
                            if supplied != ValueType::plain(scalar_type) {
                                return Err(crate::reject(
                                    id,
                                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                                    "value index argument has another scalar carrier than its binder",
                                ));
                            }
                            return Ok(term);
                        }
                    }
                    _ => {}
                }
                self.bound_scalar_value(id, scalar_type, reference, true)
            })();
            self.source_scope = outer;
            let expected = expected?;
            let mut path = Vec::with_capacity(prefix.len() + 1);
            path.extend_from_slice(prefix);
            path.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                field_id,
            ));
            let actual = match scalar_type {
                ScalarType::Integer(scalar_type) => semantic_vocabulary::ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root,
                    path,
                    scalar_type,
                },
                ScalarType::Boolean => semantic_vocabulary::ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root,
                    path,
                },
                _ => {
                    return Err(reject_unpositioned(
                        id,
                        "value index has an unsupported scalar carrier",
                    ));
                }
            };
            clauses.push(canonical::equal(actual, expected, id)?);
        }
        Ok(clauses)
    }

    /// A literal in an executable body and a record returned to a predicate
    /// name the same constructed record, including its selected application.
    pub(in crate::read) fn record_literal_type(
        &mut self,
        id: MachineId,
        expression: ExpressionHandle,
        literal: &TableStructLiteral,
        expected: Option<ValueType>,
    ) -> Checked<(ValueType, StructuralTypeId)> {
        let source = SourceOrigin::of(self.typed.expression_table.source_span(expression));
        let applications = [
            literal.application_type,
            self.typed
                .expression_table
                .constructed_value_type_reference(expression),
            self.typed
                .expression_const_declaration(expression)
                .map_err(|what| foreign(id, what))?
                .map_or_else(
                    crate::source_state::types::TypeReferenceHandle::invalid,
                    |constant| constant.declared_type,
                ),
        ];
        let elision =
            std::mem::replace(&mut self.elision, crate::read::regions::Elision::Variables);
        let result = (|| {
            match applications
                .iter()
                .copied()
                .find(|reference| reference.is_valid())
            {
                Some(reference) => {
                    // A layout storage application holds its semantic record's
                    // fields; the literal names that record and builds the
                    // storage representation.
                    let semantic = self.semantic_reference(reference, id)?;
                    let selected = self
                        .typed
                        .data_application_definition(semantic)
                        .or_else(|| self.typed.closed_data_definition(semantic))
                        .ok_or_else(|| {
                            foreign(id, "literal without its exact retained record application")
                        })?;
                    if self
                        .typed
                        .data_constructor_definition(semantic, literal.type_symbol)
                        != Some(selected)
                    {
                        return Err(foreign(
                            id,
                            "literal application changed its declared owner",
                        ));
                    }
                    self.record_at(id, reference)
                }
                None => self.record(id, literal.type_symbol),
            }
        })();
        self.elision = elision;
        let result = result?;
        // A literal constructs the bare carrier: "Constructing a fresh valid
        // carrier precedes establishing its qualification" (domains.md).
        let ValueType::Record(record, Qualification::NONE, _) = result else {
            return Err(crate::reject(
                id,
                source,
                "record literal of a scalar or a qualified type",
            ));
        };
        if matches!(
            self.data_type(id, record)?.shape,
            crate::StorageShape::Opaque | crate::StorageShape::BorrowingOpaque { .. }
        ) {
            return Err(crate::reject(
                id,
                source,
                "opaque literal requires its checked representation and supplied contents",
            ));
        }
        let mut result = literal_value_type(result, expected);
        if result.regions() == crate::body::Regions::NONE {
            let own = self.record_region_parameters(id, record)?;
            if !own.is_empty() {
                let regions: Vec<_> = (0..own.len()).map(|_| self.fresh_region()).collect();
                let regions = self.intern_regions(regions);
                result = crate::read::places::with_regions(result, regions);
            }
        }
        for (position, &reference) in applications.iter().enumerate() {
            if reference.is_valid() && !applications[..position].contains(&reference) {
                self.record_application(id, record, reference)?;
            }
        }
        // Stage 03 also records the literal's type as a type reference; it
        // must be this same record, or the literal applies a generic.
        if literal.application_type.is_valid()
            && self.value_type(id, literal.application_type)?.erased() != result.erased()
        {
            return Err(foreign(id, "record literal of an applied type"));
        }
        Ok((result, record))
    }

    /// The term a literal supplies for the erased field at `position` of
    /// `record`, read by the erased-term reader of an erased local's
    /// initializer: a literal, a binding or a denotational call, whose
    /// formation that reader checks. Scalar erased fields keep their term for
    /// clause checking while still contributing no runtime storage. A term
    /// of data is checked and not kept (`erased_data_term`). Evidence
    /// is not read here: the mathematical signature checks that a literal
    /// supplies evidence at the field's index (`families::evidence_uses`).
    pub(super) fn erased_field_term(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        record: StructuralTypeId,
        position: usize,
        value: crate::source_state::expression::ExpressionHandle,
    ) -> Checked<Option<(StructuralFieldId, Expression)>> {
        let erased = self
            .data_type(id, record)?
            .erased
            .get(position)
            .ok_or_else(|| foreign(id, "erased field position"))?;
        if erased.evidence {
            return Ok(None);
        }
        let field_id = erased.id;
        let value_type = erased.value_type;
        if let ValueType::Record(data, _, _) = value_type {
            self.erased_data_term(id, data, value)?;
            return Ok(None);
        }
        let term = self.erased_term(id, slots, value, value_type.scalar())?;
        if term.result != Some(value_type) {
            return Err(crate::reject(
                id,
                SourceOrigin::of(self.typed.expression_table.source_span(value)),
                "record literal field type",
            ));
        }
        Ok(Some((field_id, term)))
    }

    /// Checks the term a literal writes for an erased field of data `data`.
    /// The field has no storage and no clause reads it, so the term is
    /// checked and then dropped. Only a constructor with nothing to supply
    /// is served: a term with a payload would need its operands read as
    /// erased terms too, and one that names a binding would need erased
    /// bindings of data.
    pub(super) fn erased_data_term(
        &mut self,
        id: MachineId,
        data: StructuralTypeId,
        value: crate::source_state::expression::ExpressionHandle,
    ) -> Checked<()> {
        let unserved = |what| refuse_at(id, Unserved::Expression(what));
        let Some(symbol) = self.named_case(value) else {
            if let ExpressionNode::StructLiteral(literal) =
                self.typed.expression_table.expression(value)
                && literal.fields.is_empty()
                && literal.case_symbol.is_none()
                && self.source(id, data)?.declaration == literal.type_symbol
                && self.nullary_constructors(id, data)? == Some(1)
                && self.data_type(id, data)?.cases().is_empty()
            {
                return Ok(());
            }
            return Err(unserved(
                "erased field of data supplied by a term other than a constructor without fields",
            ));
        };
        let case = self
            .source(id, data)?
            .cases
            .iter()
            .position(|(case, _)| *case == symbol)
            .ok_or_else(|| {
                crate::reject(
                    id,
                    SourceOrigin::of(self.typed.expression_table.source_span(value)),
                    "this erased field's term is a case of another type than the field's",
                )
            })?;
        if !self.is_nullary_constructor(id, data, Some(case))? {
            return Err(unserved(
                "erased field of data supplied by a term other than a constructor without fields",
            ));
        }
        Ok(())
    }

    /// Whether constructing `case` of `data` (or `data` itself, a record)
    /// takes no field and owes no proof: no runtime field, no erased field
    /// and no `requires` on the declaration.
    fn is_nullary_constructor(
        &self,
        id: MachineId,
        data: StructuralTypeId,
        case: Option<usize>,
    ) -> Checked<bool> {
        let declared = self.data_type(id, data)?;
        let fields = match (&declared.shape, case) {
            (StorageShape::Record(fields), None) => fields,
            (StorageShape::Sum(cases), Some(case)) => match cases.get(case) {
                Some(case) => &case.fields,
                None => return Ok(false),
            },
            _ => return Ok(false),
        };
        Ok(fields.is_empty()
            && declared.requires.is_empty()
            && declared.erased.iter().all(|erased| erased.case != case))
    }

    /// How many constructors `data` has, when every one of them is nullary;
    /// `None` when some constructor takes a field or owes a proof.
    fn nullary_constructors(
        &self,
        id: MachineId,
        data: StructuralTypeId,
    ) -> Checked<Option<usize>> {
        let cases = match &self.data_type(id, data)?.shape {
            StorageShape::Record(_) => {
                return Ok(self.is_nullary_constructor(id, data, None)?.then_some(1));
            }
            StorageShape::Sum(cases) => cases.len(),
            _ => return Ok(None),
        };
        for case in 0..cases {
            if !self.is_nullary_constructor(id, data, Some(case))? {
                return Ok(None);
            }
        }
        Ok(Some(cases))
    }

    /// Whether a literal in machine `id` may leave the erased field at
    /// `position` of `record` out. contracts.md, "Explicit erased bindings":
    /// "Construction supplies the erased term unless a visible accessible
    /// nullary constructor determines it structurally". The field's type
    /// determines its term when it is data with exactly one constructor and
    /// that constructor is nullary; the literal's author can reach that
    /// constructor when the data is public or declared in their package.
    /// Anything else is no default: "there is no general implicit
    /// inhabitance or default-value search".
    pub(super) fn erased_field_determined(
        &self,
        id: MachineId,
        record: StructuralTypeId,
        position: usize,
    ) -> Checked<bool> {
        let erased = self
            .data_type(id, record)?
            .erased
            .get(position)
            .ok_or_else(|| foreign(id, "erased field position"))?;
        let ValueType::Record(data, _, _) = erased.value_type else {
            return Ok(false);
        };
        if erased.evidence || self.nullary_constructors(id, data)? != Some(1) {
            return Ok(false);
        }
        let declaration = self.source(id, data)?.declaration;
        if !declaration.is_valid() {
            return Ok(false);
        }
        if crate::source_state::visibility::declaration_visibility(self.typed, declaration)
            .is_some_and(|visibility| visibility.is_public())
        {
            return Ok(true);
        }
        let symbols = &self.typed.symbols;
        let package = |symbol: SymbolHandle| {
            let symbol = crate::template_of(self.typed, symbol).unwrap_or(symbol);
            symbol
                .is_valid()
                .then(|| symbols.symbol_provenance_source_span(symbol))
                .flatten()
                .and_then(|span| symbols.source_file(span))
                .map(|file| (file.origin, file.package_identity))
        };
        let author = self.symbols.get(id).copied().and_then(package);
        Ok(author.is_some() && author == package(declaration))
    }

    /// Construct zero using the existing initialization logic, then check each
    /// declared qualification as an explicit cast would. Zero bits alone do not
    /// prove domain membership, issuer permission, or required backing storage.
    /// `omitted` names the field of a literal that `..` zeroes, for the
    /// diagnostic when its zero cannot exist (`zero_established`).
    pub(in crate::read) fn zero_value(
        &mut self,
        id: MachineId,
        result: ValueType,
        omitted: Option<&str>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        self.field_zero(id, result, omitted, source, false)
    }

    /// Generated subfields of a mutable default share its initial establishment.
    /// Authored sub-literals enter through the ordinary expression reader.
    pub(in crate::read) fn field_zero(
        &mut self,
        id: MachineId,
        result: ValueType,
        omitted: Option<&str>,
        source: SourceOrigin,
        mutable_default: bool,
    ) -> Checked<Expression> {
        let plain = result
            .qualified(crate::body::Qualification::NONE)
            .ok_or_else(|| crate::reject(id, source, "zero of a rigid type"))?;
        // A generated structural default has its own storage. Its declared
        // domains follow that storage into the mutable field, where the
        // checker can require each predicate at its exact path.
        if mutable_default
            && let ValueType::Record(record, _, _) = result
            && match &self.data_type(id, record)?.shape {
                StorageShape::Record(_) | StorageShape::Sum(_) => {
                    !result.qualification().domains.is_empty()
                }
                StorageShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(_),
                    ..
                } => true,
                _ => false,
            }
            && self.has_zero_representation(id, result)?
        {
            return Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Zero,
                result: Some(result),
                source,
            });
        }
        // Ordinary field construction retains each field's qualification
        // evidence. An opaque zero operation cannot establish issuer permissions
        // or per-element domain predicates; plain sub-trees stay opaque zero.
        let kind = match plain {
            ValueType::Record(record, _, _)
                if omitted.is_some()
                    && matches!(&self.data_type(id, record)?.shape,
                    StorageShape::ByteSequence(carrier) if carrier.is_shared_readable_view()) =>
            {
                // The empty descriptor needs no loan. Use the same producer as an
                // authored empty byte literal so the backend knows its extent.
                ExpressionKind::ByteLiteral(Vec::new())
            }
            ValueType::Record(record, _, regions)
                if self.zero_needs_field_construction(id, plain)? =>
            {
                let data = self.data_type(id, record)?;
                let zero_case = (!data.cases().is_empty()).then_some(0);
                if data.erased.iter().any(|erased| erased.case == zero_case) {
                    return Err(crate::reject(
                        id,
                        source,
                        "zero value of data with an erased field",
                    ));
                }
                enum ZeroExpansion {
                    Record(Vec<ValueType>),
                    Sum(Vec<ValueType>),
                    FixedArray {
                        element: semantic_vocabulary::StructuralTypeId,
                        qualification: crate::body::Qualification,
                        length: terminal_psi::ArrayExtent,
                    },
                    Opaque,
                }
                let expansion = match &data.shape {
                    StorageShape::Record(fields) => {
                        ZeroExpansion::Record(fields.iter().map(|field| field.value_type).collect())
                    }
                    StorageShape::Sum(cases) => match cases.first() {
                        Some(case) => ZeroExpansion::Sum(
                            case.fields.iter().map(|field| field.value_type).collect(),
                        ),
                        None => ZeroExpansion::Opaque,
                    },
                    StorageShape::FixedArray {
                        element,
                        qualification,
                        length,
                    } => ZeroExpansion::FixedArray {
                        element: *element,
                        qualification: *qualification,
                        length: *length,
                    },
                    _ => ZeroExpansion::Opaque,
                };
                match expansion {
                    ZeroExpansion::Record(declared) => {
                        let substitution = self.field_regions(id, record, regions)?;
                        let mut fields = Vec::with_capacity(declared.len());
                        for (position, value_type) in declared.into_iter().enumerate() {
                            let field_type = if substitution.is_empty() {
                                value_type
                            } else {
                                self.substitute(value_type, &substitution)
                            };
                            fields.push((
                                position,
                                self.field_zero(id, field_type, omitted, source, mutable_default)?,
                            ));
                        }
                        ExpressionKind::Record {
                            mutable_omission: mutable_default.then_some(0),
                            package_witnesses: Vec::new(),
                            fields,
                            erased: Vec::new(),
                        }
                    }
                    ZeroExpansion::Sum(declared) => {
                        let substitution = self.field_regions(id, record, regions)?;
                        let mut fields = Vec::with_capacity(declared.len());
                        for (position, value_type) in declared.into_iter().enumerate() {
                            let field_type = if substitution.is_empty() {
                                value_type
                            } else {
                                self.substitute(value_type, &substitution)
                            };
                            fields.push((
                                position,
                                self.field_zero(id, field_type, omitted, source, mutable_default)?,
                            ));
                        }
                        ExpressionKind::Case {
                            mutable_omission: mutable_default.then_some(0),
                            case: 0,
                            fields,
                            erased: Vec::new(),
                        }
                    }
                    ZeroExpansion::FixedArray {
                        element,
                        qualification,
                        length,
                    } => match length {
                        terminal_psi::ArrayExtent::Literal(count) => {
                            let count = usize::try_from(count)
                                .map_err(|_| foreign(id, "zero array extent exceeds host"))?;
                            let element_type = crate::read::places::with_regions(
                                self.storage_value_type(id, element, qualification)?,
                                regions,
                            );
                            let mut elements = Vec::with_capacity(count);
                            for _ in 0..count {
                                elements.push(self.zero_value(
                                    id,
                                    element_type,
                                    omitted,
                                    source,
                                )?);
                            }
                            ExpressionKind::Array { elements }
                        }
                        terminal_psi::ArrayExtent::Parameter { .. }
                        | terminal_psi::ArrayExtent::Application(_) => {
                            return Err(refuse_at(
                                id,
                                Unserved::Statement(
                                    "zero-established dynamic-extent array with domain establishment",
                                ),
                            ));
                        }
                    },
                    ZeroExpansion::Opaque => {
                        self.zero_established(id, plain, omitted, source)?;
                        ExpressionKind::Zero
                    }
                }
            }
            _ => {
                self.zero_established(id, plain, omitted, source)?;
                ExpressionKind::Zero
            }
        };
        let mut operand = Expression {
            call_context: None,
            kind,
            result: Some(plain),
            source,
        };
        let domains = result.qualification().domains;
        if !domains.is_empty() {
            for domain in domains.members() {
                self.issue(id, domain, source)?;
            }
            // A scalar field's named predicates are also clauses of its owner.
            // The constructor stores the actual zero and leaves those clauses
            // to the owner's window. The scalar itself has no membership yet.
            if mutable_default && result.scalar().is_some() {
                return Ok(operand);
            }
            let qualified = plain
                .qualified(crate::body::Qualification {
                    policy: None,
                    domains,
                })
                .expect("plain value has a carrier");
            operand = self.establish_domains(id, operand, qualified, domains, source)?;
        }
        if operand.result != Some(result) {
            operand = Expression {
                call_context: None,
                kind: ExpressionKind::Requalify(Box::new(operand)),
                result: Some(result),
                source,
            };
        }
        Ok(operand)
    }
}
