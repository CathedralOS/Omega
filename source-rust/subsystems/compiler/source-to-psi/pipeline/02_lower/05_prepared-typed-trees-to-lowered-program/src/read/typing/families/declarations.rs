//! Reading indexed data family declarations, index parameters, and written index terms.

use semantic_vocabulary::{
    MachineId, ScalarTerm, ScalarType, StructuralCaseId, StructuralCaseSubject, StructuralFieldId,
};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use super::evidence_uses::WrittenIndex;
use super::{
    FamilyCase, FamilyChild, FamilyDomain, FamilyRecord, FamilyTerm, FamilyValue, IndexOp,
    index_place,
};
use crate::body::{CaseType, RecordField, RecordType, StorageShape, ValueType};
use crate::read::Program;
use crate::read::contracts::{ClauseScope, DataSubject, ResultTerm};
use crate::read::places::RecordSource;
use crate::source_state::data::{DataDefinition, DataMember, TypeParameterKind};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::machine::Machine;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

pub(super) fn foreign(id: MachineId, what: impl Into<String>) -> crate::Refusal {
    crate::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            id,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: what.into(),
        obligation: None,
    }
}

pub(super) fn reject_unpositioned(id: MachineId, what: &str) -> crate::Refusal {
    crate::reject(
        id,
        crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        what,
    )
}

impl Program<'_> {
    /// Whether the declaration is a family this module reads: data that
    /// contains itself and has a value among its parameters, the others
    /// being types.
    pub(crate) fn is_family(&self, data: &DataDefinition) -> bool {
        let parameters = self.typed.data_type_parameters(data);
        parameters
            .iter()
            .any(|parameter| matches!(parameter.kind, TypeParameterKind::Value { .. }))
            && parameters.iter().all(|parameter| {
                matches!(
                    parameter.kind,
                    TypeParameterKind::Value { .. } | TypeParameterKind::Type
                )
            })
            && data.quotient.is_none()
            && self.contains_itself_directly(data)
    }

    /// Whether the machine is a theorem over indexed data: it returns
    /// nothing, and its one formal is erased evidence of such data.
    pub(crate) fn is_family_theorem(&self, machine: &Machine) -> bool {
        let typed = self.typed;
        typed.machine_states(machine).first().is_some_and(|entry| {
            !entry.return_type.is_valid()
                && typed
                    .state_parameters
                    .span(entry.parameters)
                    .is_some_and(|formals| {
                        let mut formals = formals.iter();
                        matches!((formals.next(), formals.next()), (Some(formal), None)
                            if formal.relevance == language_core::BindingRelevance::Erased
                                && self
                                    .names_family(formal.type_reference)
                                    .and_then(|symbol| typed.unique_data_definition_by_symbol(symbol))
                                    .is_some_and(|data| self.is_family(data)))
                    })
        })
    }

    /// The family a value type is, if it is one read here.
    pub(crate) fn family_of(&self, value_type: ValueType) -> Option<&FamilyRecord> {
        let ValueType::Record(record, ..) = value_type else {
            return None;
        };
        self.families.iter().find(|family| family.record == record)
    }

    /// The arguments a type reference applies a family at, one per index.
    /// `payload` are the payload values in scope, when the reference is the
    /// type of a child in one of the family's own cases.
    pub(crate) fn family_arguments(
        &self,
        id: MachineId,
        family: &FamilyRecord,
        payload: &[FamilyValue],
        reference: TypeReferenceHandle,
    ) -> Checked<Vec<FamilyTerm>> {
        self.family_arguments_within(id, family, payload, &[], reference)
    }

    /// `family_arguments` for a type written in a mathematical definition.
    /// The typed trees hold a use of the definition's own binder in such a
    /// type only as it is spelled, so it is resolved here against
    /// `binders`, the one scope the type has.
    pub(super) fn family_arguments_within(
        &self,
        id: MachineId,
        family: &FamilyRecord,
        payload: &[FamilyValue],
        binders: &[(String, SymbolHandle)],
        reference: TypeReferenceHandle,
    ) -> Checked<Vec<FamilyTerm>> {
        let typed = self.typed;
        let reject = |what| reject_unpositioned(id, what);
        let TypeReferenceNode::Generic {
            base_symbol,
            lifetime_arguments,
            arguments,
            ..
        } = typed.type_reference_table.type_reference(reference)
        else {
            return Err(reject("indexed data named without its indices"));
        };
        if *base_symbol != family.declaration || !lifetime_arguments.is_empty() {
            return Err(reject("indexed data named through another declaration"));
        }
        let arguments = typed
            .type_reference_table
            .type_reference_handles(*arguments);
        if arguments.len() != family.arity() {
            return Err(reject(
                "indexed data applied at the wrong number of indices",
            ));
        }
        let named = |symbol: SymbolHandle| {
            if let Some(position) = family
                .indices
                .iter()
                .position(|index| index.symbol == symbol)
            {
                FamilyTerm::Index(position as u32)
            } else if let Some(position) = payload.iter().position(|value| value.symbol == symbol) {
                FamilyTerm::Payload(position as u32)
            } else {
                FamilyTerm::Name(symbol)
            }
        };
        // Each value argument, read by the one index reader.
        arguments
            .iter()
            .enumerate()
            .filter(|(position, _)| family.type_at(*position).is_none())
            .map(|(_, argument)| {
                Ok(self
                    .written_index(id, binders, *argument)?
                    .to_family_term(&named))
            })
            .collect()
    }

    /// One value argument as a type reference writes it: a name, resolved
    /// to its symbol (against `binders` when the typed trees kept only its
    /// spelling), a number, or an integer arithmetic expression built from
    /// them (`Length + 1`). This is the one reader of an index, for a
    /// family and for data that holds evidence of one in an erased field.
    pub(super) fn written_index(
        &self,
        id: MachineId,
        binders: &[(String, SymbolHandle)],
        argument: TypeReferenceHandle,
    ) -> Checked<WrittenIndex> {
        let typed = self.typed;
        let reject = |what| reject_unpositioned(id, what);
        let literal = |text: &str| {
            text.parse::<i128>()
                .map(WrittenIndex::Literal)
                .map_err(|_| reject("index of indexed data that is no integer"))
        };
        match typed.type_reference_table.type_reference(argument) {
            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
                Ok(WrittenIndex::Name(*symbol))
            }
            TypeReferenceNode::Named { name, .. } => binders
                .iter()
                .find(|(binder, _)| binder == name.as_str())
                .map_or_else(
                    || literal(name.as_str()),
                    |(_, symbol)| Ok(WrittenIndex::Name(*symbol)),
                ),
            TypeReferenceNode::ConstExpression(expression) => {
                self.written_index_expression(id, binders, *expression)
            }
            _ => Err(reject(
                "index of indexed data other than a name, an integer, or integer arithmetic",
            )),
        }
    }

    fn written_index_expression(
        &self,
        id: MachineId,
        binders: &[(String, SymbolHandle)],
        expression: ExpressionHandle,
    ) -> Checked<WrittenIndex> {
        use crate::source_state::expression::BinaryOperator;
        let typed = self.typed;
        let origin = crate::SourceOrigin::of(typed.expression_table.source_span(expression));
        let reject = |what| crate::reject(id, origin, what);
        match typed.expression_table.expression(expression) {
            ExpressionNode::Name(path) if path.symbol.is_valid() => {
                Ok(WrittenIndex::Name(path.symbol))
            }
            ExpressionNode::Name(path) => {
                match typed.expression_table.name_path_members(path.members) {
                    [word] => binders
                        .iter()
                        .find(|(binder, _)| binder == word.as_str())
                        .map(|(_, symbol)| WrittenIndex::Name(*symbol))
                        .ok_or_else(|| {
                            reject("index of indexed data that names an unresolved binder")
                        }),
                    _ => Err(reject(
                        "index of indexed data other than a name, an integer, or integer arithmetic",
                    )),
                }
            }
            ExpressionNode::Integer(value) => value
                .to_string()
                .parse::<i128>()
                .map(WrittenIndex::Literal)
                .map_err(|_| reject("index of indexed data that is no integer")),
            ExpressionNode::Binary(binary) => {
                let op = match binary.operator {
                    BinaryOperator::Add => IndexOp::Add,
                    BinaryOperator::Subtract => IndexOp::Sub,
                    BinaryOperator::Multiply => IndexOp::Mul,
                    _ => {
                        return Err(reject(
                            "index of indexed data with an operator other than +, -, or *",
                        ));
                    }
                };
                let left = self.written_index_expression(id, binders, binary.left)?;
                let right = self.written_index_expression(id, binders, binary.right)?;
                Ok(WrittenIndex::Binary(op, Box::new(left), Box::new(right)))
            }
            _ => Err(reject(
                "index of indexed data other than a name, an integer, or integer arithmetic",
            )),
        }
    }

    /// The declaration a type reference names when it is a bare name.
    pub(super) fn named_type(&self, reference: TypeReferenceHandle) -> Option<SymbolHandle> {
        if !reference.is_valid() {
            return None;
        }
        match self.typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => Some(*symbol),
            _ => None,
        }
    }

    /// Reads a data declaration indexed by values as one type of the
    /// mathematical signature.
    pub(in crate::read) fn family_record(
        &mut self,
        id: MachineId,
        data: &DataDefinition,
    ) -> Checked<ValueType> {
        let symbol = data.symbol;
        if let Some(known) = self
            .families
            .iter()
            .find(|family| family.declaration == symbol)
        {
            return Ok(ValueType::record(known.record));
        }
        let typed = self.typed;
        let reject = |what| reject_unpositioned(id, what);
        let invalid = |what| foreign(id, what);
        if !data.lifetime_parameters.is_empty()
            || !data.conformance_bounds.is_empty()
            || data.cleanup_selection.is_some()
            || data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque
            || !data.retired_identities.is_empty()
        {
            return Err(reject(
                "indexed data with lifetimes, bounds, cleanup or opaque storage",
            ));
        }
        let identity = typed
            .normalized_nominal_type_identity(symbol)
            .and_then(|identity| typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| invalid("data without a complete application identity"))?;
        let mut indices = Vec::new();
        let mut types = Vec::new();
        for (position, parameter) in typed.data_type_parameters(data).iter().enumerate() {
            match parameter.kind {
                TypeParameterKind::Value { type_reference } => {
                    if parameter.bounds != crate::source_state::data::DataProperties::default() {
                        return Err(reject("indexed data with a constrained parameter"));
                    }
                    indices.push(FamilyValue {
                        symbol: parameter.symbol,
                        name: parameter.name.as_str().to_owned(),
                        domain: self.family_domain(id, type_reference)?,
                        field: None,
                    });
                }
                TypeParameterKind::Type => types.push((position as u32, parameter.symbol)),
                _ => {
                    return Err(reject(
                        "indexed data with a parameter that is neither a value nor a type",
                    ));
                }
            }
        }
        let own_types: Vec<_> = types.iter().map(|(_, symbol)| *symbol).collect();
        // The record is reserved before the cases are read, so that a child
        // of the family's own type resolves to it.
        let record_type = RecordType {
            multiplicity: crate::body::source_multiplicity(data.properties.multiplicity),
            cleanup: None,
            identity,
            shape: StorageShape::Sum(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let source = RecordSource {
            constant_input_owner: None,
            declaration: symbol,
            cleanup: None,
            application: None,
            region_owner: SymbolHandle::invalid(),
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        let record = self.push_record_row(record_type, source);
        if let Err(position) = self.self_containing.binary_search(&record) {
            self.self_containing.insert(position, record);
        }
        if let Err(position) = self.value_records.binary_search(&record) {
            self.value_records.insert(position, record);
        }
        self.families.push(FamilyRecord {
            record,
            declaration: symbol,
            indices,
            types,
            cases: Vec::new(),
            requires: Vec::new(),
        });
        let own = ValueType::record(record);
        let mut cases = Vec::new();
        let mut case_types = Vec::new();
        let mut case_symbols = Vec::new();
        for member in typed.data_members(data) {
            let DataMember::Variant(variant) = member else {
                return Err(reject("indexed data with a field outside a case"));
            };
            if !variant.symbol.is_valid()
                || !variant.requires_facts.is_empty()
                || !variant.retired_payload_identities.is_empty()
            {
                return Err(reject("case of indexed data with requirements of its own"));
            }
            self.cases_minted += 1;
            let case = StructuralCaseId::new(self.cases_minted)
                .ok_or_else(|| invalid("case identity overflow"))?;
            let mut payload = Vec::new();
            let mut carried = Vec::new();
            let mut children = Vec::new();
            let mut fields = Vec::new();
            let mut symbols = Vec::new();
            for field in typed.data_payload_fields(variant) {
                if !field.symbol.is_valid() {
                    return Err(invalid("field without a symbol"));
                }
                // A payload value of one of the family's type parameters.
                // No clause can name it and no index depends on it.
                if self
                    .named_type(field.type_reference)
                    .is_some_and(|named| own_types.contains(&named))
                {
                    carried.push(field.symbol);
                    continue;
                }
                self.fields_minted += 1;
                let minted = StructuralFieldId::new(self.fields_minted)
                    .ok_or_else(|| invalid("field identity overflow"))?;
                let name = field.name.as_str().to_owned();
                let value_type = if self.names_family(field.type_reference) == Some(symbol) {
                    if field.relevance == language_core::BindingRelevance::Relevant {
                        return Err(reject(
                            "indexed data that holds itself in a field that is not erased",
                        ));
                    }
                    let family = self
                        .families
                        .last()
                        .expect("the family was pushed above")
                        .clone();
                    children.push(FamilyChild {
                        symbol: field.symbol,
                        at: self.family_arguments(id, &family, &payload, field.type_reference)?,
                    });
                    own
                } else {
                    let domain = self.family_domain(id, field.type_reference)?;
                    payload.push(FamilyValue {
                        symbol: field.symbol,
                        name,
                        domain,
                        field: Some(minted),
                    });
                    self.value_type(id, field.type_reference)?
                };
                fields.push(RecordField {
                    id: minted,
                    identity: field.member_identity().spelling(),
                    value_type,
                    byte_predicates: self.view_predicates(id, value_type)?,
                });
                symbols.push(field.symbol);
            }
            case_types.push(CaseType {
                id: case,
                identity: variant.member_identity().spelling(),
                fields,
            });
            case_symbols.push((variant.symbol, symbols));
            cases.push(FamilyCase {
                symbol: variant.symbol,
                name: variant.name.as_str().to_owned(),
                case,
                payload,
                carried,
                children,
            });
        }
        if cases.is_empty() {
            return Err(reject("indexed data without a case"));
        }
        self.records
            .get_mut(record)
            .ok_or_else(|| invalid("record identity"))?
            .shape = StorageShape::Sum(case_types);
        self.record_sources
            .get_mut(record)
            .ok_or_else(|| invalid("record identity"))?
            .cases = case_symbols;
        self.admitted_declarations.include(symbol);
        // The declaration's `requires`, read as a record's are: the value
        // itself is the data subject, and each parameter stands for a value
        // of its own, numbered in declared order from one.
        let mut bindings = Vec::new();
        for (position, index) in self
            .families
            .last()
            .expect("the family was pushed above")
            .indices
            .iter()
            .enumerate()
        {
            let value =
                Self::index_identity(position).ok_or_else(|| invalid("index identity overflow"))?;
            let place = index_place(position).ok_or_else(|| invalid("index place identity"))?;
            bindings.push(index.binding(
                |integer| ScalarTerm::Value {
                    id: value,
                    scalar_type: ScalarType::Integer(integer),
                },
                || StructuralCaseSubject::new(place, Vec::new()),
            ));
        }
        let saved = std::mem::take(&mut self.data_indices);
        let mut bound = Vec::new();
        self.bind(bindings, &mut bound);
        let root = crate::body::self_place().ok_or_else(|| invalid("self place identity"))?;
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: symbol,
            result: ResultTerm::Absent("result in a data clause"),
            formal_fields: false,
            logical: None,
            subject: Some(DataSubject {
                value_type: own,
                symbol: data.predicate_subject_symbol,
                root,
                path: &[],
                bare_fields: true,
            }),
        };
        let facts = crate::read::span(
            |span| typed.proof_facts.span(span),
            data.requires_facts,
            id,
            "data requires span",
        )?;
        let requires = facts
            .iter()
            .map(|fact| self.data_requirement(id, &scope, fact))
            .collect::<Checked<Vec<_>>>();
        self.data_indices = saved;
        let requires = requires?;
        let family = self
            .families
            .iter_mut()
            .find(|family| family.record == record)
            .expect("the family was pushed above");
        family.cases = cases;
        family.requires = requires;
        Ok(own)
    }

    /// What an index or payload value of a family written with this type
    /// ranges over: an integer, or mathematical data that is not itself a
    /// family.
    pub(super) fn family_domain(
        &mut self,
        id: MachineId,
        reference: TypeReferenceHandle,
    ) -> Checked<FamilyDomain> {
        match self.value_type(id, reference)? {
            ValueType::Scalar(ScalarType::Integer(integer), _) => {
                Ok(FamilyDomain::Integer(integer))
            }
            ValueType::Record(record, ..)
                if self.self_containing.binary_search(&record).is_ok()
                    && self.families.iter().all(|family| family.record != record) =>
            {
                Ok(FamilyDomain::Data(record))
            }
            _ => Err(reject_unpositioned(
                id,
                "indexed data over a value that is neither an integer nor mathematical data",
            )),
        }
    }

    /// Whether a machine has a value parameter of mathematical data.
    pub(in crate::read) fn has_data_values(&mut self, id: MachineId, machine: &Machine) -> bool {
        self.typed
            .machine_type_parameters(machine)
            .iter()
            .any(|parameter| match parameter.kind {
                TypeParameterKind::Value { type_reference } => {
                    self.names_mathematical_data(id, type_reference)
                }
                _ => false,
            })
    }

    /// Whether the type names mathematical data that is not itself a
    /// family: a value a family may be indexed by. Probing a type here must
    /// not mint elided input lifetimes on the enclosing signature.
    pub(in crate::read) fn names_mathematical_data(
        &mut self,
        id: MachineId,
        reference: TypeReferenceHandle,
    ) -> bool {
        let saved = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Declaration,
        );
        let result = matches!(self.family_domain(id, reference), Ok(FamilyDomain::Data(_)));
        self.elision = saved;
        result
    }

    /// The declaration a type reference applies at arguments, when it is
    /// data.
    pub(super) fn names_family(&self, reference: TypeReferenceHandle) -> Option<SymbolHandle> {
        match self.typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Generic { base_symbol, .. } if base_symbol.is_valid() => {
                Some(*base_symbol)
            }
            _ => None,
        }
    }
}
