//! Normalize the total natural fragment using the ordinary typed clause reader for arithmetic.
use super::Program;
use crate::Unserved;
use crate::read::refuse_at;
use crate::source_state::data::DataMember;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::types::TypeReferenceNode;
use language_core::core_vocabulary::CoreVocabulary;
use semantic_vocabulary::{ContentProjectionScalar, MachineId};
use terminal_check_tables::Checked;

impl Program<'_> {
    pub(super) fn content_natural(
        &mut self,
        id: MachineId,
        expression: ExpressionHandle,
        subject: symbols::SymbolHandle,
        entry: symbols::SymbolHandle,
        carrier: crate::body::ValueType,
    ) -> Checked<ContentProjectionScalar> {
        let typed = self.typed;
        let table = &typed.expression_table;
        let identity = |what: &'static str| crate::publication::identity(id, what);
        let invalid = |at: ExpressionHandle, rule: &'static str| {
            crate::reject(id, crate::SourceOrigin::of(table.source_span(at)), rule)
        };
        let unsupported = || {
            refuse_at(
                id,
                Unserved::Declaration(
                    "content magnitude or endpoint outside the supported closed proof-natural fragment",
                ),
            )
        };
        if !table.expression_is_valid(expression) {
            return Err(identity("content natural expression is outside its table"));
        }
        match table.expression(expression) {
            ExpressionNode::Name(name) if !name.static_application.is_valid() => {
                let variant = name.symbol;
                if !variant.is_valid() {
                    return Err(identity("content natural name has no resolved symbol"));
                }
                let nat = typed.symbols.get(variant).parent;
                if typed.core_vocabulary(nat) != Some(CoreVocabulary::ProofNatural) {
                    return Err(unsupported());
                }
                let data = typed
                    .unique_data_definition_by_symbol(nat)
                    .ok_or_else(|| identity("proof natural lost its data declaration"))?;
                if !typed.data_members(data).iter().any(|member| matches!(member, DataMember::Variant(case)
                    if case.symbol == variant && case.name.as_str() == "Zero" && case.payload.is_empty())) {
                    return Err(invalid(
                        expression,
                        "proof natural constructor requires its payload field",
                    ));
                }
                Ok(ContentProjectionScalar::Natural("0".to_owned()))
            }
            ExpressionNode::StructLiteral(literal) => {
                if literal.zero_omitted_fields {
                    return Err(invalid(
                        expression,
                        "content natural literal cannot omit fields with `..`",
                    ));
                }
                if typed.core_vocabulary(literal.type_symbol) != Some(CoreVocabulary::ProofNatural)
                {
                    return Err(invalid(
                        expression,
                        "content natural literal must construct core Nat",
                    ));
                }
                if literal.application_type.is_valid()
                    && !matches!(typed.type_reference_table.type_reference(literal.application_type),
                        TypeReferenceNode::Named{symbol,..} if *symbol == literal.type_symbol)
                {
                    return Err(identity(
                        "proof natural literal application type disagrees with its type symbol",
                    ));
                }
                let data = typed
                    .unique_data_definition_by_symbol(literal.type_symbol)
                    .ok_or_else(|| identity("proof natural literal lost its data declaration"))?;
                let case = typed
                    .data_members(data)
                    .iter()
                    .find_map(|member| match member {
                        DataMember::Variant(case) if Some(case.symbol) == literal.case_symbol => {
                            Some(case)
                        }
                        _ => None,
                    })
                    .ok_or_else(|| {
                        identity("proof natural literal lost its variant declaration")
                    })?;
                let fields = table.struct_fields(literal.fields);
                match case.name.as_str() {
                    "Zero" if fields.is_empty() && case.payload.is_empty() => {
                        Ok(ContentProjectionScalar::Natural("0".to_owned()))
                    }
                    "Succ" => {
                        let Some([declared]) = typed.data_payload_fields(case).as_array() else {
                            return Err(identity("proof natural Succ lost its payload field"));
                        };
                        let [written] = fields else {
                            return Err(identity(
                                "proof natural Succ literal needs its single payload field",
                            ));
                        };
                        if written.field_symbol != declared.symbol || written.name != declared.name
                        {
                            return Err(identity(
                                "proof natural Succ literal names another payload field",
                            ));
                        }
                        Ok(ContentProjectionScalar::Successor(Box::new(
                            self.content_natural(id, written.value, subject, entry, carrier)?,
                        )))
                    }
                    _ => Err(identity(
                        "proof natural literal names an unknown Nat variant",
                    )),
                }
            }
            ExpressionNode::Cast(cast) => {
                let types = &typed.type_reference_table;
                let is_nat = |reference| {
                    types.contains_type_reference(reference)
                        && matches!(types.type_reference(reference), TypeReferenceNode::Named {symbol,..}
                    if typed.core_vocabulary(*symbol)==Some(CoreVocabulary::ProofNatural))
                };
                if cast.form != language_core::cast_form::CastForm::Value
                    || cast.domain != numerics::arithmetic::ArithmeticDomain::Exact
                    || !is_nat(cast.target_type)
                    || !is_nat(cast.result_type)
                    || !cast.semantic_domain.is_empty()
                    || !cast.semantic_domain_arguments.is_empty()
                    || cast.semantic_domain_symbol.is_valid()
                    || cast.semantic_domain_id != semantic_vocabulary::SemanticDomainId::NULL
                {
                    return Err(invalid(
                        expression,
                        "content natural cast must be an exact value cast to core Nat",
                    ));
                }
                // Clause reading also judges ordinary pure helper calls. A content
                // projection only permits an explicit embed of a subject field.
                let mut current = cast.value;
                let mut pending = Vec::new();
                loop {
                    match table.expression(current) {
                        ExpressionNode::Binary(binary) => {
                            pending.push(binary.right);
                            current = binary.left;
                            continue;
                        }
                        ExpressionNode::Integer(_) => (),
                        ExpressionNode::Call(call)
                            if typed
                                .symbols
                                .builtin_function_for_symbol(call.target_symbol)
                                == Some(symbols::BuiltinFunction::IntegerEmbed) =>
                        {
                            let [operand] = table.expression_handles(call.arguments) else {
                                return Err(invalid(current, "embed requires exactly one operand"));
                            };
                            let mut operand = *operand;
                            while let ExpressionNode::Member(member) = table.expression(operand) {
                                operand = member.receiver;
                            }
                            let ExpressionNode::Name(root) = table.expression(operand) else {
                                return Err(invalid(
                                    current,
                                    "content projection embed requires a subject field",
                                ));
                            };
                            if root.head_symbol != subject || root.static_application.is_valid() {
                                return Err(invalid(
                                    current,
                                    "content projection embed requires a field of the projection subject",
                                ));
                            }
                        }
                        ExpressionNode::Call(_) => {
                            return Err(invalid(
                                current,
                                "content projection cannot call arbitrary helpers",
                            ));
                        }
                        _ => return Err(unsupported()),
                    }
                    let Some(next) = pending.pop() else {
                        break;
                    };
                    current = next;
                }
                let slots = [crate::read::Slot {
                    symbol: subject,
                    value_type: carrier,
                    assignable: false,
                    homed: false,
                    erased: false,
                    borrowed: Some(language_core::ReferenceAccess::Shared),
                    borrowed_regions: crate::body::Regions::NONE,
                }];
                let scope = crate::read::contracts::ClauseScope {
                    slots: &slots,
                    values: &[None],
                    bound: &[],
                    owner: entry,
                    result: crate::read::contracts::ResultTerm::Absent(
                        "a projection body has no result in scope",
                    ),
                    subject: None,
                    formal_fields: true,
                    logical: None,
                };
                let term = self
                    .clause_term(
                        id,
                        &scope,
                        cast.value,
                        crate::read::clause_terms::ClauseUse::Integer,
                    )?
                    .integer(id)?;
                self.nonnegative_content_term(
                    id,
                    &term,
                    carrier,
                    crate::read::contracts::formal_place(id, &slots, 0)?,
                    crate::SourceOrigin::of(table.source_span(expression)),
                )
            }
            _ => Err(unsupported()),
        }
    }

    fn nonnegative_content_term(
        &self,
        id: MachineId,
        term: &semantic_vocabulary::IntegerMathTerm,
        carrier: crate::body::ValueType,
        subject: semantic_vocabulary::PlaceId,
        origin: crate::SourceOrigin,
    ) -> Checked<ContentProjectionScalar> {
        use crate::body::ValueType;
        use semantic_vocabulary::{
            CanonicalStructuralPathSegment, IntegerMathTerm, ScalarTerm, ScalarType,
        };
        let missing = || {
            refuse_at(
                id,
                Unserved::Declaration(
                    "content requires nonnegative proof arithmetic over u8/u16/u32/u64/address subject fields",
                ),
            )
        };
        let sub = |term| {
            self.nonnegative_content_term(id, term, carrier, subject, origin)
                .map(Box::new)
        };
        Ok(match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                if literal.negative() {
                    return Err(crate::reject(
                        id,
                        origin,
                        "content natural magnitude cannot be negative",
                    ));
                }
                ContentProjectionScalar::Natural(literal.magnitude().to_string())
            }
            IntegerMathTerm::Add(a, b) => ContentProjectionScalar::Add(sub(a)?, sub(b)?),
            IntegerMathTerm::Multiply(a, b) => ContentProjectionScalar::Multiply(sub(a)?, sub(b)?),
            IntegerMathTerm::Embed(term) => {
                let (root, steps, integer) = match term.as_ref() {
                    ScalarTerm::IntegerField {
                        root,
                        path,
                        scalar_type,
                        ..
                    } => (
                        *root,
                        std::borrow::Cow::Borrowed(path.as_slice()),
                        *scalar_type,
                    ),
                    ScalarTerm::StructuralRead {
                        root,
                        path,
                        scalar_type: ScalarType::Integer(ty),
                    } => (
                        *root,
                        std::borrow::Cow::Owned(
                            crate::read::contracts::static_read_path(path).ok_or_else(missing)?,
                        ),
                        *ty,
                    ),
                    _ => return Err(missing()),
                };
                if root != subject || steps.is_empty() {
                    return Err(crate::reject(
                        id,
                        origin,
                        "content projection embed requires a field of the projection subject",
                    ));
                }
                if !integer.is_address()
                    && (integer.sign() != semantic_vocabulary::IntegerSign::Unsigned
                        || !matches!(integer.bits(), Some(8 | 16 | 32 | 64)))
                {
                    return Err(crate::reject(
                        id,
                        origin,
                        "content projection embed accepts only u8, u16, u32, u64, or address fields",
                    ));
                }
                let mut value = carrier;
                let mut names = Vec::with_capacity(steps.len());
                for step in steps.iter().copied() {
                    let (
                        ValueType::Record(record, ..),
                        CanonicalStructuralPathSegment::Field(field),
                    ) = (value, step)
                    else {
                        return Err(missing());
                    };
                    let field = self
                        .data_type(id, record)?
                        .fields()
                        .iter()
                        .find(|part| part.id == field)
                        .ok_or_else(|| {
                            crate::publication::identity(
                                id,
                                "content projection field is outside its declared carrier",
                            )
                        })?;
                    names.push(field.identity.clone());
                    value = field.value_type;
                }
                if !matches!(value, ValueType::Scalar(ScalarType::Integer(ty),_) if ty==integer) {
                    return Err(crate::publication::identity(
                        id,
                        "content projection field changed its scalar integer type",
                    ));
                }
                ContentProjectionScalar::RuntimeScalarEmbedding(names)
            }
            _ => return Err(missing()),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{RecordField, RecordType, StorageShape, ValueType};
    use crate::read::places::RecordSource;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{NamePath, TableCastExpression};
    use crate::source_state::name::Identifier;
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use crate::source_symbols::SymbolTableBuilder;
    use language_core::cast_form::CastForm;
    use numerics::arithmetic::ArithmeticDomain;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, IntegerMathLiteral, IntegerMathTerm, IntegerSign,
        IntegerType, PlaceId, ScalarReadProjection, ScalarTerm, ScalarType, StructuralFieldId,
    };
    use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::Unsupported;
    use terminal_psi::StructuralMultiplicity;

    #[test]
    fn content_natural_and_terms_refuse_outside_closed_fragment_as_unsupported() {
        let nat_source = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/core/math/nat.omg"
        ));
        let nat_pos = nat_source
            .find("Nat")
            .expect("bundled core math/nat.omg declares Nat");
        let mut sources = crate::source_inputs::SourceMap::default();
        let nat_src_id = sources
            .add_checked_instance(
                "core/math/nat.omg".into(),
                nat_source,
                "core".into(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let mut symbols = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (
                    SymbolKind::Data,
                    SymbolNameRef::OwnedSource {
                        value: "Nat",
                        source_span: source_text::SourceSpan::new(
                            nat_src_id,
                            source_text::Span::new(nat_pos, nat_pos + "Nat".len()),
                        ),
                    },
                ),
                (SymbolKind::Data, SymbolNameRef::Static("NotNat")),
                (SymbolKind::Data, SymbolNameRef::Static("Subject")),
                (SymbolKind::Parameter, SymbolNameRef::Static("self")),
                (SymbolKind::Machine, SymbolNameRef::Static("entry")),
            ],
        );
        let handles: Vec<_> = children.handles().collect();
        let nat_sym = handles[0];
        let not_nat_sym = handles[1];
        let subject_data_sym = handles[2];
        let subject_param = handles[3];
        let entry_sym = handles[4];
        let not_nat_variant = SymbolTableBuilder::child_handles(symbols.insert_children(
            not_nat_sym,
            [(SymbolKind::Variant, SymbolNameRef::Static("Other"))],
        ))
        .next()
        .unwrap();
        let _ = subject_data_sym;

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let nat_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: nat_sym,
            name: Identifier::generated("Nat"),
        });
        let bool_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let non_nat_name = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("Other")],
            not_nat_variant,
            not_nat_variant,
        ));
        let cast_non_closed =
            typed
                .expression_table
                .insert(ExpressionNode::Cast(TableCastExpression {
                    value: bool_expr,
                    target_type: nat_ref,
                    operand_type: TypeReferenceHandle::invalid(),
                    recast_storage_type: TypeReferenceHandle::invalid(),
                    result_type: nat_ref,
                    target_label: arena::HandleSpan::empty(),
                    domain: ArithmeticDomain::Exact,
                    semantic_domain: arena::HandleSpan::empty(),
                    semantic_domain_arguments: arena::HandleSpan::empty(),
                    semantic_domain_symbol: SymbolHandle::invalid(),
                    semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
                    form: CastForm::Value,
                }));

        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).unwrap();
        let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
        let u64_scalar = ScalarType::Integer(u64_int);
        let field_id = StructuralFieldId::new(1).unwrap();
        let subject_record = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "Subject".into(),
                shape: StorageShape::Record(vec![RecordField {
                    id: field_id,
                    identity: "count".into(),
                    value_type: ValueType::plain(u64_scalar),
                    byte_predicates: Default::default(),
                }]),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource::default(),
        );
        let carrier = ValueType::record(subject_record);
        let origin = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let place = PlaceId::new(1).unwrap();

        // `content_natural` lines 46, 186, 226:
        assert_eq!(
            program
                .content_natural(id, non_nat_name, subject_param, entry_sym, carrier)
                .unwrap_err()
                .reason,
            Unsupported
        );
        assert_eq!(
            program
                .content_natural(id, cast_non_closed, subject_param, entry_sym, carrier)
                .unwrap_err()
                .reason,
            Unsupported
        );
        assert_eq!(
            program
                .content_natural(id, bool_expr, subject_param, entry_sym, carrier)
                .unwrap_err()
                .reason,
            Unsupported
        );

        // `nonnegative_content_term` lines 281, 284, 311, 335:
        // 1. StructuralRead with fixed index segment -> static_read_path returns None (line 281).
        let indexed_read = IntegerMathTerm::Embed(Box::new(ScalarTerm::StructuralRead {
            root: place,
            path: vec![ScalarReadProjection::Static(
                CanonicalStructuralPathSegment::FixedIndex(0),
            )],
            scalar_type: u64_scalar,
        }));
        assert_eq!(
            program
                .nonnegative_content_term(id, &indexed_read, carrier, place, origin)
                .unwrap_err()
                .reason,
            Unsupported
        );
        // 2. Non-field/non-structural-read ScalarTerm inside Embed (line 284).
        let non_field_embed = IntegerMathTerm::Embed(Box::new(ScalarTerm::Boolean(true)));
        assert_eq!(
            program
                .nonnegative_content_term(id, &non_field_embed, carrier, place, origin)
                .unwrap_err()
                .reason,
            Unsupported
        );
        // 3. Non-Field segment in ScalarTerm::IntegerField (line 311).
        let deref_embed = IntegerMathTerm::Embed(Box::new(ScalarTerm::IntegerField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: place,
            path: vec![CanonicalStructuralPathSegment::Referent],
            scalar_type: u64_int,
        }));
        assert_eq!(
            program
                .nonnegative_content_term(id, &deref_embed, carrier, place, origin)
                .unwrap_err()
                .reason,
            Unsupported
        );
        // 4. Non-add/multiply arithmetic (Subtract, line 335).
        let sub_term = IntegerMathTerm::Subtract(
            Box::new(IntegerMathTerm::IntegerLiteral(
                IntegerMathLiteral::new(false, 1).unwrap(),
            )),
            Box::new(IntegerMathTerm::IntegerLiteral(
                IntegerMathLiteral::new(false, 0).unwrap(),
            )),
        );
        assert_eq!(
            program
                .nonnegative_content_term(id, &sub_term, carrier, place, origin)
                .unwrap_err()
                .reason,
            Unsupported
        );
    }
}
