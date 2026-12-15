//! Every record pattern keeps the record and fields typing selected for it.
//! A positional row names a place, and `..` waives the remaining fields;
//! typing resolves those and named rows against the same declared record.
//! Later stages read those identities without looking the names up again.
//!
//! `wiki/spec/language/patterns.md`, "Data and case decomposition": "A
//! positional pattern binds fields by position; binding names need not match
//! declaration names. These positions are semantic declaration order", and
//! "positional patterns have the corresponding exact arity. An explicit `..`
//! may waive the remaining components."
//!
//! A positional or rest pattern whose subject has no record known here is
//! refused: no later stage could still give a place its field.

use crate::expressions::call_results::peel;
use crate::expressions::expression::table::lowerer::resolved_data_definition_for_type;
use crate::expressions::expression::table::member_binding::declared_type;
use crate::lowerer::exact_field_symbol;
use crate::source_resolved as resolved;
use diagnostics::{Diagnostic, TypingRefusalKind};
use language_core::PatternSelector;
use resolved::data::{DataDefinition, DataField, DataMember, DataVariant};
use resolved::expression::{ExpressionHandle, ExpressionTable, MatchFieldAction, TableMatchField};
use resolved::types::TypeReference;
use source_text::SourceSpan;

/// A record and its fields in declaration order, which is the order a
/// positional pattern counts in.
pub(crate) struct Record<'program> {
    pub(crate) definition: &'program DataDefinition,
    pub(crate) fields: Vec<&'program DataField>,
}

/// A sum case and its payload fields in declaration order.
pub(crate) struct CasePattern<'program> {
    pub(crate) sum: &'program DataDefinition,
    pub(crate) variant: &'program DataVariant,
    pub(crate) fields: Vec<&'program DataField>,
}

/// The nominal head a `let Pattern = subject;` names: either a record or one
/// case of a sum.
pub(crate) enum PatternHead<'program> {
    Record(Record<'program>),
    Case(CasePattern<'program>),
}

/// Why a subject has no fields for a pattern to select.
pub(crate) enum NoRecord<'program> {
    /// The subject's type is not declared where the pattern stands.
    UnknownType,
    /// The subject is a scalar, a collection or another value with no fields.
    NotData,
    /// The subject is a sum, which is matched by case.
    Sum(&'program DataDefinition),
}

/// The record `subject` holds, read from the declaration of the value it
/// names. References and domain constraints do not change the record.
pub(crate) fn subject_record<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    expressions: &ExpressionTable,
    subject: ExpressionHandle,
) -> Result<Record<'program>, NoRecord<'program>> {
    subject_record_within(program, expressions, subject, 0)
}

/// `subject_record` for a caller already `depth` steps into one chain of
/// declared types, which keeps a cyclic initializer from recursing forever.
pub(crate) fn subject_record_within<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    expressions: &ExpressionTable,
    subject: ExpressionHandle,
    depth: usize,
) -> Result<Record<'program>, NoRecord<'program>> {
    let declared =
        declared_type(program, expressions, subject, depth).ok_or(NoRecord::UnknownType)?;
    declared_record(program, declared)
}

/// The record a declared type names.
pub(crate) fn declared_record<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    declared: &'program TypeReference,
) -> Result<Record<'program>, NoRecord<'program>> {
    let carrier = peel(program, declared);
    let Some(definition) = resolved_data_definition_for_type(program, carrier) else {
        let named = match carrier {
            TypeReference::Named { symbol, .. } => Some(*symbol),
            TypeReference::Generic(application) => Some(application.base_symbol),
            _ => None,
        };
        // A data type whose definition is not in reach may still be a
        // record. A builtin, a type parameter or a collection never is.
        return Err(match named {
            Some(symbol)
                if !symbol.is_valid()
                    || program.symbols.get(symbol).kind == symbols::SymbolKind::Data =>
            {
                NoRecord::UnknownType
            }
            _ => NoRecord::NotData,
        });
    };
    defined_record(program, definition)
}

struct SelectedFields {
    inline_mask: u64,
    overflow: Option<Vec<bool>>,
}

impl SelectedFields {
    fn new(len: usize) -> Self {
        Self {
            inline_mask: 0,
            overflow: (len > 64).then(|| vec![false; len]),
        }
    }

    fn mark(&mut self, position: usize) {
        if let Some(vec) = &mut self.overflow {
            vec[position] = true;
        } else {
            self.inline_mask |= 1u64 << position;
        }
    }

    fn is_marked(&self, position: usize) -> bool {
        if let Some(vec) = &self.overflow {
            vec[position]
        } else {
            (self.inline_mask & (1u64 << position)) != 0
        }
    }
}

/// The fields of one data definition, when it declares fields and no case.
pub(crate) fn defined_record<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    definition: &'program DataDefinition,
) -> Result<Record<'program>, NoRecord<'program>> {
    // Two definitions under one symbol give a place no single field.
    if definition.symbol.is_valid() {
        let Some((_, has_duplicate)) = program.data_definitions.symbol_position(definition.symbol)
        else {
            return Err(NoRecord::UnknownType);
        };
        if has_duplicate {
            return Err(NoRecord::UnknownType);
        }
    } else {
        let mut matches = 0usize;
        for other in &program.data_definitions {
            if other.symbol == definition.symbol {
                matches += 1;
                if matches > 1 {
                    return Err(NoRecord::UnknownType);
                }
            }
        }
        if matches != 1 {
            return Err(NoRecord::UnknownType);
        }
    }
    let members = program.data_members(definition.members);
    let mut fields = Vec::with_capacity(members.len());
    for member in members {
        match member {
            DataMember::Field(field) if exact_field_symbol(program, definition.symbol, field) => {
                fields.push(field);
            }
            DataMember::Field(_) => return Err(NoRecord::UnknownType),
            DataMember::Variant(_) => return Err(NoRecord::Sum(definition)),
        }
    }
    Ok(Record { definition, fields })
}

/// The field at `position` of the record `receiver` holds, for the read a
/// positional pattern generates. `at` is where the pattern wrote that place.
pub(crate) fn positional_field<'program>(
    expressions: &ExpressionTable,
    receiver: ExpressionHandle,
    position: u32,
    at: SourceSpan,
    record: Result<Record<'program>, NoRecord<'program>>,
) -> Result<&'program DataField, Diagnostic> {
    let record =
        record.map_err(|reason| no_positional_decomposition(expressions, receiver, reason, at))?;
    record
        .fields
        .get(position as usize)
        .copied()
        .ok_or_else(|| too_many_components(&record, position as usize + 1, at))
}

/// One row of a pattern after its subject's record gave it a field.
pub(crate) struct FieldRow<'program> {
    pub(crate) field: &'program DataField,
    pub(crate) action: MatchFieldAction,
    /// False for a field the pattern did not write and its `..` waives.
    pub(crate) written: bool,
}

pub(crate) struct FieldRows<'program> {
    pub(crate) record: symbols::SymbolHandle,
    pub(crate) fields: Vec<FieldRow<'program>>,
}

/// The rows of a pattern over `subject`, each naming one declared field.
///
/// Named case payloads keep their existing case-selection path. A named
/// subject whose record is not known here stays unresolved and grants no
/// record identity. An explicit `let` head can supply its declared record;
/// lowering still checks that the actual subject holds that record.
pub(crate) fn field_rows<'program>(
    expressions: &ExpressionTable,
    subject: ExpressionHandle,
    rows: &[TableMatchField],
    record: Result<Record<'program>, NoRecord<'program>>,
) -> Result<Option<FieldRows<'program>>, Diagnostic> {
    let mut names_only = true;
    let mut positional = false;
    for row in rows {
        match row.selector {
            PatternSelector::Name => {}
            PatternSelector::Position(_) => {
                names_only = false;
                positional = true;
            }
            PatternSelector::Rest => {
                names_only = false;
            }
        }
    }
    let record = match record {
        Ok(record) => record,
        Err(_) if names_only => return Ok(None),
        Err(reason) => {
            let whole = written_span(rows, expressions.source_span(subject));
            return Err(if positional {
                no_positional_decomposition(expressions, subject, reason, whole)
            } else {
                no_rest(expressions, subject, reason, whole)
            });
        }
    };
    let mut selected = SelectedFields::new(record.fields.len());
    let mut resolved = Vec::with_capacity(record.fields.len());
    let mut components = 0usize;
    let mut rest = None;
    for row in rows {
        match row.selector {
            PatternSelector::Position(position) => {
                components += 1;
                let Some(field) = record.fields.get(position as usize).copied() else {
                    let written = rows
                        .iter()
                        .filter(|row| matches!(row.selector, PatternSelector::Position(_)))
                        .count();
                    return Err(too_many_components(
                        &record,
                        written,
                        row.member.source_span(),
                    ));
                };
                selected.mark(position as usize);
                resolved.push(FieldRow {
                    field,
                    action: row.action.clone(),
                    written: true,
                });
            }
            PatternSelector::Name => {
                let mut named = record
                    .fields
                    .iter()
                    .enumerate()
                    .filter(|(_, field)| field.name.as_str() == row.member.as_str());
                let Some((position, field)) = named.next() else {
                    return Err(Diagnostic::error(format!(
                        "`{}` has no field `{}` for this pattern to name",
                        record.definition.name.as_str(),
                        row.member.as_str()
                    ))
                    .with_refusal_kind(TypingRefusalKind::PatternFieldNotFound)
                    .with_source_span(row.member.source_span()));
                };
                if named.next().is_some() {
                    return Err(Diagnostic::error(format!(
                        "`{}` has more than one field `{}` for this pattern to name",
                        record.definition.name.as_str(),
                        row.member.as_str()
                    ))
                    .with_refusal_kind(TypingRefusalKind::PatternFieldAmbiguous)
                    .with_source_span(row.member.source_span()));
                }
                selected.mark(position);
                resolved.push(FieldRow {
                    field,
                    action: row.action.clone(),
                    written: true,
                });
            }
            PatternSelector::Rest => rest = Some(row),
        }
    }
    match rest {
        // `..` is the last row: it waives every field no earlier row took.
        Some(_) => {
            for (position, field) in record.fields.iter().enumerate() {
                if !selected.is_marked(position) {
                    resolved.push(FieldRow {
                        field,
                        action: MatchFieldAction::Waive,
                        written: false,
                    });
                }
            }
        }
        None if positional && components != record.fields.len() => {
            let whole = written_span(rows, expressions.source_span(subject));
            return Err(Diagnostic::error(format!(
                "this pattern has {}, but `{}` has {}: give every field a place in declaration \
                 order, or end the pattern with `..` to waive the rest",
                counted(components, "component"),
                record.definition.name.as_str(),
                counted(record.fields.len(), "field"),
            ))
            .with_refusal_kind(TypingRefusalKind::PatternArityMismatch)
            .with_source_span(whole));
        }
        None => {}
    }
    Ok(Some(FieldRows {
        record: record.definition.symbol,
        fields: resolved,
    }))
}

/// The span from a pattern's first written row to its last.
fn written_span(rows: &[TableMatchField], otherwise: SourceSpan) -> SourceSpan {
    let mut spans = rows
        .iter()
        .map(|row| row.member.source_span())
        .filter(|span| span.span.start != span.span.end);
    let Some(first) = spans.next() else {
        return otherwise;
    };
    let last = spans.next_back().unwrap_or(first);
    if first.source_id != last.source_id {
        return first;
    }
    SourceSpan::new(
        first.source_id,
        source_text::Span::new(first.span.start, last.span.end),
    )
}

/// Use the authored spelling when available. An inferred temporary that
/// holds a computed subject has no source name to show the reader.
fn shown(expressions: &ExpressionTable, subject: ExpressionHandle) -> String {
    let authored = expressions.materialization_source(subject);
    let subject = if authored.is_valid() {
        authored
    } else {
        subject
    };
    if let resolved::expression::ExpressionNode::Name(path) = expressions.expression(subject)
        && expressions
            .name_path_members(path.members)
            .iter()
            .all(|name| {
                let at = name.source_span().span;
                at.start == at.end
            })
    {
        return "the subject expression".to_owned();
    }
    format!("`{}`", expressions.display_name(subject))
}

fn counted(count: usize, noun: &str) -> String {
    if count == 1 {
        format!("1 {noun}")
    } else {
        format!("{count} {noun}s")
    }
}

fn too_many_components(record: &Record<'_>, written: usize, at: SourceSpan) -> Diagnostic {
    Diagnostic::error(format!(
        "this pattern has {}, but `{}` has only {}",
        counted(written, "component"),
        record.definition.name.as_str(),
        counted(record.fields.len(), "field"),
    ))
    .with_refusal_kind(TypingRefusalKind::PatternArityMismatch)
    .with_source_span(at)
}

fn no_positional_decomposition(
    expressions: &ExpressionTable,
    subject: ExpressionHandle,
    reason: NoRecord<'_>,
    at: SourceSpan,
) -> Diagnostic {
    let subject = shown(expressions, subject);
    Diagnostic::error(match reason {
        NoRecord::Sum(sum) => format!(
            "a positional pattern decomposes a record into its fields, and {subject} is the \
             sum `{}`: match its cases instead",
            sum.name.as_str()
        ),
        NoRecord::NotData => format!(
            "a positional pattern decomposes a record into its fields, and {subject} is not a \
             record"
        ),
        NoRecord::UnknownType => format!(
            "a positional pattern selects fields by their place in the subject's record, and \
             the record of {subject} is not declared here: give {subject} a declared record \
             type"
        ),
    })
    .with_refusal_kind(TypingRefusalKind::PatternSubjectNotRecord)
    .with_source_span(at)
}

fn no_rest(
    expressions: &ExpressionTable,
    subject: ExpressionHandle,
    reason: NoRecord<'_>,
    at: SourceSpan,
) -> Diagnostic {
    let subject = shown(expressions, subject);
    Diagnostic::error(match reason {
        NoRecord::Sum(sum) => format!(
            "`..` waives the remaining fields of a record, and {subject} is the sum `{}`: \
             match its cases instead",
            sum.name.as_str()
        ),
        NoRecord::NotData => {
            format!("`..` waives the remaining fields of a record, and {subject} is not a record")
        }
        NoRecord::UnknownType => format!(
            "`..` waives the fields this pattern does not name, and the record of {subject} \
             is not declared here: give {subject} a declared record type"
        ),
    })
    .with_refusal_kind(TypingRefusalKind::PatternSubjectNotRecord)
    .with_source_span(at)
}

/// Resolve an already selected variant to the payload roster shared by
/// local decomposition, match arms and transition dispatch.
pub(crate) fn selected_case<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    symbol: symbols::SymbolHandle,
    name: &str,
    at: SourceSpan,
) -> Result<CasePattern<'program>, Diagnostic> {
    let refused = |kind: TypingRefusalKind, message: String| {
        Err(Diagnostic::error(message)
            .with_refusal_kind(kind)
            .with_source_span(at))
    };
    let mut found = None;
    let parent = program.symbols.get(symbol).parent;
    if let Some(definition) = program.data_definitions.unique_by_symbol(parent) {
        for member in program.data_members(definition.members) {
            if let DataMember::Variant(variant) = member
                && variant.symbol == symbol
                && found.replace((definition, variant)).is_some()
            {
                return refused(
                    TypingRefusalKind::PatternHeadNotRecord,
                    format!("`{name}` resolves to more than one case declaration"),
                );
            }
        }
    }
    if found.is_none() {
        for definition in &program.data_definitions {
            for member in program.data_members(definition.members) {
                if let DataMember::Variant(variant) = member
                    && variant.symbol == symbol
                    && found.replace((definition, variant)).is_some()
                {
                    return refused(
                        TypingRefusalKind::PatternHeadNotRecord,
                        format!("`{name}` resolves to more than one case declaration"),
                    );
                }
            }
        }
    }
    let Some((sum, variant)) = found else {
        return refused(
            TypingRefusalKind::PatternHeadNotRecord,
            format!("`{name}` does not name a declared sum case"),
        );
    };
    let fields = program
        .data_payload_fields(variant.payload)
        .iter()
        .collect();
    Ok(CasePattern {
        sum,
        variant,
        fields,
    })
}

/// Resolve each written field within the selected case only.
pub(crate) fn case_field_rows<'program>(
    expressions: &ExpressionTable,
    subject: ExpressionHandle,
    rows: &[TableMatchField],
    case: &CasePattern<'program>,
) -> Result<FieldRows<'program>, Diagnostic> {
    let mut selected = SelectedFields::new(case.fields.len());
    let mut resolved = Vec::with_capacity(case.fields.len());
    let mut rest = None;
    for row in rows {
        match row.selector {
            PatternSelector::Position(_) => {
                let whole = written_span(rows, expressions.source_span(subject));
                return Err(Diagnostic::error(format!(
                    "a case pattern names payload fields of `{}::{}` in braces, not by position",
                    case.sum.name.as_str(),
                    case.variant.name.as_str(),
                ))
                .with_refusal_kind(TypingRefusalKind::PatternSubjectNotRecord)
                .with_source_span(whole));
            }
            PatternSelector::Name => {
                let mut named = case
                    .fields
                    .iter()
                    .enumerate()
                    .filter(|(_, field)| field.name.as_str() == row.member.as_str());
                let Some((position, field)) = named.next() else {
                    return Err(Diagnostic::error(format!(
                        "`{}::{}` has no payload field `{}` for this pattern to name",
                        case.sum.name.as_str(),
                        case.variant.name.as_str(),
                        row.member.as_str()
                    ))
                    .with_refusal_kind(TypingRefusalKind::PatternFieldNotFound)
                    .with_source_span(row.member.source_span()));
                };
                if named.next().is_some() {
                    return Err(Diagnostic::error(format!(
                        "`{}::{}` has more than one payload field `{}` for this pattern to name",
                        case.sum.name.as_str(),
                        case.variant.name.as_str(),
                        row.member.as_str()
                    ))
                    .with_refusal_kind(TypingRefusalKind::PatternFieldAmbiguous)
                    .with_source_span(row.member.source_span()));
                }
                selected.mark(position);
                resolved.push(FieldRow {
                    field,
                    action: row.action.clone(),
                    written: true,
                });
            }
            PatternSelector::Rest => rest = Some(row),
        }
    }
    if rest.is_some() {
        for (position, field) in case.fields.iter().enumerate() {
            if !selected.is_marked(position) {
                resolved.push(FieldRow {
                    field,
                    action: MatchFieldAction::Waive,
                    written: false,
                });
            }
        }
    }
    Ok(FieldRows {
        record: case.variant.symbol,
        fields: resolved,
    })
}

/// `let Pair { first, second } = subject;` or `let Shape::Circle { radius } = subject;`
/// names the record or sum case it decomposes. The name has to match the subject's own
/// declaration: a pattern that named another type would bind fields the subject does not have.
///
/// A subject whose data declaration is not known here passes: the lowered-form
/// reader still compares the marker's record or case with the value it opens,
/// and the lowered-form checker requires live facts proving a case pattern irrefutable.
pub(crate) fn check_head<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    expressions: &ExpressionTable,
    subject: ExpressionHandle,
    head: &resolved::types::TypeReferenceNode,
) -> Result<PatternHead<'program>, Diagnostic> {
    use resolved::types::TypeReferenceNode;
    let (symbol, name, at) = match head {
        TypeReferenceNode::Named { symbol, name } => (*symbol, name.as_str(), name.source_span()),
        TypeReferenceNode::Generic {
            base_symbol,
            base_name,
            ..
        } => (*base_symbol, base_name.as_str(), base_name.source_span()),
        _ => {
            return Err(Diagnostic::error(
                "a data pattern names the record or case it decomposes, and this is not a data or case name",
            )
            .with_refusal_kind(TypingRefusalKind::PatternHeadNotRecord)
            .with_source_span(expressions.source_span(subject)));
        }
    };
    let refused = |kind: TypingRefusalKind, message: String| {
        Err(Diagnostic::error(message)
            .with_refusal_kind(kind)
            .with_source_span(at))
    };
    if symbol.is_valid() && program.symbols.get(symbol).kind == symbols::SymbolKind::Variant {
        let case = selected_case(program, symbol, name, at)?;
        let sum = case.sum;
        return match subject_record(program, expressions, subject) {
            Err(NoRecord::Sum(actual)) if actual.symbol == sum.symbol => {
                Ok(PatternHead::Case(case))
            }
            Err(NoRecord::Sum(actual)) => {
                let shown = shown(expressions, subject);
                refused(
                    TypingRefusalKind::PatternRecordMismatch,
                    format!(
                        "this pattern names `{name}`, which is a case of `{}`, but {shown} is a `{}`",
                        sum.name.as_str(),
                        actual.name.as_str()
                    ),
                )
            }
            Ok(actual) => {
                let shown = shown(expressions, subject);
                refused(
                    TypingRefusalKind::PatternRecordMismatch,
                    format!(
                        "this pattern names `{name}`, which is a case of the sum `{}`, but {shown} is \
                         the record `{}`",
                        sum.name.as_str(),
                        actual.definition.name.as_str()
                    ),
                )
            }
            Err(NoRecord::NotData) => {
                let shown = shown(expressions, subject);
                refused(
                    TypingRefusalKind::PatternSubjectNotRecord,
                    format!(
                        "this pattern names `{name}`, which is a case of `{}`, but {shown} is not a sum",
                        sum.name.as_str()
                    ),
                )
            }
            Err(NoRecord::UnknownType) => Ok(PatternHead::Case(case)),
        };
    }
    let definition = program.data_definitions.by_symbol(symbol);
    let named = match definition
        .ok_or(NoRecord::NotData)
        .and_then(|definition| defined_record(program, definition))
    {
        Ok(record) => record,
        Err(NoRecord::Sum(sum)) => {
            return refused(
                TypingRefusalKind::PatternHeadNotRecord,
                format!(
                    "a `let` pattern decomposes a record or a specific case, and `{}` is a sum: \
                     name the proved case or match its cases instead",
                    sum.name.as_str()
                ),
            );
        }
        Err(NoRecord::NotData | NoRecord::UnknownType) => {
            return refused(
                TypingRefusalKind::PatternHeadNotRecord,
                format!(
                    "`{name}` does not name a record or sum case: a `let` pattern names the \
                     record or proved case it decomposes"
                ),
            );
        }
    };
    match subject_record(program, expressions, subject) {
        Ok(actual) if actual.definition.symbol == named.definition.symbol => {
            Ok(PatternHead::Record(named))
        }
        Ok(actual) => {
            let shown = shown(expressions, subject);
            refused(
                TypingRefusalKind::PatternRecordMismatch,
                format!(
                    "this pattern names `{name}`, but {shown} is a `{}`",
                    actual.definition.name.as_str()
                ),
            )
        }
        Err(NoRecord::Sum(sum)) => {
            let shown = shown(expressions, subject);
            refused(
                TypingRefusalKind::PatternSubjectNotRecord,
                format!(
                    "this pattern names the record `{name}`, but {shown} is the sum `{}`: match its \
                     cases instead",
                    sum.name.as_str()
                ),
            )
        }
        Err(NoRecord::NotData) => {
            let shown = shown(expressions, subject);
            refused(
                TypingRefusalKind::PatternSubjectNotRecord,
                format!("this pattern names the record `{name}`, but {shown} is not a record"),
            )
        }
        Err(NoRecord::UnknownType) => Ok(PatternHead::Record(named)),
    }
}
