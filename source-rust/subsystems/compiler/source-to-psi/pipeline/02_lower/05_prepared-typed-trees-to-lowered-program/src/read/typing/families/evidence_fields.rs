//! Reading erased indexed-evidence fields held inside generic records and literals.

use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use super::FamilyTerm;
use super::declarations::reject_unpositioned;
use super::evidence_uses::{Applied, Held, Holders, IndexEquality, WrittenIndex};
use crate::read::Program;
use crate::source_state::data::{DataDefinition, DataMember, TypeParameterKind};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

impl Program<'_> {
    /// Checks the type of an erased field of evidence in a generic data
    /// template: each index it writes is built from the template's own value
    /// binders and numbers (`Measured<Length, Total>` holding
    /// `Vector<Length, Total>` or `Vector<Length + 1, Total>`).
    pub(in crate::read) fn evidence_field_indices(
        &self,
        id: MachineId,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        reference: TypeReferenceHandle,
    ) -> Checked<()> {
        let typed = self.typed;
        let reject = |what| reject_unpositioned(id, what);
        let TypeReferenceNode::Generic {
            arguments,
            lifetime_arguments,
            ..
        } = typed.type_reference_table.type_reference(reference)
        else {
            return Err(reject("indexed data named without its indices"));
        };
        if !lifetime_arguments.is_empty() {
            return Err(reject("indexed data named through another declaration"));
        }
        for argument in typed
            .type_reference_table
            .type_reference_handles(*arguments)
        {
            let index = self.written_index(id, &[], *argument)?;
            if !index.every_name(&mut |symbol| {
                parameters.iter().any(|parameter| {
                    parameter.symbol == symbol
                        && matches!(
                            parameter.kind,
                            TypeParameterKind::Value { .. } | TypeParameterKind::Const { .. }
                        )
                })
            }) {
                return Err(reject(
                    "erased field of evidence at an index other than a value parameter of its data or a number",
                ));
            }
        }
        Ok(())
    }

    /// Whether a type reference names data, not itself indexed, with an
    /// erased field of indexed data: data that holds evidence.
    pub(in crate::read) fn holds_evidence(&self, reference: TypeReferenceHandle) -> bool {
        self.held_data(reference)
            .is_some_and(|data| self.evidence_fields(data).next().is_some())
    }

    /// The declaration a type reference applies, when it is data that is
    /// not itself indexed.
    pub(super) fn held_data(&self, reference: TypeReferenceHandle) -> Option<&DataDefinition> {
        if !reference.is_valid() {
            return None;
        }
        let symbol = match self.typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } => *symbol,
            TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
            _ => return None,
        };
        self.typed
            .unique_data_definition_by_symbol(symbol)
            .filter(|data| !self.is_family(data))
    }

    /// The erased fields of a declaration that hold evidence of indexed
    /// data. Only a record's own fields do: a case's payload is not read.
    pub(super) fn evidence_fields<'d>(
        &'d self,
        data: &'d DataDefinition,
    ) -> impl Iterator<Item = &'d crate::source_state::data::DataField> + 'd {
        self.typed
            .data_members(data)
            .iter()
            .filter_map(|member| match member {
                DataMember::Field(field) => Some(field),
                DataMember::Variant(_) => None,
            })
            .filter(|field| {
                field.relevance == language_core::BindingRelevance::Erased
                    && self.names_indexed_data(field.type_reference)
            })
    }

    /// The evidence the erased field `field` of data typed `holder` holds:
    /// the family its declared type names, at the indices that type writes
    /// once each binder of the data stands for what `holder` applies it at.
    /// `Measured<Length, Total>` with `evidence [erased]: Vector<Length,
    /// Total>`, held as `Measured<0, 7>`, holds `Vector` at `0, 7`.
    pub(super) fn field_evidence(
        &mut self,
        id: MachineId,
        own: &[SymbolHandle],
        holder: TypeReferenceHandle,
        field: SymbolHandle,
    ) -> Checked<Option<Applied>> {
        if !field.is_valid() {
            return Ok(None);
        }
        let typed = self.typed;
        let reject = |what| reject_unpositioned(id, what);
        let Some(data) = self.held_data(holder) else {
            return Ok(None);
        };
        let Some(declared) = self
            .evidence_fields(data)
            .find(|candidate| candidate.symbol == field)
            .map(|declared| declared.type_reference)
        else {
            return Ok(None);
        };
        // What the holder applies each value binder of the data at.
        let mut applied = Vec::new();
        if let TypeReferenceNode::Generic { arguments, .. } =
            typed.type_reference_table.type_reference(holder)
        {
            let arguments = typed
                .type_reference_table
                .type_reference_handles(*arguments);
            for (parameter, argument) in typed.data_type_parameters(data).iter().zip(arguments) {
                if let TypeParameterKind::Value { .. } | TypeParameterKind::Const { .. } =
                    parameter.kind
                {
                    applied.push((parameter.symbol, self.written_index(id, &[], *argument)?));
                }
            }
        }
        let value_type = self.value_type(id, declared)?;
        let family = self
            .family_of(value_type)
            .ok_or_else(|| reject("evidence of data that is not indexed"))?
            .clone();
        let at = self
            .family_arguments(id, &family, &[], declared)?
            .into_iter()
            .map(|term| {
                term.try_to_evidence(&mut |leaf| {
                    let written = match leaf {
                        FamilyTerm::Literal(value) => WrittenIndex::Literal(*value),
                        FamilyTerm::Name(binder) => applied
                            .iter()
                            .find(|(parameter, _)| *parameter == *binder)
                            .map(|(_, written)| written.clone())
                            .ok_or_else(|| {
                                reject("evidence in a field at an index its data does not bind")
                            })?,
                        FamilyTerm::Index(_) | FamilyTerm::Payload(_) => {
                            return Err(reject(
                                "evidence in a field at an index its data does not bind",
                            ));
                        }
                        FamilyTerm::Binary(..) => unreachable!(),
                    };
                    written.to_evidence_term(own, || {
                        reject(
                            "data holding evidence at a value that is neither a number nor one of the machine's value parameters",
                        )
                    })
                })
            })
            .collect::<Checked<_>>()?;
        Ok(Some(Applied {
            record: family.record,
            at,
        }))
    }

    /// The evidence an expression names in a running machine: an erased
    /// local or formal it holds, or an erased field of evidence of data it
    /// holds in a formal or a local (`holder.evidence`). `None` when the
    /// expression names no evidence.
    pub(super) fn held_evidence(
        &mut self,
        id: MachineId,
        own: &[SymbolHandle],
        held: &Held,
        holders: &Holders,
        expression: ExpressionHandle,
    ) -> Checked<Option<Applied>> {
        let typed = self.typed;
        match typed.expression_table.expression(expression) {
            ExpressionNode::Name(path) => {
                if held.is_empty() {
                    return Ok(None);
                }
                Ok(held
                    .iter()
                    .find(|(symbol, ..)| *symbol == path.symbol)
                    .map(|(_, applied)| applied.clone()))
            }
            ExpressionNode::Member(member) => {
                if holders.is_empty() {
                    return Ok(None);
                }
                let ExpressionNode::Name(path) = typed.expression_table.expression(member.receiver)
                else {
                    return Ok(None);
                };
                let Some(&(_, holder)) = holders.iter().find(|(symbol, _)| *symbol == path.symbol)
                else {
                    return Ok(None);
                };
                self.field_evidence(id, own, holder, member.selection.field_symbol())
            }
            _ => Ok(None),
        }
    }

    /// Checks a literal of data that holds evidence: each erased field of
    /// evidence is supplied evidence the machine holds, at the index the
    /// literal's type gives that field.
    pub(super) fn evidence_in_literal(
        &mut self,
        id: MachineId,
        own: &[SymbolHandle],
        literal: ExpressionHandle,
        held: &Held,
        holders: &Holders,
        index_equalities: &mut Vec<IndexEquality>,
    ) -> Checked<()> {
        let typed = self.typed;
        let span = typed.expression_table.source_span(literal);
        let source = Some(span);
        let reject_literal = |what| crate::reject(id, crate::SourceOrigin::of(span), what);
        let ExpressionNode::StructLiteral(literal) = typed.expression_table.expression(literal)
        else {
            return Ok(());
        };
        if !literal.application_type.is_valid() {
            return Err(reject_literal(
                "literal of data holding evidence without its type",
            ));
        }
        if !self.holds_evidence(literal.application_type) {
            return Ok(());
        }
        for field in typed.expression_table.struct_fields(literal.fields) {
            let Some(expected) =
                self.field_evidence(id, own, literal.application_type, field.field_symbol)?
            else {
                continue;
            };
            let passed = self
                .held_evidence(id, own, held, holders, field.value)?
                .ok_or_else(|| {
                    crate::reject(
                        id,
                        crate::SourceOrigin::of(typed.expression_table.source_span(field.value)),
                        "evidence in a field that is no evidence the machine holds",
                    )
                })?;
            Self::require_same_indices(
                id,
                &passed,
                &expected,
                source,
                "evidence in a field at another index than the field's type takes",
                index_equalities,
            )?;
        }
        Ok(())
    }
}
