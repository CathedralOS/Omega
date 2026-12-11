//! Byte literals and views use Terminal's byte representation with immutable
//! backing and no nominal data declaration.
use crate::read::refuse_at;

use crate::body::Qualification;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use language_core::ReferenceAccess;
use semantic_vocabulary::ByteSequencePredicateSet;
use semantic_vocabulary::{MachineId, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

use crate::read::{Program, places::RecordSource};
use crate::{
    Expression, ExpressionKind, RecordType, SourceOrigin, StorageShape, Unserved, ValueType,
};

/// Refuses a broken Stage 03/04 typed-tree handoff or internal stage-05 table
/// invariant rather than reporting it as an unimplemented language feature.
fn foreign(machine: MachineId, detail: impl Into<String>) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            machine,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

// Share the same reference/region owner between reading and source export; a
// shape tag alone cannot establish byte origin.
//
// Use the occurrence's retained lifetime owner when typed trees have one;
// otherwise fall back to `lexical_owner` (the declaring data type for fields,
// per lifetimes.md).
pub(in crate::read) fn source_byte_view(
    typed: &crate::source_state::TypedTrees,
    view: &crate::source_state::SourceSliceApplication,
    lexical_owner: SymbolHandle,
    machine: MachineId,
) -> Checked<Option<SourceByteView>> {
    let no_span = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let Some(access) = view.access else {
        return Ok(None);
    };
    let domains = byte_view_domains(typed, &view.referent, machine)?;
    let element = view
        .element
        .scope
        .supplied_type_reference(typed, view.element.reference)
        .map_err(|reason| foreign(machine, reason))?;
    let TypeReferenceNode::Named { symbol, .. } =
        typed.type_reference_table.type_reference(element.reference)
    else {
        return Ok(None);
    };
    let Some(atom) = typed.symbols.builtin_type_atom(*symbol) else {
        return Ok(None);
    };
    let element_type = element.reference;
    let scalar = crate::read::types::atom_type(atom, machine)?;
    if !matches!(scalar, semantic_vocabulary::ScalarType::Integer(integer)
        if integer.bits() == Some(8) && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && !integer.is_address())
    {
        return Ok(None);
    }
    let access = match access {
        ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
        ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
        ReferenceAccess::WriteOnly => {
            return Err(crate::reject(machine, no_span, "write-only byte view"));
        }
    };
    // Reject domain-qualified mutable views (structural_access.md): writes would
    // need to preserve predicates on every lending place.
    if access != StructuralAccess::SharedBorrow && !domains.is_empty() {
        return Err(crate::reject(
            machine,
            no_span,
            "a mutable byte view cannot carry a domain qualification",
        ));
    }
    let owner = match typed
        .type_reference_table
        .operand_lifetime_owner(view.reference.reference)
    {
        retained if retained.is_valid() => retained,
        _ => lexical_owner,
    };
    crate::read::places::reference_lifetime_declared(
        typed,
        machine,
        view.reference.reference,
        owner,
    )?;
    // Qualified and unqualified views share one descriptor row; domains stay on
    // the value's qualification (`view_type`).
    let identity = view
        .reference
        .scope
        .carrier_identity_in_region_scope(typed, view.reference.reference, owner)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| foreign(machine, "byte view has no complete owned region identity"))?;
    Ok(Some(SourceByteView {
        carrier: ByteSequenceCarrier::BorrowedView {
            access: Some(access),
        },
        identity,
        domains,
        element_type,
    }))
}

/// Parsed byte view metadata: descriptor kind, row identity, and referent domains.
pub(in crate::read) struct SourceByteView {
    pub(in crate::read) carrier: ByteSequenceCarrier,
    pub(in crate::read) identity: String,
    pub(in crate::read) domains: Vec<crate::body::DomainInstance>,
    pub(in crate::read) element_type: TypeReferenceHandle,
}

/// Verifies the source type matches the emitted byte view descriptor.
/// Mutable formals keep loan access beside the slice; owned descriptors keep it inside.
pub(in crate::read) fn byte_view_matches_carrier(
    typed: &crate::source_state::TypedTrees,
    machine: MachineId,
    application: &crate::source_state::SourceTypeApplication,
    owner: SymbolHandle,
    carrier: ByteSequenceCarrier,
    identity: &str,
) -> Checked<bool> {
    let Some(view) =
        crate::read::source_views::source_view(typed, application.clone(), owner, machine)?
    else {
        return Ok(false);
    };
    let crate::read::source_views::SourceViewKind::Bytes(bytes) = &view.kind else {
        return Ok(false);
    };
    Ok(
        if matches!(carrier, ByteSequenceCarrier::BorrowedView { access: None }) {
            matches!(
                bytes.carrier,
                ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow)
                }
            ) && mutable_byte_formal_identity(typed, machine, &view.slice)? == identity
        } else {
            bytes.carrier == carrier && bytes.identity == identity
        },
    )
}

/// Matches a byte record back to its exact source row and role, not just geometry.
pub(in crate::read) fn byte_record_source_matches(
    typed: &crate::source_state::TypedTrees,
    machine: MachineId,
    declaration: &RecordType,
    source: &RecordSource,
) -> Checked<bool> {
    let StorageShape::ByteSequence(carrier) = declaration.shape else {
        return Ok(false);
    };
    if source.declaration.is_valid() || !source.fields.is_empty() || !source.cases.is_empty() {
        return Ok(false);
    }
    match &source.application {
        Some(application) if application.substitutions.is_empty() => byte_view_matches_carrier(
            typed,
            machine,
            application,
            source.region_owner,
            carrier,
            &declaration.identity,
        ),
        Some(_) => Ok(false),
        None => Ok(carrier.is_shared_readable_view()),
    }
}

// Formal and source record share the slice identity; the parameter owns access and region.
pub(in crate::read) fn mutable_byte_formal_identity(
    typed: &crate::source_state::TypedTrees,
    machine: MachineId,
    view: &crate::source_state::SourceSliceApplication,
) -> Checked<String> {
    let malformed = || foreign(machine, "byte view formal without its declared slice");
    if view.access != Some(ReferenceAccess::Mutable) {
        return Err(malformed());
    }
    if view.referent.reference != view.slice.reference {
        return Err(malformed());
    }
    let identity = typed
        .type_identity_text(view.slice.type_identity(typed))
        .filter(|identity| !identity.is_empty())
        .ok_or_else(malformed)?;
    Ok(identity)
}

/// Reads the declared domains on a view's referent in written order.
///
/// Primitive byte predicates use compact byte checks; other domains contribute
/// normal structural predicates at casts, calls, and storage uses.
pub(in crate::read) fn byte_view_domains(
    typed: &crate::source_state::TypedTrees,
    referee: &crate::source_state::SourceTypeApplication,
    machine: MachineId,
) -> Checked<Vec<crate::body::DomainInstance>> {
    use crate::source_state::types::{DomainConstraintSubject, TypeConstraintNode};
    let fail = |reason| refuse_at(machine, Unserved::Type(reason));
    let no_span = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let table = &typed.type_reference_table;
    let mut referee = referee.clone();
    let mut domains = Vec::new();
    let mut remaining = table.type_reference_count();
    while let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = table.type_reference(referee.reference)
    {
        if remaining == 0 {
            return Err(foreign(
                machine,
                "byte view has a cyclic qualification tree",
            ));
        }
        remaining -= 1;
        for constraint in table.constraints(*constraints) {
            let TypeConstraintNode::Domain(domain) = constraint else {
                return Err(crate::reject(
                    machine,
                    no_span,
                    "a byte view can be constrained only by a declared domain",
                ));
            };
            if !domain.symbol.is_valid() {
                let origin = domain
                    .source_selection
                    .map_or(no_span, |s| SourceOrigin::of(s.source_span));
                return Err(crate::reject(
                    machine,
                    origin,
                    "this byte view constraint names no visible domain declaration",
                ));
            }
            if domain.subject != DomainConstraintSubject::Declared {
                return Err(crate::reject(
                    machine,
                    no_span,
                    "a byte view can be constrained only by a declared domain",
                ));
            }
            if !domain.arguments.is_empty() {
                return Err(fail("byte view constrained by an indexed domain family"));
            }
            typed
                .domain_definition_for_instance(domain.symbol, domain.semantic_id)
                .ok_or_else(|| foreign(machine, "byte view lost its exact domain application"))?;
            let instance = crate::body::DomainInstance {
                declaration: domain.symbol,
                identity: domain.semantic_id,
            };
            if domains.contains(&instance) {
                let origin = domain
                    .source_selection
                    .map_or(no_span, |s| SourceOrigin::of(s.source_span));
                return Err(crate::reject(
                    machine,
                    origin,
                    "this byte view names the same domain more than once",
                ));
            }
            domains.push(instance);
        }
        let supplied = referee
            .scope
            .supplied_type_reference(typed, *base_type)
            .map_err(|reason| foreign(machine, reason))?;
        if !std::sync::Arc::ptr_eq(&referee.scope, &supplied.scope) {
            remaining = table.type_reference_count();
        }
        referee = supplied;
    }
    Ok(domains)
}

impl Program<'_> {
    /// Returns true if `record` is a readable borrowed byte view (shared or mutable,
    /// per byte_views.md).
    pub(in crate::read) fn is_readable_byte_view(
        &self,
        machine: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
    ) -> Checked<bool> {
        Ok(matches!(
            self.data_type(machine, record)?.shape,
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: None
                    | Some(StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            })
        ))
    }

    /// Returns true if `value` is an unqualified readable byte view (domains.md:
    /// builtin operators and comparisons require unqualified operands).
    pub(in crate::read) fn is_plain_readable_bytes(
        &self,
        machine: MachineId,
        value: Option<ValueType>,
    ) -> Checked<bool> {
        match value {
            Some(ValueType::Record(row, Qualification::NONE, _)) => {
                self.is_readable_byte_view(machine, row)
            }
            _ => Ok(false),
        }
    }

    /// Converts any plain fixed-width integer index or bound to `u64` for Terminal
    /// Psi slice/byte ops. Narrower unsigned types widen; signed or wider types emit
    /// an exact cast proving `0 <= value <= u64::MAX`.
    pub(in crate::read) fn exact_collection_count(
        &self,
        machine: MachineId,
        operand: Expression,
        detail: &'static str,
    ) -> Checked<Expression> {
        use semantic_vocabulary::{IntegerCarrier, IntegerSign, IntegerType, ScalarType};
        let count_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
        let count = ScalarType::Integer(count_int);
        let Some(ValueType::Scalar(ScalarType::Integer(integer), qualification)) = operand.result
        else {
            return Err(crate::reject(machine, operand.source, detail));
        };
        if !qualification.is_none() || integer.carrier() != IntegerCarrier::Fixed {
            return Err(crate::reject(machine, operand.source, detail));
        }
        if integer == count_int {
            return Ok(operand);
        }
        if !integer.can_widen_to(count_int) && !integer.can_exact_cast_to(count_int) {
            return Err(crate::reject(machine, operand.source, detail));
        }
        let source = operand.source;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Cast(Box::new(operand)),
            result: Some(ValueType::plain(count)),
            source,
        })
    }

    /// Lowers `view[index]` to a `u64`-indexed byte read (`byte_views.md`, `ByteSequenceRead`),
    /// casting other plain fixed integers to `u64` before bounds checking.
    pub(in crate::read) fn byte_element(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        base: Expression,
        index: crate::source_state::expression::ExpressionHandle,
        access: crate::read::authority::Access,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use language_core::sealed_intrinsics::CollectionPrimitive;
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
        let scalar = |bits| {
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).expect("valid width"))
        };
        let index = self.expression(machine, slots, index, Some(ValueType::plain(scalar(64))))?;
        let index = self.exact_collection_count(
            machine,
            index,
            "byte view index that is not a plain fixed integer",
        )?;
        let primitive = match access {
            crate::read::authority::Access::Read => CollectionPrimitive::Read,
            crate::read::authority::Access::Borrow => CollectionPrimitive::Borrow,
            crate::read::authority::Access::Write | crate::read::authority::Access::Replace => {
                CollectionPrimitive::Write
            }
        };
        let target_symbol = self.sealed_collection_declaration(machine, primitive)?;
        let collection_type = base
            .result
            .ok_or_else(|| foreign(machine, "byte view base has no type"))?;
        let byte_value = ValueType::plain(scalar(8));
        let contract = self.read_collection_contract(
            machine,
            target_symbol,
            primitive,
            collection_type,
            Some(scalar(64)),
            Some(byte_value),
            if matches!(
                access,
                crate::read::authority::Access::Write | crate::read::authority::Access::Replace
            ) {
                None
            } else {
                Some(byte_value)
            },
            None,
        )?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::ByteElement {
                base: Box::new(base),
                index: Box::new(index),
                element: self.plain_scalar_storage(machine, scalar(8))?,
                contract: Box::new(contract),
            },
            result: Some(byte_value),
            source,
        })
    }

    pub(in crate::read) fn collection_index_operand_types(
        &self,
        machine: MachineId,
        row: semantic_vocabulary::StructuralTypeId,
    ) -> [Option<TypeReferenceHandle>; 2] {
        let reference = self
            .record_sources
            .get(row)
            .and_then(|source| source.application.as_ref())
            .map(|application| application.reference);
        [reference, self.collection_count_operand_type(machine)]
    }

    pub(in crate::read) fn collection_count_operand_type(
        &self,
        machine: MachineId,
    ) -> Option<TypeReferenceHandle> {
        let count = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        self.typed
            .type_reference_table
            .named_references()
            .find_map(|(reference, symbol, _)| {
                self.typed
                    .symbols
                    .builtin_type_atom(symbol)
                    .is_some_and(|atom| crate::read::types::atom_type(atom, machine) == Ok(count))
                    .then_some(reference)
            })
    }

    pub(in crate::read) fn collection_range_selection(
        &self,
        machine: MachineId,
        handle: crate::source_state::expression::ExpressionHandle,
        row: semantic_vocabulary::StructuralTypeId,
    ) -> Checked<()> {
        let [collection, count] = self.collection_index_operand_types(machine, row);
        let operands = [collection, count, count];
        if !crate::source_state::operator::resolve_indexed_spelling_for_operands(
            self.typed,
            language_core::OperatorSpelling::Range,
            &operands,
            self.typed.expression_table.source_span(handle),
        )
        .is_empty()
            || !crate::source_state::operator::has_builtin_spelled_expression_meaning(
                self.typed,
                self.lifetime_owner,
                handle,
                language_core::OperatorSpelling::Range,
                &operands,
            )
        {
            return Err(refuse_at(
                machine,
                Unserved::Expression("range with a selected user operator"),
            ));
        }
        Ok(())
    }

    pub(in crate::read) fn byte_subslice(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        base: Expression,
        range: &crate::source_state::expression::TableRangeExpression,
        handle: crate::source_state::expression::ExpressionHandle,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let Some(ValueType::Record(row, _, _)) = base.result else {
            return Err(foreign(machine, "range without its byte descriptor"));
        };
        if !matches!(self.data_type(machine, row)?.shape,
            StorageShape::ByteSequence(carrier) if carrier.is_shared_readable_view())
        {
            return Err(refuse_at(
                machine,
                Unserved::Expression("range of mutable backing without its persistent shared loan"),
            ));
        }
        let selected = self
            .typed
            .expression_table
            .constructed_value_type_reference(handle);
        if self
            .typed
            .type_reference_table
            .contains_type_reference(selected)
        {
            // Typing retains the shared view only for the builtin range; the new window
            // drops the operand's domain qualifications.
            let Some(ValueType::Record(view, Qualification::NONE, _)) =
                self.view_type(machine, selected)?
            else {
                return Err(foreign(
                    machine,
                    "byte range with a different selected result type",
                ));
            };
            if !self.is_readable_byte_view(machine, view)? {
                return Err(foreign(
                    machine,
                    "byte range with a different selected result type",
                ));
            }
        } else {
            if base
                .result
                .is_some_and(|value| !value.qualification().domains.is_empty())
            {
                return Err(foreign(
                    machine,
                    "range of qualified bytes without its selected operand type",
                ));
            }
            self.collection_range_selection(machine, handle, row)?;
        }
        self.collection_window(machine, slots, base, range, source)
    }

    /// Lowers a `[start, end)` subslice over a checked shared descriptor, with
    /// endpoints relative to that descriptor's length.
    pub(in crate::read) fn collection_window(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        base: Expression,
        range: &crate::source_state::expression::TableRangeExpression,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let Some(ValueType::Record(row, _, regions)) = base.result else {
            return Err(foreign(machine, "range without its collection descriptor"));
        };
        let count = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        let mut endpoint = |handle: crate::source_state::expression::ExpressionHandle| -> Checked<Option<Box<Expression>>> {
            if !handle.is_valid() { return Ok(None); }
            let value = self.expression(machine, slots, handle, Some(ValueType::plain(count)))?;
            let value = self.exact_collection_count(
                machine,
                value,
                "range endpoint that is not a plain fixed integer",
            )?;
            Ok(Some(Box::new(value)))
        };
        let start = endpoint(range.start)?;
        let mut end = endpoint(range.end)?;
        if range.end_inclusive {
            let last = end.take().ok_or_else(|| {
                crate::reject(machine, source, "an inclusive range requires an end bound")
            })?;
            end = Some(Box::new(Expression {
                call_context: None,
                kind: ExpressionKind::Strict {
                    operation: crate::body::Strict::Add,
                    policy: None,
                    left: last,
                    right: Box::new(Expression {
                        call_context: None,
                        kind: ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                            1,
                        )),
                        result: Some(ValueType::plain(count)),
                        source,
                    }),
                },
                result: Some(ValueType::plain(count)),
                source,
            }));
        }
        let primitive = match self.data_type(machine, row)?.shape {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            })
            | StorageShape::ElementView {
                access: Some(StructuralAccess::MutableBorrow),
                ..
            } => language_core::sealed_intrinsics::CollectionPrimitive::RangeMut,
            _ => language_core::sealed_intrinsics::CollectionPrimitive::Range,
        };
        let target_symbol = self.sealed_collection_declaration(machine, primitive)?;
        let result_vt = ValueType::Record(row, Qualification::NONE, regions);
        let contract = self.read_collection_contract(
            machine,
            target_symbol,
            primitive,
            base.result.unwrap_or(result_vt),
            Some(count),
            None,
            Some(result_vt),
            None,
        )?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::CollectionSubslice {
                base: Box::new(base),
                start,
                end,
                contract: Box::new(contract),
            },
            result: Some(result_vt),
            source,
        })
    }

    pub(in crate::read) fn collection_measure(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        receiver: crate::source_state::expression::ExpressionHandle,
        measure: crate::source_state::expression::CollectionMeasure,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let base = self.expression(machine, slots, receiver, None)?;
        self.measured_collection(machine, base, measure, source)
    }

    /// Reads a collection's length; ranking clauses cannot make scalars or
    /// write-only views readable.
    pub(in crate::read) fn measured_collection(
        &mut self,
        machine: MachineId,
        base: Expression,
        measure: crate::source_state::expression::CollectionMeasure,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use crate::source_state::expression::CollectionMeasure;
        let Some(record) = self
            .opened(machine, base.result, crate::read::authority::Access::Read)?
            .map(crate::read::authority::Opened::record)
        else {
            return Err(crate::reject(
                machine,
                source,
                "collection measurement requires readable collection storage",
            ));
        };
        let integer =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid");
        if measure != CollectionMeasure::Length {
            return Err(refuse_at(
                machine,
                Unserved::Expression("collection measurement without a readable length"),
            ));
        }
        if self
            .data_type(machine, record)?
            .shape
            .length_operation()
            .is_none()
        {
            return Err(crate::reject(
                machine,
                source,
                "this value has no readable length",
            ));
        }
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::CollectionMeasure {
                base: Box::new(base),
                measure,
            },
            result: Some(ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                integer,
            ))),
            source,
        })
    }

    /// Returns true for borrowed byte or typed views (regions stay on the value type).
    pub(in crate::read) fn is_borrowed_view(&self, value_type: ValueType) -> bool {
        let ValueType::Record(row, _, _) = value_type else {
            return false;
        };
        self.records.get(row).is_some_and(|row| {
            matches!(
                row.shape,
                StorageShape::ByteSequence(_)
                    | StorageShape::ElementView {
                        access: Some(
                            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                        ),
                        ..
                    }
            )
        })
    }

    /// Reborrows a mutable view parameter into a child descriptor when stored in an
    /// aggregate, instead of moving out of the parameter's storage.
    pub(in crate::read) fn retain_view_input(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        value: Expression,
        expected: Option<ValueType>,
    ) -> Checked<Expression> {
        let (
            ExpressionKind::Slot(slot),
            Some(ValueType::Record(actual, qualification, regions)),
            Some(ValueType::Record(wanted, wanted_qualification, _)),
        ) = (&value.kind, value.result, expected)
        else {
            return Ok(value);
        };
        if slots.get(*slot).and_then(|slot| slot.borrowed)
            != Some(language_core::ReferenceAccess::Mutable)
            || qualification != wanted_qualification
        {
            return Ok(value);
        }
        let element = match (
            &self.data_type(machine, actual)?.shape,
            &self.data_type(machine, wanted)?.shape,
        ) {
            (
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: None | Some(StructuralAccess::MutableBorrow),
                }),
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
            ) => {
                let element = self.byte_view_element_type(machine, wanted)?;
                let value_type = self.value_type(machine, element)?;
                self.collection_element_storage(machine, element, value_type)?
                    .0
            }
            (
                StorageShape::ElementView {
                    element: actual,
                    qualification: actual_q,
                    access: None | Some(StructuralAccess::MutableBorrow),
                },
                StorageShape::ElementView {
                    element: wanted,
                    qualification: wanted_q,
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ) if actual == wanted && actual_q == wanted_q => *actual,
            _ => return Ok(value),
        };
        let source = value.source;
        Ok(Expression {
            call_context: None,
            result: Some(ValueType::Record(wanted, qualification, regions)),
            kind: ExpressionKind::CollectionView {
                base: Box::new(value),
                access: language_core::ReferenceAccess::Mutable,
                element,
                contract: None,
            },
            source,
        })
    }

    /// Re-reads a byte view's element type in its original declaration scope so
    /// named field lifetimes resolve against their declaring data type.
    pub(in crate::read) fn byte_view_element_type(
        &self,
        machine: MachineId,
        row: StructuralTypeId,
    ) -> Checked<TypeReferenceHandle> {
        let source = self
            .record_sources
            .get(row)
            .ok_or_else(|| foreign(machine, "byte view without its source owner"))?;
        let physical = source
            .application
            .as_ref()
            .ok_or_else(|| foreign(machine, "byte view without its source element"))?;
        let view = crate::read::source_views::source_view(
            self.typed,
            physical.clone(),
            source.region_owner,
            machine,
        )?
        .ok_or_else(|| foreign(machine, "byte view without its retained source type"))?;
        match view.kind {
            crate::read::source_views::SourceViewKind::Bytes(bytes) => Ok(bytes.element_type),
            _ => Err(foreign(
                machine,
                "byte view changes its retained source carrier",
            )),
        }
    }

    pub(in crate::read) fn view_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
    ) -> Checked<Option<ValueType>> {
        self.view_type_with_formal_access(machine, reference, false)
    }

    pub(in crate::read) fn view_type_with_formal_access(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        formal_access: bool,
    ) -> Checked<Option<ValueType>> {
        let lexical_owner = self.lifetime_owner;
        let Some(view) = crate::read::source_views::source_view(
            self.typed,
            self.storage_source_application(reference),
            lexical_owner,
            machine,
        )?
        else {
            return Ok(None);
        };
        let crate::read::source_views::SourceViewKind::Bytes(SourceByteView {
            carrier,
            identity,
            domains,
            ..
        }) = &view.kind
        else {
            return self.sequence_type(machine, view, formal_access).map(Some);
        };
        let (carrier, identity) = (*carrier, identity.clone());
        // Keep domains on the view value type; reading the type does not prove them.
        let mut qualification = Qualification::NONE;
        for domain in domains {
            qualification.domains = qualification.domains.with(*domain).ok_or_else(|| {
                refuse_at(
                    machine,
                    Unserved::Type("byte view in more than four domains"),
                )
            })?;
        }

        let region = self.borrowed_view_region(
            machine,
            view.slice.reference.reference,
            lexical_owner,
            &identity,
        )?;
        let regions = self.intern_regions(vec![region]);
        let typed_view = |row| Some(ValueType::Record(row, qualification, regions));
        let (carrier, identity) = if formal_access
            && matches!(
                carrier,
                ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }
            ) {
            (
                ByteSequenceCarrier::BorrowedView { access: None },
                mutable_byte_formal_identity(self.typed, machine, &view.slice)?,
            )
        } else {
            (carrier, identity)
        };
        let row = self.byte_view_record(carrier, Some((identity, reference, lexical_owner)));
        self.retain_byte_domains(machine, row, qualification)?;
        Ok(typed_view(row))
    }

    pub(in crate::read) fn retain_byte_domains(
        &mut self,
        machine: MachineId,
        carrier: StructuralTypeId,
        qualification: Qualification,
    ) -> Checked<()> {
        for source in qualification.domains.members() {
            let definition = self.domain_theory(machine, source)?;
            let Some((_, predicate)) =
                crate::source_state::byte_predicates::byte_slice_domain_predicate(
                    self.typed, definition,
                )
            else {
                self.declared_domain(
                    machine,
                    source,
                    ValueType::record(carrier),
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                )?;
                continue;
            };
            let row = crate::body::SourceByteDomain {
                source,
                carrier,
                predicate,
            };
            if let Some(known) = self
                .byte_domains
                .iter()
                .find(|known| known.source == source && known.carrier == carrier)
            {
                if *known != row {
                    return Err(foreign(
                        machine,
                        "one byte domain has conflicting primitive meanings",
                    ));
                }
            } else {
                // A field can introduce this domain before a direct read; check its source
                // range operator when registering the byte predicate.
                self.declared_predicates(machine, definition)?;
                self.byte_domains.push(row);
            }
            self.admitted_declarations.include(source.declaration);
        }
        Ok(())
    }

    pub(in crate::read) fn byte_literal(
        &mut self,
        machine: MachineId,
        bytes: &[u8],
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let carrier = ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        };
        // Byte literals live in static immutable data and fit any target region.
        let (row, regions) = match expected {
            Some(ValueType::Record(row, _, regions))
                if self.data_type(machine, row)?.shape == StorageShape::ByteSequence(carrier) =>
            {
                (row, regions)
            }
            // Quoted literals have shared byte-view type `@[u8]` (data_and_literals.md).
            Some(ValueType::Scalar(scalar, _)) => {
                return Err(crate::reject(
                    machine,
                    source,
                    format!(
                        "this quoted literal is a shared view of bytes, `@[u8]`, and the place \
                         it is supplied to holds a `{}`: a quoted literal has the byte-view \
                         type and no other",
                        crate::read::rejections::scalar_named(scalar)
                    ),
                ));
            }
            Some(_) => {
                return Err(crate::reject(
                    machine,
                    source,
                    "this quoted literal is a shared view of bytes, `@[u8]`, and cannot \
                     initialize an incompatible destination type",
                ));
            }
            None => (
                self.byte_view_record(carrier, None),
                crate::body::Regions::NONE,
            ),
        };
        let regions = if regions == crate::body::Regions::NONE {
            // Give standalone literals a fresh region when used before any expected type.
            let lifetime = self.fresh_region();
            self.intern_regions(vec![lifetime])
        } else {
            regions
        };
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::ByteLiteral(bytes.to_vec()),
            result: Some(ValueType::Record(row, Qualification::NONE, regions)),
            source,
        })
    }

    /// Returns the shared structural row for a byte view. If a literal created the
    /// row first, attach the first authored type reference once seen.
    fn byte_view_record(
        &mut self,
        carrier: ByteSequenceCarrier,
        authored: Option<(String, TypeReferenceHandle, SymbolHandle)>,
    ) -> StructuralTypeId {
        let known = self
            .byte_sequence_records
            .iter()
            .find_map(|&(known_carrier, row)| (known_carrier == carrier).then_some(row));
        if let Some(row) = known
            && (authored.is_none()
                || self
                    .record_sources
                    .get(row)
                    .is_some_and(|source| source.application.is_some()))
        {
            return row;
        }
        let (identity, application, region_owner) = match authored {
            Some((identity, reference, owner)) => (
                identity,
                Some(self.storage_source_application(reference)),
                owner,
            ),
            None => (
                "immutable literal bytes".into(),
                None,
                SymbolHandle::invalid(),
            ),
        };
        if let Some(row) = known {
            let source = self
                .record_sources
                .get_mut(row)
                .expect("byte view has a source row");
            source.application = application;
            source.region_owner = region_owner;
            self.records
                .get_mut(row)
                .expect("byte view record exists")
                .identity = identity;
            return row;
        }
        let record_type = RecordType {
            multiplicity: if carrier.is_shared_readable_view() {
                terminal_psi::StructuralMultiplicity::Unrestricted
            } else {
                terminal_psi::StructuralMultiplicity::Affine
            },
            cleanup: None,
            identity,
            shape: StorageShape::ByteSequence(carrier),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let source = RecordSource {
            constant_input_owner: None,
            declaration: SymbolHandle::invalid(),
            cleanup: None,
            application,
            region_owner,
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        self.push_record_row(record_type, source)
    }

    /// Resolves the shared byte descriptor used to observe an unsized slice domain's
    /// length, requiring any supplied descriptor to match that exact byte view.
    pub(in crate::read) fn logical_byte_domain_carrier(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        presented: Option<ValueType>,
    ) -> Checked<Option<ValueType>> {
        let no_span = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let Some(slice) = self
            .source_scope
            .slice_application(self.typed, reference)
            .map_err(|reason| foreign(machine, reason))?
        else {
            return Ok(None);
        };
        if slice.access.is_some() {
            return Ok(None);
        }
        let element = slice
            .element
            .scope
            .supplied_type_reference(self.typed, slice.element.reference)
            .map_err(|reason| foreign(machine, reason))?;
        let TypeReferenceNode::Named { symbol, .. } = self
            .typed
            .type_reference_table
            .type_reference(element.reference)
        else {
            return Ok(None);
        };
        let Some(atom) = self.typed.symbols.builtin_type_atom(*symbol) else {
            return Ok(None);
        };
        if !matches!(crate::read::types::atom_type(atom, machine)?, semantic_vocabulary::ScalarType::Integer(integer)
            if integer.bits() == Some(8) && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && !integer.is_address())
        {
            return Ok(None);
        }
        if let Some(value_type) = presented {
            let ValueType::Record(row, _, _) = value_type else {
                return Err(crate::reject(
                    machine,
                    no_span,
                    "a byte-slice domain requires a shared byte descriptor",
                ));
            };
            if !matches!(self.data_type(machine, row)?.shape,
                StorageShape::ByteSequence(bytes) if bytes.is_shared_readable_view())
            {
                return Err(crate::reject(
                    machine,
                    no_span,
                    "a byte-slice domain requires a shared byte descriptor",
                ));
            }
            return Ok(Some(value_type));
        }
        Ok(Some(ValueType::record(self.byte_view_record(
            ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            },
            None,
        ))))
    }

    /// Returns the primitive byte predicate bitset for `value_type`; ordinary
    /// domain clauses remain as separate structural qualifications.
    pub(in crate::read) fn view_predicates(
        &self,
        machine: MachineId,
        value_type: ValueType,
    ) -> Checked<ByteSequencePredicateSet> {
        let predicates = ByteSequencePredicateSet::EMPTY;
        let ValueType::Record(row, qualification, _) = value_type else {
            return Ok(predicates);
        };
        if !matches!(
            self.data_type(machine, row)?.shape,
            StorageShape::ByteSequence(_)
        ) {
            return Ok(predicates);
        }
        self.byte_qualification_predicates(machine, qualification)
    }

    /// Extracts primitive byte predicates from domain applications without proving them.
    pub(in crate::read) fn byte_qualification_predicates(
        &self,
        machine: MachineId,
        qualification: Qualification,
    ) -> Checked<ByteSequencePredicateSet> {
        if qualification.policy.is_some() {
            return Err(foreign(machine, "arithmetic policy on byte storage"));
        }
        let mut predicates = ByteSequencePredicateSet::EMPTY;
        for domain in qualification.domains.members() {
            let theory = self.domain_theory(machine, domain)?;
            if theory.access_policy.is_some() {
                return Err(refuse_at(
                    machine,
                    Unserved::Type("byte predicate conversion needs governed domain evidence"),
                ));
            }
            if let Some((_, predicate)) =
                crate::source_state::byte_predicates::byte_domain_predicate(self.typed, theory)
            {
                predicates.insert(predicate);
            }
            // Ordinary domains are proved from structural clauses, never inferred by name.
        }
        Ok(predicates)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::{TypedTrees, machine::Machine, name::Identifier};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn byte_views_keep_region_owners_and_export_the_exact_reference() {
        // Typed-reference test only: matching descriptor layout cannot replace region identity.
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([
                    (SymbolKind::Machine, SymbolNameRef::Static("first")),
                    (SymbolKind::Machine, SymbolNameRef::Static("second")),
                ]),
        );
        let byte = children
            .handles()
            .nth(symbols::BuiltinTypeAtom::U8.ordinal())
            .unwrap();
        let first = children.handles().nth(symbols::BUILTIN_TYPE_COUNT).unwrap();
        let second = children
            .handles()
            .nth(symbols::BUILTIN_TYPE_COUNT + 1)
            .unwrap();
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        assert_eq!(
            typed.symbols.builtin_type_atom(byte),
            Some(symbols::BuiltinTypeAtom::U8)
        );
        for (symbol, name) in [(first, "first"), (second, "second")] {
            typed.push_machine(Machine {
                symbol,
                name: Identifier::generated(name),
                lifetime_parameters: vec![
                    Identifier::generated("region"),
                    Identifier::generated("other"),
                ],
                ..Default::default()
            });
        }
        let byte = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: byte,
            name: Identifier::generated("u8"),
        });
        let slice = typed
            .type_reference_table
            .insert(TypeReferenceNode::Slice { element_type: byte });
        let mut view = |owner, region: &str| {
            let reference = typed
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: slice,
                    access: ReferenceAccess::Shared,
                    lifetime: Some(Identifier::generated(region)),
                });
            typed
                .type_reference_table
                .retain_operand_lifetime_owner(reference, owner)
                .unwrap();
            reference
        };
        let a = view(first, "region");
        let same = view(first, "region");
        let b = view(second, "region");
        let c = view(first, "other");
        let missing = view(first, "missing");
        let arguments = typed
            .type_reference_table
            .insert(TypeReferenceNode::Slice { element_type: b });
        let lists = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: arguments,
        });
        let mut program = Program::new(&typed, false);
        let machine = MachineId::new(1).unwrap();
        let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let quote = |program: &mut Program<'_>| {
            let literal = program.byte_literal(machine, b"A", None, origin).unwrap();
            let Some(ValueType::Record(row, Qualification::NONE, regions)) = literal.result else {
                panic!("an unqualified quoted value has a structural byte view")
            };
            assert_eq!(program.region_tuple(regions).len(), 1);
            row
        };
        let from_literal = quote(&mut program);
        assert!(
            program
                .record_sources
                .get(from_literal)
                .unwrap()
                .application
                .is_none()
        );
        let a = program.view_type(machine, a).unwrap().unwrap();
        assert_eq!(quote(&mut program), from_literal);
        assert_eq!(program.view_type(machine, same).unwrap(), Some(a));
        assert_ne!(program.view_type(machine, b).unwrap(), Some(a));
        assert_ne!(program.view_type(machine, c).unwrap(), Some(a));
        assert!(program.view_type(machine, missing).is_err());
        // `arguments` uses `b` while sharing the physical row from `a`; regions stay distinct.
        let ValueType::Record(arguments_row, _, _) =
            program.view_type(machine, arguments).unwrap().unwrap()
        else {
            panic!("a sequence must have a structural carrier");
        };
        program.view_type(machine, lists).unwrap().unwrap();
        assert!(
            program
                .source_record_correspondence(machine)
                .unwrap()
                .is_empty()
        );
        let ValueType::Record(a, _, _) = a else {
            panic!("a byte descriptor is structural")
        };
        assert_eq!(a, from_literal);
        // A sequence cannot substitute its outer descriptor for its byte element.
        let declared = program.records.get(arguments_row).unwrap().shape.clone();
        let crate::StorageShape::ElementView { element, .. } =
            &mut program.records.get_mut(arguments_row).unwrap().shape
        else {
            panic!("the sequence lost its physical element");
        };
        *element = arguments_row;
        assert!(program.source_record_correspondence(machine).is_err());
        program.records.get_mut(arguments_row).unwrap().shape = declared;
        program
            .record_sources
            .get_mut(a)
            .unwrap()
            .application
            .as_mut()
            .unwrap()
            .reference = byte;
        assert!(program.source_record_correspondence(machine).is_err());
    }

    #[test]
    fn formed_collection_operands_keep_the_source_of_mutable_formal_carriers() {
        use crate::source_state::expression::{ExpressionNode, TableNamePath};
        use crate::source_state::signature::StateParameter;

        // Preserve the source type metadata that specialization copies so operator
        // lookup does not fall back to its no-metadata path.
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::Machine, SymbolNameRef::Static("store"))]),
        );
        let byte = children
            .handles()
            .nth(symbols::BuiltinTypeAtom::U8.ordinal())
            .unwrap();
        let owner = children.handles().nth(symbols::BUILTIN_TYPE_COUNT).unwrap();
        let parameter = symbols
            .insert_children(
                owner,
                [(SymbolKind::Parameter, SymbolNameRef::Static("bytes"))],
            )
            .handle_at(0);
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let byte = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: byte,
            name: "u8".into(),
        });
        let slice = typed
            .type_reference_table
            .insert(TypeReferenceNode::Slice { element_type: byte });
        let references = [
            ReferenceAccess::Mutable,
            ReferenceAccess::Mutable,
            ReferenceAccess::Shared,
        ]
        .map(|access| {
            let reference = typed
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: slice,
                    access,
                    lifetime: Some("region".into()),
                });
            typed
                .type_reference_table
                .retain_operand_lifetime_owner(reference, owner)
                .unwrap();
            reference
        });
        let parameters = typed.state_parameters.insert_many([StateParameter {
            symbol: parameter,
            name: "bytes".into(),
            type_reference: references[0],
            is_mutable: true,
            ..Default::default()
        }]);
        let states = typed
            .machine_states
            .insert_many([crate::source_state::state::State {
                symbol: owner,
                name: "store".into(),
                parameters,
                ..Default::default()
            }]);
        typed.push_machine(Machine {
            symbol: owner,
            name: "store".into(),
            states,
            lifetime_parameters: vec!["region".into()],
            ..Default::default()
        });
        let expressions = references.map(|reference| {
            let mut members = Default::default();
            typed
                .expression_table
                .push_name_path_member(&mut members, "bytes".into());
            let expression = typed
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    members,
                    head_symbol: parameter,
                    symbol: parameter,
                    ..Default::default()
                }));
            typed
                .expression_table
                .set_constructed_value_type_reference(expression, reference);
            expression
        });
        let mut program = Program::new(&typed, false);
        program.lifetime_owner = owner;
        let machine = MachineId::new(1).unwrap();
        let formals = typed.state_parameters.span(parameters).unwrap();
        let formal = &formals[0];
        let (operand, erased, borrowed) = program.formal(machine, formal).unwrap();
        assert!(!erased);
        assert_eq!(borrowed.unwrap().access, ReferenceAccess::Mutable);
        let owned_descriptor = program.value_type(machine, references[0]).unwrap();
        assert_ne!(
            owned_descriptor.erased(),
            operand.erased(),
            "a formal binding and an owned mutable descriptor have different carriers"
        );
        for index in [0, 1] {
            assert_eq!(
                typed
                    .expression_table
                    .constructed_value_type_reference(expressions[index]),
                references[index]
            );
            assert_eq!(
                program
                    .structural_operator_operand_reference(machine, expressions[index], operand,)
                    .unwrap(),
                Some(references[index]),
                "lookup retains the full original reference, including a copied occurrence"
            );
        }
        let shared = program
            .structural_operator_operand_reference(machine, expressions[2], operand)
            .unwrap_err();
        assert_eq!(
            shared.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        let ValueType::Record(record, qualification, regions) = operand else {
            panic!("the mutable formal carries a structural byte view")
        };
        let qualified = ValueType::Record(
            record,
            Qualification {
                policy: Some(crate::body::Policy::Wrapping),
                ..qualification
            },
            regions,
        );
        assert_eq!(
            program
                .structural_operator_operand_reference(machine, expressions[0], qualified,)
                .unwrap_err()
                .reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert!(
            program
                .source_record_correspondence(machine)
                .unwrap()
                .is_empty()
        );
        program
            .record_sources
            .get_mut(record)
            .unwrap()
            .application
            .as_mut()
            .unwrap()
            .reference = references[2];
        assert_eq!(
            program
                .structural_operator_operand_reference(machine, expressions[0], operand,)
                .unwrap_err()
                .reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert!(
            program.source_record_correspondence(machine).is_err(),
            "the same shared source-owner validator rejects the forged record source"
        );
    }

    #[test]
    fn byte_view_and_literal_refusals_classify_violations_and_foreign_identity() {
        use crate::source_state::expression::{
            CollectionMeasure, ExpressionHandle, TableRangeExpression,
        };
        use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

        let typed = TypedTrees::default();
        let mut program = Program::new(&typed, false);
        let machine = MachineId::new(1).unwrap();
        let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);

        let opaque_row = program.push_record_row(
            RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "Opaque".into(),
                shape: StorageShape::Opaque,
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource {
                constant_input_owner: None,
                declaration: SymbolHandle::invalid(),
                cleanup: None,
                application: None,
                region_owner: SymbolHandle::invalid(),
                fields: Vec::new(),
                cases: Vec::new(),
                erased: Vec::new(),
            },
        );

        // Quoted literal supplied to an incompatible record rejects as Violation.
        assert_eq!(
            program
                .byte_literal(machine, b"hi", Some(ValueType::record(opaque_row)), origin)
                .unwrap_err()
                .reason,
            Violation
        );

        // Positive byte literal and collection window / measurement refusals.
        let bytes_expr = program.byte_literal(machine, b"hi", None, origin).unwrap();
        let scalar_expr = Expression {
            call_context: None,
            kind: ExpressionKind::Boolean(true),
            result: Some(ValueType::plain(semantic_vocabulary::ScalarType::Boolean)),
            source: origin,
        };
        let inclusive_no_end = TableRangeExpression {
            start: ExpressionHandle::invalid(),
            end: ExpressionHandle::invalid(),
            end_inclusive: true,
        };
        assert_eq!(
            program
                .collection_window(machine, &[], scalar_expr.clone(), &inclusive_no_end, origin)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .collection_window(machine, &[], bytes_expr.clone(), &inclusive_no_end, origin)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .measured_collection(machine, scalar_expr, CollectionMeasure::Length, origin)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .measured_collection(
                    machine,
                    bytes_expr.clone(),
                    CollectionMeasure::Capacity,
                    origin
                )
                .unwrap_err()
                .reason,
            Unsupported
        );
        let opaque_expr = Expression {
            call_context: None,
            kind: ExpressionKind::Boolean(false),
            result: Some(ValueType::record(opaque_row)),
            source: origin,
        };
        assert_eq!(
            program
                .measured_collection(machine, opaque_expr, CollectionMeasure::Length, origin)
                .unwrap_err()
                .reason,
            Violation
        );

        // Missing source metadata and policy-qualified byte predicates report ForeignIdentity.
        assert_eq!(
            program
                .byte_view_element_type(machine, opaque_row)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .byte_qualification_predicates(
                    machine,
                    Qualification {
                        policy: Some(crate::body::Policy::Wrapping),
                        domains: crate::body::DomainSet::EMPTY,
                    },
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }

    #[test]
    fn exact_collection_count_widens_fixed_integers_and_rejects_invalid_carriers() {
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
        use terminal_check_tables::RefusalReason::Violation;

        let typed = TypedTrees::default();
        let program = Program::new(&typed, false);
        let machine = MachineId::new(1).expect("1 is nonzero");
        let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid");
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");

        let narrow = Expression {
            call_context: None,
            kind: ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(3)),
            result: Some(ValueType::plain(ScalarType::Integer(u8_type))),
            source: origin,
        };
        let widened = program
            .exact_collection_count(machine, narrow, "noninteger index")
            .expect("u8 must cast to u64");
        assert_eq!(
            widened.result,
            Some(ValueType::plain(ScalarType::Integer(u64_type)))
        );

        let boolean = Expression {
            call_context: None,
            kind: ExpressionKind::Boolean(true),
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source: origin,
        };
        assert_eq!(
            program
                .exact_collection_count(machine, boolean, "noninteger index")
                .expect_err("bool count must reject")
                .reason,
            Violation
        );

        let wrapped = Expression {
            call_context: None,
            kind: ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(3)),
            result: Some(ValueType::Scalar(
                ScalarType::Integer(u64_type),
                Qualification {
                    policy: Some(crate::body::Policy::Wrapping),
                    domains: crate::body::DomainSet::EMPTY,
                },
            )),
            source: origin,
        };
        assert_eq!(
            program
                .exact_collection_count(machine, wrapped, "qualified index")
                .expect_err("policy-qualified count must reject")
                .reason,
            Violation
        );
    }

    #[test]
    fn byte_view_refusals_classify_write_only_non_declared_and_indexed_constraints() {
        use crate::source_state::types::{
            DomainConstraint, DomainConstraintSubject, OmegaLayoutGrammar, TypeConstraintNode,
        };
        use crate::source_state::{SourceSliceApplication, SourceTypeApplication};
        use terminal_check_tables::RefusalReason::{Unsupported, Violation};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::Domain, SymbolNameRef::Static("D"))]),
        );
        let u8_symbol = children
            .handles()
            .nth(
                symbols::BuiltinTypeAtom::Integer(
                    numerics::integer_carrier::FixedInteger::unsigned(8),
                )
                .ordinal(),
            )
            .expect("u8 builtin exists");
        let domain_symbol = children
            .handles()
            .next_back()
            .expect("domain symbol exists");
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u8_symbol,
            name: Identifier::generated("u8"),
        });
        let slice_ref = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: u8_ref,
        });
        let write_only_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                access: ReferenceAccess::WriteOnly,
                lifetime: None,
                referee: slice_ref,
            });
        let machine = MachineId::new(1).expect("1 is nonzero");

        let write_only_view = SourceSliceApplication {
            access: Some(ReferenceAccess::WriteOnly),
            reference: SourceTypeApplication {
                reference: write_only_ref,
                ..Default::default()
            },
            referent: SourceTypeApplication {
                reference: slice_ref,
                ..Default::default()
            },
            slice: SourceTypeApplication {
                reference: slice_ref,
                ..Default::default()
            },
            element: SourceTypeApplication {
                reference: u8_ref,
                ..Default::default()
            },
        };
        assert_eq!(
            source_byte_view(&typed, &write_only_view, root, machine)
                .err()
                .expect("write-only byte view must reject as Violation")
                .reason,
            Violation
        );

        let non_declared_constraints =
            typed
                .type_reference_table
                .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                    name: Identifier::generated("D"),
                    subject: DomainConstraintSubject::OmegaLayout {
                        grammar: OmegaLayoutGrammar::Derived,
                    },
                    symbol: domain_symbol,
                    ..DomainConstraint::default()
                })]);
        let non_declared_constrained =
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: slice_ref,
                    constraints: non_declared_constraints,
                });
        assert_eq!(
            byte_view_domains(
                &typed,
                &SourceTypeApplication {
                    reference: non_declared_constrained,
                    ..Default::default()
                },
                machine,
            )
            .expect_err("non-declared domain subject on byte view must reject as Violation")
            .reason,
            Violation
        );

        let indexed_constraints =
            typed
                .type_reference_table
                .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                    name: Identifier::generated("D"),
                    arguments: vec![u8_ref],
                    subject: DomainConstraintSubject::Declared,
                    symbol: domain_symbol,
                    ..DomainConstraint::default()
                })]);
        let indexed_constrained =
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: slice_ref,
                    constraints: indexed_constraints,
                });
        assert_eq!(
            byte_view_domains(
                &typed,
                &SourceTypeApplication {
                    reference: indexed_constrained,
                    ..Default::default()
                },
                machine,
            )
            .expect_err("indexed domain family on byte view must stay Unsupported")
            .reason,
            Unsupported
        );
    }

    #[test]
    fn byte_storage_refusals_cover_range_domains_capacity_and_governed_predicates() {
        use crate::body::{DomainInstance, DomainSet, Qualification};
        use crate::source_state::domain::{
            AccessPlanJudgment, DomainAccessPolicy, DomainDefinition,
        };
        use crate::source_state::expression::{ExpressionHandle, TableRangeExpression};
        use crate::source_state::types::{
            DomainConstraint, DomainConstraintSubject, TypeConstraintNode,
        };
        use terminal_check_tables::RefusalReason::Unsupported;
        use terminal_psi::StructuralMultiplicity;

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([
                    (SymbolKind::Machine, SymbolNameRef::Static("owner")),
                    (SymbolKind::Domain, SymbolNameRef::Static("D1")),
                    (SymbolKind::Domain, SymbolNameRef::Static("D2")),
                    (SymbolKind::Domain, SymbolNameRef::Static("D3")),
                    (SymbolKind::Domain, SymbolNameRef::Static("D4")),
                    (SymbolKind::Domain, SymbolNameRef::Static("D5")),
                    (SymbolKind::Domain, SymbolNameRef::Static("Governed")),
                ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let owner = handles[handles.len() - 7];
        let d_syms = &handles[handles.len() - 6..handles.len() - 1];
        let governed_sym = handles[handles.len() - 1];
        let u8_sym = handles[symbols::BuiltinTypeAtom::Integer(
            numerics::integer_carrier::FixedInteger::unsigned(8),
        )
        .ordinal()];

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u8_sym,
            name: Identifier::generated("u8"),
        });
        let slice_ref = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: u8_ref,
        });
        let five_nodes: Vec<_> = d_syms
            .iter()
            .enumerate()
            .map(|(i, &sym)| {
                let name = format!("D{}", i + 1);
                let semantic_id = typed.semantic_domains.intern(&name);
                typed.push_domain_definition(DomainDefinition {
                    symbol: sym,
                    name: Identifier::generated(&name),
                    semantic_id,
                    target_type: slice_ref,
                    ..Default::default()
                });
                TypeConstraintNode::Domain(DomainConstraint {
                    name: Identifier::generated(&name),
                    symbol: sym,
                    semantic_id,
                    subject: DomainConstraintSubject::Declared,
                    ..Default::default()
                })
            })
            .collect();
        let five_constraints = typed.type_reference_table.insert_constraints(five_nodes);
        let constrained_slice = typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: slice_ref,
                constraints: five_constraints,
            });
        let shared_five = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                access: ReferenceAccess::Shared,
                lifetime: None,
                referee: constrained_slice,
            });
        let governed_id = typed.semantic_domains.intern("Governed");
        typed.push_domain_definition(DomainDefinition {
            symbol: governed_sym,
            name: Identifier::generated("Governed"),
            semantic_id: governed_id,
            target_type: slice_ref,
            access_policy: Some(DomainAccessPolicy {
                selection: Default::default(),
                source_span: Default::default(),
                plan: AccessPlanJudgment::Unevaluated,
            }),
            ..Default::default()
        });
        let mut range_op = crate::source_state::operator::OperatorDefinition {
            is_public: true,
            is_boundary: false,
            symbol: owner,
            name: arena::HandleSpan::empty(),
            lifetime_parameters: Vec::new(),
            type_parameters: arena::HandleSpan::empty(),
            parameters: arena::HandleSpan::empty(),
            return_type: u8_ref,
            contracts: arena::HandleSpan::empty(),
            spelling: Some(language_core::OperatorSpelling::Range),
            token_count: 1,
            home_domain: SymbolHandle::invalid(),
        };
        let u64_sym = handles[symbols::BuiltinTypeAtom::U64.ordinal()];
        let u64_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u64_sym,
            name: Identifier::generated("u64"),
        });
        for ty in [slice_ref, u64_ref, u64_ref] {
            typed.push_operator_parameter(
                &mut range_op,
                crate::source_state::signature::StateParameter {
                    type_reference: ty,
                    ..Default::default()
                },
            );
        }
        typed.push_operator(range_op);
        let expr_handle = typed.expression_table.insert(
            crate::source_state::expression::ExpressionNode::Boolean(true),
        );

        let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut program = Program::new(&typed, false);
        let machine = program.reserve_row(owner).unwrap();
        program.lifetime_owner = owner;

        // 1. Byte view in >4 domains refuses as Unsupported (line 858).
        let five_err = program.value_type(machine, shared_five).unwrap_err();
        assert_eq!(five_err.reason, Unsupported);
        assert_eq!(five_err.detail, "type byte view in more than four domains");

        // 2. Byte qualification predicates on access-policy domain refuses as Unsupported (line 1169).
        let governed_qual = Qualification {
            policy: None,
            domains: DomainSet::EMPTY
                .with(DomainInstance {
                    declaration: governed_sym,
                    identity: governed_id,
                })
                .unwrap(),
        };
        let pred_err = program
            .byte_qualification_predicates(machine, governed_qual)
            .unwrap_err();
        assert_eq!(pred_err.reason, Unsupported);
        assert_eq!(
            pred_err.detail,
            "type byte predicate conversion needs governed domain evidence"
        );

        // 3. Mutable byte subslice without persistent shared loan refuses as Unsupported (line 504).
        let mut_row = program.byte_view_record(
            ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            },
            None,
        );
        let mut_expr = Expression {
            call_context: None,
            kind: ExpressionKind::Boolean(false),
            result: Some(ValueType::record(mut_row)),
            source: origin,
        };
        let range = TableRangeExpression {
            start: ExpressionHandle::invalid(),
            end: ExpressionHandle::invalid(),
            end_inclusive: false,
        };
        let subslice_err = program
            .byte_subslice(machine, &[], mut_expr, &range, expr_handle, origin)
            .unwrap_err();
        assert_eq!(subslice_err.reason, Unsupported);
        assert_eq!(
            subslice_err.detail,
            "expression range of mutable backing without its persistent shared loan"
        );

        // 4. Collection range with a registered user range operator refuses as Unsupported (line 481).
        let shared_row = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "@[u8]".into(),
                shape: StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource {
                application: Some(crate::source_state::SourceTypeApplication {
                    reference: slice_ref,
                    substitutions: Vec::new(),
                    scope: Default::default(),
                }),
                ..RecordSource::default()
            },
        );
        let range_sel_err = program
            .collection_range_selection(machine, expr_handle, shared_row)
            .unwrap_err();
        assert_eq!(range_sel_err.reason, Unsupported);
        assert_eq!(
            range_sel_err.detail,
            "expression range with a selected user operator"
        );
    }
}
