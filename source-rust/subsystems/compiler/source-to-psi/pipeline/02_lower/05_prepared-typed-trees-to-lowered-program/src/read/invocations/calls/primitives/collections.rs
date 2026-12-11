//! Core collection indexing, ranging, and array-view primitives declared in
//! `source/library/core/collections/indexing.omg`. Direct named calls authenticate
//! their exact sealed declaration, read its authored contract, and lower
//! directly to the same Terminal Psi primitive as bracket syntax with zero
//! forwarding call overhead
//! (`wiki/spec/language/expressions.md#contract-gated-core-operations`).
use super::*;
use crate::StorageShape;
use language_core::ReferenceAccess;
use language_core::sealed_intrinsics::{CollectionPrimitive, CompilerPrimitive, SealedIntrinsic};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

impl Program<'_> {
    pub(super) fn collection_primitive(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let typed = self.typed;
        let Some(declaration) = self
            .entered_machine(call.target)
            .and_then(|symbol| typed.machine_by_symbol(symbol))
        else {
            return Ok(None);
        };
        let template_symbol = typed
            .executable_application_template(declaration.symbol)
            .ok()
            .flatten()
            .unwrap_or(declaration.symbol);
        let Some(SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(primitive))) =
            typed.sealed_callable(template_symbol)
        else {
            return Ok(None);
        };
        let foreign = |reason| identity(id, reason);
        let Some((CompilerPrimitive::Collection(checked), _)) = typed
            .compiler_primitive_schema(template_symbol)
            .map_err(|_| foreign("core indexing declaration lacks an authenticated schema"))?
        else {
            return Err(foreign(
                "core indexing declaration lacks exact catalog custody",
            ));
        };
        if checked != primitive {
            return Err(foreign(
                "core indexing declaration schema differs from its primitive",
            ));
        }
        if call.has_evidence_arguments {
            return Err(crate::reject(
                id,
                source,
                "core indexing call does not accept evidence arguments",
            ));
        }
        if call.conflicting_metadata {
            return Err(foreign(
                "core indexing call carries conflicting call metadata",
            ));
        }
        if call.runtime_receiver {
            return Err(crate::reject(
                id,
                source,
                "core indexing call has unsupported call operands",
            ));
        }
        self.visible_to(id, declaration.symbol)?;
        self.direct_selection(id, call.target, call.selection, call.binding)?;
        let expected_arity = match primitive {
            CollectionPrimitive::ArrayView | CollectionPrimitive::ArrayViewMut => 1,
            CollectionPrimitive::Read
            | CollectionPrimitive::Borrow
            | CollectionPrimitive::BorrowMut
            | CollectionPrimitive::ReadArray
            | CollectionPrimitive::BorrowArray
            | CollectionPrimitive::BorrowArrayMut => 2,
            CollectionPrimitive::Write
            | CollectionPrimitive::Range
            | CollectionPrimitive::RangeMut
            | CollectionPrimitive::WriteArray => 3,
        };
        let mut formal_types = [crate::source_state::types::TypeReferenceHandle::invalid(); 3];
        let (formal_count, return_type) = if declaration.symbol != template_symbol {
            let (_, entry_state) = self.declaration(id, declaration.symbol)?;
            let params = typed.state_parameters(entry_state);
            if params.len() == expected_arity {
                for (slot, parameter) in formal_types.iter_mut().zip(params.iter()) {
                    *slot = parameter.type_reference;
                }
            }
            (params.len(), entry_state.return_type)
        } else {
            let header = typed
                .bodyless_callable_signature(call.application, call.target)
                .map_err(foreign)?
                .ok_or_else(|| {
                    foreign("core indexing call lacks its checked applied declaration")
                })?;
            if !self.owns_call_arguments(
                id,
                call.application,
                declaration.symbol,
                call.authored_arguments,
            ) {
                return Err(foreign(
                    "core indexing operands belong to another application",
                ));
            }
            let params = typed.state_signature_parameters(header);
            if params.len() == expected_arity {
                for (slot, parameter) in formal_types.iter_mut().zip(params.iter()) {
                    *slot = parameter.type_reference;
                }
            }
            (params.len(), header.return_type)
        };
        if formal_count != expected_arity || call.arguments.len() != expected_arity {
            return Err(crate::reject(
                id,
                source,
                "core indexing argument count mismatch",
            ));
        }

        let access = match primitive {
            CollectionPrimitive::Read
            | CollectionPrimitive::Borrow
            | CollectionPrimitive::Range
            | CollectionPrimitive::ArrayView
            | CollectionPrimitive::ReadArray
            | CollectionPrimitive::BorrowArray => ReferenceAccess::Shared,
            CollectionPrimitive::BorrowMut
            | CollectionPrimitive::Write
            | CollectionPrimitive::RangeMut
            | CollectionPrimitive::ArrayViewMut
            | CollectionPrimitive::BorrowArrayMut
            | CollectionPrimitive::WriteArray => ReferenceAccess::Mutable,
        };
        let is_array_op = matches!(
            primitive,
            CollectionPrimitive::ArrayView
                | CollectionPrimitive::ArrayViewMut
                | CollectionPrimitive::ReadArray
                | CollectionPrimitive::BorrowArray
                | CollectionPrimitive::BorrowArrayMut
                | CollectionPrimitive::WriteArray
        );
        let declared_result = self.result_type(id, return_type)?;

        // Read argument 0 (`items`) through ordinary borrow-argument checking so
        // mutability, region unification, and loan rules match ordinary calls.
        let (base, lent0_expr) = if is_array_op {
            let formal0_type = self.local_type(id, formal_types[0])?;
            let Some((referent_array, _)) = self.reference_referent(id, formal0_type)? else {
                return Err(foreign(
                    "fixed-array core indexing operation lost its array reference formal",
                ));
            };
            let formal0 = crate::Borrowed {
                proof_fields: Vec::new(),
                position: 0,
                access,
                referent: crate::body::BorrowedReferent::Value,
                regions: formal0_type.regions(),
                home: None,
            };
            let (lent, _) = self.lent(id, slots, call.arguments[0], &formal0, referent_array)?;
            let ExpressionKind::Borrow { place, .. } = &lent.kind else {
                return Err(foreign(
                    "fixed-array core indexing operand did not form a borrow",
                ));
            };
            ((**place).clone(), lent)
        } else {
            let formal0_type = self
                .view_type_with_formal_access(
                    id,
                    formal_types[0],
                    access == ReferenceAccess::Mutable,
                )?
                .ok_or_else(|| foreign("slice core indexing operation lost its slice formal"))?;
            let formal0 = crate::Borrowed {
                proof_fields: Vec::new(),
                position: 0,
                access,
                referent: crate::body::BorrowedReferent::Slice,
                regions: formal0_type.regions(),
                home: None,
            };
            let (lent, _) = self.lent(id, slots, call.arguments[0], &formal0, formal0_type)?;
            let ExpressionKind::Borrow { place, .. } = &lent.kind else {
                return Err(foreign(
                    "slice core indexing operand did not form a slice borrow",
                ));
            };
            ((**place).clone(), lent)
        };
        self.check_lent_actuals(id, slots, &[lent0_expr])?;

        let Some(base_type @ ValueType::Record(backing_row, _, _)) = base.result else {
            return Err(foreign("core indexing operand has no collection storage"));
        };
        let u64_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"));

        match primitive {
            CollectionPrimitive::ArrayView | CollectionPrimitive::ArrayViewMut => {
                let Some(ValueType::Record(result_row, _, _)) = declared_result else {
                    return Err(foreign("core view operation lost its view result type"));
                };
                let (element, _, extent) = self.array_element(
                    id,
                    crate::read::authority::Opened::constructing(backing_row),
                )?;
                let mut regions = self.formed_loan_regions(id, slots, &base)?;
                if matches!(
                    self.data_type(id, result_row)?.shape,
                    StorageShape::ElementView { .. }
                ) {
                    let elements = self.collection_element_regions(
                        id,
                        backing_row,
                        base_type.regions(),
                        false,
                    )?;
                    let elem_tuple = self.region_tuple(elements);
                    if !elem_tuple.is_empty() {
                        let base_tuple = self.region_tuple(regions);
                        let mut tuple = Vec::with_capacity(base_tuple.len() + elem_tuple.len());
                        tuple.extend_from_slice(base_tuple);
                        tuple.extend_from_slice(elem_tuple);
                        regions = self.intern_regions(tuple);
                    }
                }
                let result_vt =
                    ValueType::Record(result_row, crate::body::Qualification::NONE, regions);
                let contract = self.read_collection_contract(
                    id,
                    template_symbol,
                    primitive,
                    base_type,
                    None,
                    None,
                    Some(result_vt),
                    Some(extent),
                )?;
                Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::CollectionView {
                        base: Box::new(base),
                        access,
                        element,
                        contract: Some(Box::new(contract)),
                    },
                    result: Some(result_vt),
                    source,
                }))
            }
            CollectionPrimitive::Range | CollectionPrimitive::RangeMut => {
                let Some(ValueType::Record(result_row, _, _)) = declared_result else {
                    return Err(foreign("core range operation lost its view result type"));
                };
                let start = self.expression(
                    id,
                    slots,
                    call.arguments[1],
                    Some(ValueType::plain(u64_scalar)),
                )?;
                let end = self.expression(
                    id,
                    slots,
                    call.arguments[2],
                    Some(ValueType::plain(u64_scalar)),
                )?;
                if start.result != Some(ValueType::plain(u64_scalar))
                    || end.result != Some(ValueType::plain(u64_scalar))
                {
                    return Err(crate::reject(
                        id,
                        source,
                        "core range endpoint must be a plain u64",
                    ));
                }
                let desired_access = if primitive == CollectionPrimitive::RangeMut {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                };
                let (
                    base_matches_result,
                    backing_elem,
                    backing_is_borrowed_bytes,
                    result_is_element_view,
                ) = {
                    let backing_data = self.data_type(id, backing_row)?;
                    let result_data = self.data_type(id, result_row)?;
                    let matches = backing_data.shape == result_data.shape
                        && (desired_access == StructuralAccess::SharedBorrow
                            || backing_data.is_copyable());
                    let (elem, borrowed_bytes) = match backing_data.shape {
                        StorageShape::ElementView { element, .. } => (Some(element), false),
                        StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            ..
                        }) => (None, true),
                        _ => (None, false),
                    };
                    (
                        matches,
                        elem,
                        borrowed_bytes,
                        matches!(result_data.shape, StorageShape::ElementView { .. }),
                    )
                };
                let subslice_base = if base_matches_result {
                    base
                } else {
                    // Reborrow mutable or formal descriptors into a fresh
                    // descriptor of the result's exact access before subslicing.
                    let element = if let Some(element) = backing_elem {
                        element
                    } else if backing_is_borrowed_bytes {
                        let elem_ref = self.byte_view_element_type(id, backing_row)?;
                        let val = self.value_type(id, elem_ref)?;
                        self.storage_type(id, elem_ref, val)?
                    } else {
                        return Err(foreign(
                            "core range operand is not a readable slice descriptor",
                        ));
                    };
                    let mut regions = self.formed_loan_regions(id, slots, &base)?;
                    if result_is_element_view {
                        let elements = self.collection_element_regions(
                            id,
                            backing_row,
                            base_type.regions(),
                            self.direct_element_view_formal(slots, &base),
                        )?;
                        let elem_tuple = self.region_tuple(elements);
                        if !elem_tuple.is_empty() {
                            let base_tuple = self.region_tuple(regions);
                            let mut tuple = Vec::with_capacity(base_tuple.len() + elem_tuple.len());
                            tuple.extend_from_slice(base_tuple);
                            tuple.extend_from_slice(elem_tuple);
                            regions = self.intern_regions(tuple);
                        }
                    }
                    Expression {
                        call_context: None,
                        kind: ExpressionKind::CollectionView {
                            base: Box::new(base),
                            access,
                            element,
                            contract: None,
                        },
                        result: Some(ValueType::Record(
                            result_row,
                            crate::body::Qualification::NONE,
                            regions,
                        )),
                        source,
                    }
                };
                let subslice_type = subslice_base
                    .result
                    .ok_or_else(|| foreign("core range lost its descriptor type"))?;
                let contract = self.read_collection_contract(
                    id,
                    template_symbol,
                    primitive,
                    subslice_type,
                    Some(u64_scalar),
                    None,
                    Some(subslice_type),
                    None,
                )?;
                Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::CollectionSubslice {
                        base: Box::new(subslice_base),
                        start: Some(Box::new(start)),
                        end: Some(Box::new(end)),
                        contract: Box::new(contract),
                    },
                    result: Some(subslice_type),
                    source,
                }))
            }
            CollectionPrimitive::Read
            | CollectionPrimitive::Borrow
            | CollectionPrimitive::BorrowMut
            | CollectionPrimitive::Write
            | CollectionPrimitive::ReadArray
            | CollectionPrimitive::BorrowArray
            | CollectionPrimitive::BorrowArrayMut
            | CollectionPrimitive::WriteArray => {
                let index_expected = self.local_type(id, formal_types[1])?;
                let index = self.expression(id, slots, call.arguments[1], Some(index_expected))?;
                let Some(index_scalar @ ScalarType::Integer(index_int)) =
                    index.result.and_then(ValueType::scalar)
                else {
                    return Err(crate::reject(
                        id,
                        source,
                        "core index selector is not a fixed integer",
                    ));
                };
                if index_int.is_address() || !self.same_type(index.result, index_expected) {
                    return Err(crate::reject(
                        id,
                        source,
                        "core index selector carrier mismatch",
                    ));
                }
                if !is_array_op && index_scalar != u64_scalar {
                    return Err(crate::reject(
                        id,
                        source,
                        "slice index selector must be u64",
                    ));
                }

                let byte_view = !is_array_op && self.is_readable_byte_view(id, backing_row)?;
                let (element_value_type, element_storage, extent_term) = if byte_view {
                    let u8_scalar = ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"),
                    );
                    (
                        ValueType::plain(u8_scalar),
                        self.plain_scalar_storage(id, u8_scalar)?,
                        None,
                    )
                } else {
                    let (element, qualification, extent) = self.array_element(
                        id,
                        crate::read::authority::Opened::constructing(backing_row),
                    )?;
                    let element_regions = self.collection_element_regions(
                        id,
                        backing_row,
                        base_type.regions(),
                        self.direct_element_view_formal(slots, &base),
                    )?;
                    let element_vt = crate::read::places::with_regions(
                        self.storage_value_type(id, element, qualification)?,
                        element_regions,
                    );
                    (element_vt, element, Some(extent))
                };

                let contract = self.read_collection_contract(
                    id,
                    template_symbol,
                    primitive,
                    base_type,
                    Some(index_scalar),
                    Some(element_value_type),
                    declared_result,
                    extent_term,
                )?;

                let indexed_place = if byte_view {
                    Expression {
                        call_context: None,
                        kind: ExpressionKind::ByteElement {
                            base: Box::new(base),
                            index: Box::new(index),
                            element: element_storage,
                            contract: Box::new(contract),
                        },
                        result: Some(element_value_type),
                        source,
                    }
                } else {
                    Expression {
                        call_context: None,
                        kind: ExpressionKind::Index {
                            base: Box::new(base),
                            index: Box::new(index),
                            contract: Box::new(contract),
                        },
                        result: Some(element_value_type),
                        source,
                    }
                };

                match primitive {
                    CollectionPrimitive::Read | CollectionPrimitive::ReadArray => {
                        if !self.data_type(id, element_storage)?.is_copyable() {
                            return Err(crate::reject(
                                id,
                                source,
                                "reading a collection element by copy requires a copyable element type",
                            ));
                        }
                        Ok(Some(indexed_place))
                    }
                    CollectionPrimitive::Borrow
                    | CollectionPrimitive::BorrowMut
                    | CollectionPrimitive::BorrowArray
                    | CollectionPrimitive::BorrowArrayMut => {
                        let expected_ref = declared_result.ok_or_else(|| {
                            foreign("core borrow operation lost its reference result type")
                        })?;
                        let borrow_expr = Expression {
                            call_context: None,
                            kind: ExpressionKind::Borrow {
                                access,
                                place: Box::new(indexed_place),
                                home: None,
                                window: None,
                            },
                            result: Some(element_value_type),
                            source,
                        };
                        self.finish_reference_value(id, slots, borrow_expr, expected_ref, source)
                            .map(Some)
                    }
                    CollectionPrimitive::Write | CollectionPrimitive::WriteArray => {
                        let value_expected = self.local_type(id, formal_types[2])?;
                        let replacement =
                            self.expression(id, slots, call.arguments[2], Some(value_expected))?;
                        if !self.same_type(replacement.result, value_expected) {
                            return Err(self.mistyped(
                                id,
                                replacement.source,
                                crate::read::rejections::Destination::Parameter,
                                Some(value_expected),
                                replacement.result,
                                "core collection write replacement value",
                            ));
                        }
                        Ok(Some(Expression {
                            call_context: None,
                            kind: ExpressionKind::Block {
                                statements: vec![crate::body::Statement::Store {
                                    slot_home: None,
                                    destination: indexed_place,
                                    value: replacement,
                                    source,
                                }],
                                value: None,
                            },
                            result: None,
                            source,
                        }))
                    }
                    _ => unreachable!(),
                }
            }
        }
    }
}
