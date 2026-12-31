// Support module in `wasm::memory` that resolves target-width byte sizes,
// alignments, record field offsets, and tagged-union layouts for `wasm32` and `wasm64`.

use crate::wasm::id_table::FlatIdMap;

use runtime_abi::ScalarReferenceLayout;
use semantic_vocabulary::{
    IeeeFloatFormat, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use target::NativeTarget;
use terminal_psi::{
    ArrayExtent, ByteSequenceCarrier, StructuralCaseDeclaration, StructuralFieldDeclaration,
    StructuralRecordStorage, StructuralSumStorage, StructuralTypeDeclaration, StructuralTypeShape,
};

use super::arena::align_up;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmFieldLayout {
    pub id: StructuralFieldId,
    pub offset: u64,
    pub size: u64,
    pub align: u64,
    pub field_type: terminal_psi::StructuralFieldType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmSumCaseLayout {
    pub id: StructuralCaseId,
    pub ordinal: usize,
    pub tag_value: i64,
    pub fields: Vec<WasmFieldLayout>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WasmTypeLayoutKind {
    Empty,
    Scalar(ScalarType),
    PointerSized,
    /// Fat descriptor `(ptr: addr_width, len: addr_width)`: 8 bytes on wasm32, 16 on wasm64.
    FatDescriptor,
    /// `ScalarReferenceLayout`: `(addr, codec)` -- 16 bytes on both wasm32 and wasm64.
    Reference(ScalarReferenceLayout),
    /// Fixed/owned byte array or fixed element array.
    FixedBytes {
        element_size: u64,
        element_align: u64,
        count: u64,
    },
    Record {
        fields: Vec<WasmFieldLayout>,
    },
    Sum {
        tag_offset: u64,
        tag_size: u64,
        tag_signed: bool,
        shared_fields: Vec<WasmFieldLayout>,
        cases: Vec<WasmSumCaseLayout>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmTypeLayout {
    pub id: StructuralTypeId,
    pub size: u64,
    pub align: u64,
    pub kind: WasmTypeLayoutKind,
}

pub struct WasmLayouts {
    pub pointer_size: u64,  // 4 on wasm32, 8 on wasm64.
    pub pointer_align: u64, // 4 on wasm32, 8 on wasm64.
    pub reference_layout: ScalarReferenceLayout,
    pub is_memory64: bool,
    layouts: FlatIdMap<StructuralTypeId, WasmTypeLayout>,
}

impl WasmLayouts {
    pub fn build(declarations: &[StructuralTypeDeclaration], target: &NativeTarget) -> Self {
        let pointer_size = (target.pointer_size as u64).max(4);
        let pointer_align = (target.pointer_alignment as u64).max(4);
        let is_memory64 = pointer_size == 8;
        let reference_layout = ScalarReferenceLayout::for_pointer_width(pointer_size as u32);

        let by_id: FlatIdMap<StructuralTypeId, &StructuralTypeDeclaration> = declarations
            .iter()
            .map(|declaration| (declaration.id, declaration))
            .collect();
        let mut engine = Self {
            pointer_size,
            pointer_align,
            reference_layout,
            is_memory64,
            layouts: FlatIdMap::new(),
        };
        let mut visiting = Vec::new();
        for decl in declarations {
            let _ = engine.resolve_size_align(decl.id, &by_id, &mut visiting);
        }
        engine
    }

    pub fn get(&self, id: StructuralTypeId) -> Option<&WasmTypeLayout> {
        self.layouts.get(&id)
    }

    #[cfg(test)]
    pub(crate) fn insert_test_layout(&mut self, layout: WasmTypeLayout) {
        self.layouts.insert(layout.id, layout);
    }

    pub fn fat_descriptor_size(&self) -> u64 {
        self.pointer_size * 2
    }

    pub fn fat_descriptor_align(&self) -> u64 {
        self.pointer_align
    }

    pub fn scalar_size_align(&self, scalar: ScalarType) -> (u64, u64) {
        match scalar {
            ScalarType::UnsizedBoolean => (0, 1),
            ScalarType::BooleanBits(width) => {
                let bytes = u64::from(width.bytes()).next_power_of_two();
                (bytes, bytes.min(8))
            }
            ScalarType::Integer(int) => {
                if int.is_address() {
                    (self.pointer_size, self.pointer_align)
                } else {
                    match int.bits().unwrap_or(64) {
                        0..=8 => (1, 1),
                        9..=16 => (2, 2),
                        17..=32 => (4, 4),
                        33..=64 => (8, 8),
                        bits => {
                            let bytes = u64::from(bits).div_ceil(8).next_power_of_two().min(8);
                            (bytes, bytes)
                        }
                    }
                }
            }
            ScalarType::IeeeFloat(fmt) => match fmt {
                IeeeFloatFormat::Binary32 => (4, 4),
                IeeeFloatFormat::Binary64 => (8, 8),
            },
            ScalarType::Callable(_) => (4, 4),
        }
    }

    pub(crate) fn field_size_align(
        &mut self,
        ft: &terminal_psi::StructuralFieldType,
        by_id: &FlatIdMap<StructuralTypeId, &StructuralTypeDeclaration>,
        visiting: &mut Vec<StructuralTypeId>,
    ) -> (u64, u64) {
        use terminal_psi::StructuralFieldType;
        match ft {
            StructuralFieldType::Atomic(ScalarType::Integer(integer))
                if integer.bits() == Some(128) =>
            {
                (16, 16)
            }
            StructuralFieldType::AtomicBoundedInteger(bounded)
                if bounded.integer_type().bits() == Some(128) =>
            {
                (16, 16)
            }
            StructuralFieldType::Scalar(scalar) | StructuralFieldType::Atomic(scalar) => {
                self.scalar_size_align(*scalar)
            }
            StructuralFieldType::AtomicBoundedInteger(bounded)
            | StructuralFieldType::BoundedInteger(bounded) => {
                self.scalar_size_align(ScalarType::Integer(bounded.integer_type()))
            }
            StructuralFieldType::RefinedScalar(refined) => {
                self.scalar_size_align(refined.carrier())
            }
            StructuralFieldType::IeeeFloat(format) => {
                self.scalar_size_align(ScalarType::IeeeFloat(*format))
            }
            StructuralFieldType::ByteSequence(carrier)
            | StructuralFieldType::PredicateByteSequence { carrier, .. } => {
                self.byte_sequence_size_align(*carrier)
            }
            StructuralFieldType::Structural(id) => self.resolve_size_align(*id, by_id, visiting),
            StructuralFieldType::Erased { .. } => (0, 1),
        }
    }

    fn byte_sequence_size_align(&self, carrier: ByteSequenceCarrier) -> (u64, u64) {
        match carrier {
            ByteSequenceCarrier::BorrowedView { .. } | ByteSequenceCarrier::BoundedView { .. } => {
                (self.fat_descriptor_size(), self.fat_descriptor_align())
            }
            ByteSequenceCarrier::BoundedOwned { capacity } => {
                let len_size = self.pointer_size;
                let total = len_size + capacity;
                (align_up(total, self.pointer_align), self.pointer_align)
            }
        }
    }

    fn resolve_size_align(
        &mut self,
        id: StructuralTypeId,
        by_id: &FlatIdMap<StructuralTypeId, &StructuralTypeDeclaration>,
        visiting: &mut Vec<StructuralTypeId>,
    ) -> (u64, u64) {
        if let Some(existing) = self.layouts.get(&id) {
            return (existing.size, existing.align);
        }
        // Break self-referential cycles by falling back to pointer size/align.
        if visiting.contains(&id) {
            return (self.pointer_size, self.pointer_align);
        }
        visiting.push(id);
        let computed = match by_id.get(&id) {
            None => WasmTypeLayout {
                id,
                size: 0,
                align: 1,
                kind: WasmTypeLayoutKind::Empty,
            },
            Some(decl) => self.compute_decl(decl, by_id, visiting),
        };
        visiting.pop();
        let size_align = (computed.size, computed.align);
        self.layouts.insert(id, computed);
        size_align
    }

    fn compute_decl(
        &mut self,
        declaration: &StructuralTypeDeclaration,
        by_id: &FlatIdMap<StructuralTypeId, &StructuralTypeDeclaration>,
        visiting: &mut Vec<StructuralTypeId>,
    ) -> WasmTypeLayout {
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                let (size, align) = self.scalar_size_align(*scalar);
                WasmTypeLayout {
                    id: declaration.id,
                    size,
                    align,
                    kind: WasmTypeLayoutKind::Scalar(*scalar),
                }
            }
            StructuralTypeShape::AtomicCell(cell) => {
                let scalar = cell.scalar_type();
                let (size, align) = if cell.is_compare_exchange_only() {
                    (16, 16)
                } else {
                    self.scalar_size_align(scalar)
                };
                WasmTypeLayout {
                    id: declaration.id,
                    size,
                    align,
                    kind: WasmTypeLayoutKind::Scalar(scalar),
                }
            }
            StructuralTypeShape::Reference { .. } => WasmTypeLayout {
                id: declaration.id,
                size: self.reference_layout.byte_size as u64,
                align: self.reference_layout.alignment as u64,
                kind: WasmTypeLayoutKind::Reference(self.reference_layout),
            },
            StructuralTypeShape::ElementView { .. } => WasmTypeLayout {
                id: declaration.id,
                size: self.fat_descriptor_size(),
                align: self.fat_descriptor_align(),
                kind: WasmTypeLayoutKind::FatDescriptor,
            },
            StructuralTypeShape::ByteSequence(carrier) => {
                let (size, align) = self.byte_sequence_size_align(*carrier);
                let kind = match carrier {
                    ByteSequenceCarrier::BorrowedView { .. }
                    | ByteSequenceCarrier::BoundedView { .. } => WasmTypeLayoutKind::FatDescriptor,
                    ByteSequenceCarrier::BoundedOwned { capacity } => {
                        WasmTypeLayoutKind::FixedBytes {
                            element_size: 1,
                            element_align: 1,
                            count: *capacity,
                        }
                    }
                };
                WasmTypeLayout {
                    id: declaration.id,
                    size,
                    align,
                    kind,
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                let (elem_size, elem_align) = self.resolve_size_align(*element, by_id, visiting);
                let count = match length {
                    ArrayExtent::Literal(count) => *count,
                    ArrayExtent::Application(_) | ArrayExtent::Parameter { .. } => 0,
                };
                let eff_align = elem_align.max(1);
                let stride = align_up(elem_size, eff_align);
                let total = stride.saturating_mul(count);
                WasmTypeLayout {
                    id: declaration.id,
                    size: total,
                    align: eff_align,
                    kind: WasmTypeLayoutKind::FixedBytes {
                        element_size: stride,
                        element_align: eff_align,
                        count,
                    },
                }
            }
            StructuralTypeShape::Record { fields, storage } => {
                self.compute_record(declaration.id, fields, storage, by_id, visiting)
            }
            StructuralTypeShape::Sum { cases } => {
                self.compute_conventional_sum(declaration.id, &[], cases, by_id, visiting)
            }
            StructuralTypeShape::Mixed { fields, cases } => {
                self.compute_conventional_sum(declaration.id, fields, cases, by_id, visiting)
            }
            StructuralTypeShape::TargetSum {
                storage,
                fields,
                cases,
            } => match storage {
                StructuralSumStorage::Resolved(geo) => {
                    let tag_offset = geo.tag_byte_offset;
                    let tag_size = geo.tag.byte_size.max(1);
                    let max_align = geo.storage.byte_alignment.max(1);
                    let mut shared_layouts = Vec::with_capacity(fields.len());
                    for (field_index, field) in fields.iter().enumerate() {
                        let (field_size, al) =
                            self.field_size_align(&field.field_type, by_id, visiting);
                        let offset = geo
                            .common_field_offsets
                            .get(field_index)
                            .copied()
                            .unwrap_or(0);
                        shared_layouts.push(WasmFieldLayout {
                            id: field.id,
                            offset,
                            size: field_size,
                            align: al.max(1),
                            field_type: field.field_type.clone(),
                        });
                    }
                    let mut case_layouts = Vec::with_capacity(cases.len());
                    for (ord, case) in cases.iter().enumerate() {
                        let tag_val = geo
                            .case_tag_values
                            .as_ref()
                            .and_then(|vals| vals.get(ord).copied())
                            .map(|tag| tag as i64)
                            .unwrap_or(ord as i64);
                        let offsets = geo
                            .case_field_offsets
                            .get(ord)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        let mut cfields = Vec::with_capacity(case.fields.len());
                        for (fi, field) in case.fields.iter().enumerate() {
                            let (field_size, al) =
                                self.field_size_align(&field.field_type, by_id, visiting);
                            let offset =
                                offsets.get(fi).copied().unwrap_or(geo.payload_byte_offset);
                            cfields.push(WasmFieldLayout {
                                id: field.id,
                                offset,
                                size: field_size,
                                align: al.max(1),
                                field_type: field.field_type.clone(),
                            });
                        }
                        case_layouts.push(WasmSumCaseLayout {
                            id: case.id,
                            ordinal: ord,
                            tag_value: tag_val,
                            fields: cfields,
                        });
                    }
                    WasmTypeLayout {
                        id: declaration.id,
                        size: geo.storage.byte_size,
                        align: max_align,
                        kind: WasmTypeLayoutKind::Sum {
                            tag_offset,
                            tag_size,
                            tag_signed: false,
                            shared_fields: shared_layouts,
                            cases: case_layouts,
                        },
                    }
                }
                _ => self.compute_conventional_sum(declaration.id, fields, cases, by_id, visiting),
            },
            StructuralTypeShape::Opaque | StructuralTypeShape::BorrowingOpaque { .. } => {
                WasmTypeLayout {
                    id: declaration.id,
                    size: self.pointer_size,
                    align: self.pointer_align,
                    kind: WasmTypeLayoutKind::PointerSized,
                }
            }
            StructuralTypeShape::TypeParameter => WasmTypeLayout {
                id: declaration.id,
                size: 0,
                align: 1,
                kind: WasmTypeLayoutKind::Empty,
            },
        }
    }

    fn layout_fields_seq(
        &mut self,
        start_offset: u64,
        fields: &[StructuralFieldDeclaration],
        by_id: &FlatIdMap<StructuralTypeId, &StructuralTypeDeclaration>,
        visiting: &mut Vec<StructuralTypeId>,
    ) -> (Vec<WasmFieldLayout>, u64, u64) {
        let mut cursor = start_offset;
        let mut max_align = 1u64;
        let mut out = Vec::with_capacity(fields.len());
        for field in fields {
            if field.relevance.is_erased() {
                out.push(WasmFieldLayout {
                    id: field.id,
                    offset: cursor,
                    size: 0,
                    align: 1,
                    field_type: field.field_type.clone(),
                });
                continue;
            }
            let (field_size, al) = self.field_size_align(&field.field_type, by_id, visiting);
            let al = al.max(1);
            cursor = align_up(cursor, al);
            out.push(WasmFieldLayout {
                id: field.id,
                offset: cursor,
                size: field_size,
                align: al,
                field_type: field.field_type.clone(),
            });
            cursor += field_size;
            max_align = max_align.max(al);
        }
        (out, cursor, max_align)
    }

    fn compute_record(
        &mut self,
        id: StructuralTypeId,
        fields: &[StructuralFieldDeclaration],
        storage: &StructuralRecordStorage,
        by_id: &FlatIdMap<StructuralTypeId, &StructuralTypeDeclaration>,
        visiting: &mut Vec<StructuralTypeId>,
    ) -> WasmTypeLayout {
        if let StructuralRecordStorage::Authored(authored)
        | StructuralRecordStorage::AccessView(authored)
        | StructuralRecordStorage::Accessor(authored) = storage
        {
            let mut max_align = authored.byte_alignment.max(1);
            let mut max_end = authored.byte_size;
            let mut out = Vec::with_capacity(fields.len());
            for field in fields {
                if field.relevance.is_erased() {
                    out.push(WasmFieldLayout {
                        id: field.id,
                        offset: 0,
                        size: 0,
                        align: 1,
                        field_type: field.field_type.clone(),
                    });
                    continue;
                }
                let (field_size, al) = self.field_size_align(&field.field_type, by_id, visiting);
                let offset = field
                    .storage
                    .as_ref()
                    .and_then(|storage| storage.byte_offset())
                    .unwrap_or(0);
                out.push(WasmFieldLayout {
                    id: field.id,
                    offset,
                    size: field_size,
                    align: al.max(1),
                    field_type: field.field_type.clone(),
                });
                max_end = max_end.max(offset.saturating_add(field_size));
                max_align = max_align.max(al);
            }
            return WasmTypeLayout {
                id,
                size: align_up(max_end, max_align),
                align: max_align,
                kind: WasmTypeLayoutKind::Record { fields: out },
            };
        }

        let (field_layouts, end, max_align) = self.layout_fields_seq(0, fields, by_id, visiting);
        WasmTypeLayout {
            id,
            size: align_up(end, max_align),
            align: max_align,
            kind: WasmTypeLayoutKind::Record {
                fields: field_layouts,
            },
        }
    }

    fn compute_conventional_sum(
        &mut self,
        id: StructuralTypeId,
        shared_fields: &[StructuralFieldDeclaration],
        cases: &[StructuralCaseDeclaration],
        by_id: &FlatIdMap<StructuralTypeId, &StructuralTypeDeclaration>,
        visiting: &mut Vec<StructuralTypeId>,
    ) -> WasmTypeLayout {
        // Conventional sum layout: 4-byte i32 tag at offset 0.
        let mut max_align = 4u64;
        let (shared_layouts, shared_end, shared_align) =
            self.layout_fields_seq(4, shared_fields, by_id, visiting);
        max_align = max_align.max(shared_align);

        let payload_base = shared_end;
        let mut max_case_end = 0u64;
        let mut payload_max_align = 1u64;
        let mut case_layouts = Vec::with_capacity(cases.len());
        for (case_ordinal, case_declaration) in cases.iter().enumerate() {
            let (case_fields, case_end, case_align) =
                self.layout_fields_seq(0, &case_declaration.fields, by_id, visiting);
            payload_max_align = payload_max_align.max(case_align);
            max_case_end = max_case_end.max(case_end);
            case_layouts.push(WasmSumCaseLayout {
                id: case_declaration.id,
                ordinal: case_ordinal,
                tag_value: case_ordinal as i64,
                fields: case_fields,
            });
        }

        let aligned_payload_start = align_up(payload_base, payload_max_align);
        for case_layout in &mut case_layouts {
            for field in &mut case_layout.fields {
                field.offset += aligned_payload_start;
            }
        }
        let payload_max_end = if cases.is_empty() {
            payload_base
        } else {
            payload_base.max(aligned_payload_start + max_case_end)
        };
        max_align = max_align.max(payload_max_align);
        let total_size = align_up(payload_max_end.max(4), max_align);

        WasmTypeLayout {
            id,
            size: total_size,
            align: max_align,
            kind: WasmTypeLayoutKind::Sum {
                tag_offset: 0,
                tag_size: 4,
                tag_signed: true,
                shared_fields: shared_layouts,
                cases: case_layouts,
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType};
    use terminal_psi::{
        BindingRelevance, StructuralFieldType, StructuralMultiplicity, TerminalIdentityIndex,
    };

    fn make_decl(id: u32, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: StructuralTypeId::new(u64::from(id)).unwrap(),
            identity: TerminalIdentityIndex(id),
            shape,
            quotient_carrier: None,
            owns_linear_claim: false,
            has_erased_lifetimes: false,
            no_code_affine_cleanup: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        }
    }

    fn make_field(
        id: u32,
        field_type: StructuralFieldType,
        relevance: BindingRelevance,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(u64::from(id)).unwrap(),
            identity: TerminalIdentityIndex(id),
            relevance,
            storage: None,
            field_type,
            inline_carrier: None,
        }
    }

    #[test]
    fn wasm_layouts_resolves_records_sums_arrays_and_cycles_without_cloning() {
        let u8_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let address_type = ScalarType::Integer(IntegerType::supported_address_representation());

        let rec_id = StructuralTypeId::new(1).unwrap();
        let arr_id = StructuralTypeId::new(2).unwrap();
        let sum_id = StructuralTypeId::new(3).unwrap();
        let cyc_id = StructuralTypeId::new(4).unwrap();

        let declarations = vec![
            // Record { flag: bool (1/1), erased (0/1), ptr: usize (4/4 or 8/8), val: u64 (8/8) }
            make_decl(
                1,
                StructuralTypeShape::Record {
                    fields: vec![
                        make_field(
                            1,
                            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            )),
                            BindingRelevance::Relevant,
                        ),
                        make_field(
                            2,
                            StructuralFieldType::Scalar(u64_ty),
                            BindingRelevance::Erased,
                        ),
                        make_field(
                            3,
                            StructuralFieldType::Scalar(address_type),
                            BindingRelevance::Relevant,
                        ),
                        make_field(
                            4,
                            StructuralFieldType::Scalar(u64_ty),
                            BindingRelevance::Relevant,
                        ),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            // FixedArray<Record, 3>
            make_decl(
                2,
                StructuralTypeShape::FixedArray {
                    element: rec_id,
                    length: ArrayExtent::Literal(3),
                },
            ),
            // Mixed Sum: shared u8 (offset 4) + case0 (u8) / case1 (u64 -> aligns payload to 8, total 16)
            make_decl(
                3,
                StructuralTypeShape::Mixed {
                    fields: vec![make_field(
                        10,
                        StructuralFieldType::Scalar(u8_ty),
                        BindingRelevance::Relevant,
                    )],
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(1).unwrap(),
                            identity: TerminalIdentityIndex(11),
                            fields: vec![make_field(
                                11,
                                StructuralFieldType::Scalar(u8_ty),
                                BindingRelevance::Relevant,
                            )],
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(2).unwrap(),
                            identity: TerminalIdentityIndex(12),
                            fields: vec![make_field(
                                12,
                                StructuralFieldType::Scalar(u64_ty),
                                BindingRelevance::Relevant,
                            )],
                        },
                    ],
                },
            ),
            // Self-referential record falls back to pointer size/align on cycle.
            make_decl(
                4,
                StructuralTypeShape::Record {
                    fields: vec![make_field(
                        20,
                        StructuralFieldType::Structural(cyc_id),
                        BindingRelevance::Relevant,
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];

        let lay32 = WasmLayouts::build(&declarations, &NativeTarget::wasm32_wasi());
        let rec32 = lay32.get(rec_id).expect("record layout on wasm32");
        assert_eq!((rec32.size, rec32.align), (16, 8));
        assert_eq!(lay32.get(arr_id).unwrap().size, 48);
        let sum32 = lay32.get(sum_id).expect("sum layout on wasm32");
        assert_eq!((sum32.size, sum32.align), (16, 8));
        if let WasmTypeLayoutKind::Sum {
            shared_fields,
            cases,
            ..
        } = &sum32.kind
        {
            assert_eq!(shared_fields[0].offset, 4);
            assert_eq!(cases[0].fields[0].offset, 8);
            assert_eq!(cases[1].fields[0].offset, 8);
        } else {
            panic!("expected Sum layout");
        }
        let cyc32 = lay32.get(cyc_id).expect("cyclic layout on wasm32");
        assert_eq!((cyc32.size, cyc32.align), (4, 4));

        let lay64 = WasmLayouts::build(&declarations, &NativeTarget::wasm64_wasi());
        let rec64 = lay64.get(rec_id).expect("record layout on wasm64");
        assert_eq!((rec64.size, rec64.align), (24, 8));
        assert_eq!(lay64.get(arr_id).unwrap().size, 72);
        let cyc64 = lay64.get(cyc_id).expect("cyclic layout on wasm64");
        assert_eq!((cyc64.size, cyc64.align), (8, 8));
    }

    #[test]
    fn access_view_accessor_records_and_128_bit_bounded_atomics_honor_storage_geometry() {
        use semantic_vocabulary::{
            AuthoredFieldStorage, AuthoredRecordStorage, BoundedIntegerType, IntegerValue,
        };

        let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u128_int = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
        let u128_bounded = BoundedIntegerType::new(
            u128_int,
            IntegerValue::Unsigned(0),
            IntegerValue::Unsigned(100),
        )
        .unwrap();

        let view_id = StructuralTypeId::new(10).unwrap();
        let accessor_id = StructuralTypeId::new(11).unwrap();
        let atomic_id = StructuralTypeId::new(12).unwrap();

        let mut offset_field = make_field(
            1,
            StructuralFieldType::Scalar(u32_ty),
            BindingRelevance::Relevant,
        );
        offset_field.storage = Some(AuthoredFieldStorage::Direct { byte_offset: 8 });
        let erased_u64 = make_field(
            2,
            StructuralFieldType::Scalar(u64_ty),
            BindingRelevance::Erased,
        );
        let authored = AuthoredRecordStorage {
            byte_size: 16,
            byte_alignment: 4,
        };

        let declarations = vec![
            make_decl(
                10,
                StructuralTypeShape::Record {
                    fields: vec![offset_field.clone(), erased_u64.clone()],
                    storage: StructuralRecordStorage::AccessView(authored),
                },
            ),
            make_decl(
                11,
                StructuralTypeShape::Record {
                    fields: vec![offset_field, erased_u64],
                    storage: StructuralRecordStorage::Accessor(authored),
                },
            ),
            make_decl(
                12,
                StructuralTypeShape::Record {
                    fields: vec![make_field(
                        3,
                        StructuralFieldType::AtomicBoundedInteger(std::sync::Arc::new(
                            u128_bounded,
                        )),
                        BindingRelevance::Relevant,
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];

        let layouts = WasmLayouts::build(&declarations, &NativeTarget::wasm32_wasi());
        for id in [view_id, accessor_id] {
            let layout = layouts.get(id).expect("authored view/accessor layout");
            assert_eq!((layout.size, layout.align), (16, 4));
            let WasmTypeLayoutKind::Record { fields } = &layout.kind else {
                panic!("expected Record layout");
            };
            assert_eq!((fields[0].offset, fields[0].size), (8, 4));
            assert_eq!((fields[1].size, fields[1].align), (0, 1));
        }
        let atomic = layouts
            .get(atomic_id)
            .expect("128-bit bounded atomic layout");
        assert_eq!((atomic.size, atomic.align), (16, 16));
    }
}
