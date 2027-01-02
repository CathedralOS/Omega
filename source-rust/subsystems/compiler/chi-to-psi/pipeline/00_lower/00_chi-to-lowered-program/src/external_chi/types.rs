#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

//! External Chi type lowering: maps `ChiType` and `HostType` declarations
//! into `chi_internal::body::{ValueType, RecordType, StorageShape}` tables
//! with canonical nominal and field/case identities.

use std::sync::Arc;

use arena::IdTable;
use chi::{
    ChiModuleView, ChiMultiplicity, ChiNominalKind, ChiOverflowPolicy, ChiScalarType, ChiSecrecy,
    ChiType, ChiTypeId, ResolvedHostNominalId,
};
use chi_admission::{HostType, HostTypeId, ReceivingEnvironment};
use semantic_vocabulary::{
    BooleanWidth, IeeeFloatFormat, IntegerSign, IntegerType, ScalarSecrecy, ScalarType,
    StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{ArrayExtent, ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity};

use crate::body::{
    CaseType, DomainSet, Policy, Qualification, RecordField, RecordIdentity, RecordType, Regions,
    StorageShape, ValueType,
};
use crate::handoff::{CaseFieldNames, RecordDeclarationIdentity};

/// Canonical lowered type descriptor used throughout external Chi lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LoweredTypeKind {
    Unit,
    Scalar {
        chi_scalar: ChiScalarType,
        chi_policy: ChiOverflowPolicy,
        scalar_type: ScalarType,
        qualification: Qualification,
    },
    FixedArray {
        record_id: StructuralTypeId,
        element_type: ExternalTypeId,
        length: u64,
    },
    Slice {
        record_id: StructuralTypeId,
        element_type: ExternalTypeId,
        mutable: bool,
        is_byte_slice: bool,
    },
    Reference {
        record_id: StructuralTypeId,
        target_type: ExternalTypeId,
        mutable: bool,
    },
    LocalNominal {
        decl_index: u32,
        record_id: StructuralTypeId,
        kind: ChiNominalKind,
        multiplicity: ChiMultiplicity,
    },
    HostNominal {
        host_id: ResolvedHostNominalId,
        record_id: StructuralTypeId,
        kind: ChiNominalKind,
        multiplicity: ChiMultiplicity,
    },
    PackedVector {
        record_id: StructuralTypeId,
        element: ChiScalarType,
        lanes: u16,
        secrecy: ChiSecrecy,
    },
}

/// Dense 0-based index into `ExternalTypeContext::types`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub(crate) struct ExternalTypeId(pub u32);

/// Field metadata cached per lowered nominal record type.
#[derive(Debug, Clone)]
pub(crate) struct LoweredFieldMeta {
    pub name: Box<str>,
    pub field_index: usize,
    pub field_id: StructuralFieldId,
    pub field_type: ExternalTypeId,
}

/// Case metadata cached per lowered nominal sum type.
#[derive(Debug, Clone)]
pub(crate) struct LoweredCaseMeta {
    pub name: Box<str>,
    pub case_index: usize,
    pub payload_type: Option<ExternalTypeId>,
}

/// Metadata table for one lowered nominal declaration.
#[derive(Debug, Clone)]
pub(crate) struct LoweredNominalMeta {
    pub record_id: StructuralTypeId,
    pub fields: Box<[LoweredFieldMeta]>,
    pub cases: Box<[LoweredCaseMeta]>,
}

/// Converts Chi and Host types into `chi_internal` structural and scalar types.
pub(crate) struct ExternalTypeContext {
    pub records: IdTable<StructuralTypeId, RecordType>,
    pub record_declarations: Vec<RecordDeclarationIdentity>,
    host_nominal_bindings: Box<[(ResolvedHostNominalId, StructuralTypeId)]>,
    types: Vec<LoweredTypeKind>,
    chi_type_map: Vec<Option<ExternalTypeId>>,
    host_type_map: Vec<Option<ExternalTypeId>>,
    local_nominal_meta: Vec<Option<LoweredNominalMeta>>,
    host_nominal_meta: Vec<(ResolvedHostNominalId, LoweredNominalMeta)>,
    primitive_scalar_records: Vec<(ScalarType, Qualification, StructuralTypeId)>,
    byte_slice_records: Vec<(Option<StructuralAccess>, StructuralTypeId)>,
    element_view_records: Vec<(
        StructuralTypeId,
        Qualification,
        Option<StructuralAccess>,
        StructuralTypeId,
    )>,
    fixed_array_records: Vec<(StructuralTypeId, Qualification, u64, StructuralTypeId)>,
    reference_records: Vec<(StructuralTypeId, StructuralAccess, StructuralTypeId)>,
    next_field_id: u64,
    next_case_id: u64,
}

impl ExternalTypeContext {
    pub(crate) fn new(
        view: ChiModuleView<'_>,
        environment: &ReceivingEnvironment,
    ) -> Result<Self, String> {
        let context = Self {
            records: IdTable::default(),
            record_declarations: Vec::new(),
            host_nominal_bindings: Box::from([]),
            types: Vec::new(),
            chi_type_map: vec![None; view.types.len()],
            host_type_map: vec![None; 64],
            local_nominal_meta: vec![None; view.local_nominals.len()],
            host_nominal_meta: Vec::new(),
            primitive_scalar_records: Vec::new(),
            byte_slice_records: Vec::new(),
            element_view_records: Vec::new(),
            fixed_array_records: Vec::new(),
            reference_records: Vec::new(),
            next_field_id: 1,
            next_case_id: 1,
        };
        let _ = environment;
        Ok(context)
    }

    /// Construct an `ExternalTypeContext` seeded from an existing authored
    /// compilation's `records` table so imported host nominals, slices, arrays,
    /// references, and scalar homes reuse the exact host `StructuralTypeId`s.
    pub(crate) fn from_extracted(
        view: ChiModuleView<'_>,
        existing_records: IdTable<StructuralTypeId, RecordType>,
        host_nominal_bindings: &[(ResolvedHostNominalId, StructuralTypeId)],
    ) -> Result<Self, String> {
        let mut max_field_id = 0u64;
        let mut max_case_id = 0u64;
        let mut primitive_scalar_records = Vec::new();
        let mut byte_slice_records = Vec::new();
        let mut element_view_records = Vec::new();
        let mut fixed_array_records = Vec::new();
        let mut reference_records = Vec::new();

        for (record_id, record) in existing_records.iter() {
            for erased_field in record.erased.iter() {
                max_field_id = max_field_id.max(erased_field.id.get());
            }
            match &record.shape {
                StorageShape::Record(fields) => {
                    for field in fields.iter() {
                        max_field_id = max_field_id.max(field.id.get());
                    }
                }
                StorageShape::Sum(cases) => {
                    for sum_case in cases.iter() {
                        max_case_id = max_case_id.max(sum_case.id.get());
                        for field in sum_case.fields.iter() {
                            max_field_id = max_field_id.max(field.id.get());
                        }
                    }
                }
                StorageShape::PrimitiveScalar {
                    scalar_type,
                    qualification,
                } => {
                    if !primitive_scalar_records
                        .iter()
                        .any(|(sc, qual, _)| *sc == *scalar_type && *qual == *qualification)
                    {
                        primitive_scalar_records.push((*scalar_type, *qualification, record_id));
                    }
                }
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                    if !byte_slice_records
                        .iter()
                        .any(|(existing_access, _)| *existing_access == *access)
                    {
                        byte_slice_records.push((*access, record_id));
                    }
                }
                StorageShape::ElementView {
                    element,
                    qualification,
                    access,
                } => {
                    if !element_view_records.iter().any(
                        |(existing_elem, existing_qual, existing_access, _)| {
                            *existing_elem == *element
                                && *existing_qual == *qualification
                                && *existing_access == *access
                        },
                    ) {
                        element_view_records.push((*element, *qualification, *access, record_id));
                    }
                }
                StorageShape::FixedArray {
                    element,
                    qualification,
                    length: ArrayExtent::Literal(length),
                } => {
                    if !fixed_array_records.iter().any(
                        |(existing_elem, existing_qual, existing_len, _)| {
                            *existing_elem == *element
                                && *existing_qual == *qualification
                                && *existing_len == *length
                        },
                    ) {
                        fixed_array_records.push((*element, *qualification, *length, record_id));
                    }
                }
                StorageShape::Reference { referent, access } => {
                    if !reference_records
                        .iter()
                        .any(|(existing_ref, existing_access, _)| {
                            *existing_ref == *referent && *existing_access == *access
                        })
                    {
                        reference_records.push((*referent, *access, record_id));
                    }
                }
                StorageShape::Opaque
                | StorageShape::BorrowingOpaque { .. }
                | StorageShape::ByteSequence(_)
                | StorageShape::FixedArray {
                    length: ArrayExtent::Application(_) | ArrayExtent::Parameter { .. },
                    ..
                }
                | StorageShape::AtomicCell(..) => {}
            }
        }

        let next_field_id = max_field_id
            .checked_add(1)
            .ok_or_else(|| "host structural field identity overflow".to_owned())?;
        let next_case_id = max_case_id
            .checked_add(1)
            .ok_or_else(|| "host structural case identity overflow".to_owned())?;

        Ok(Self {
            records: existing_records,
            record_declarations: Vec::new(),
            host_nominal_bindings: host_nominal_bindings.to_vec().into_boxed_slice(),
            types: Vec::new(),
            chi_type_map: vec![None; view.types.len()],
            host_type_map: vec![None; 64],
            local_nominal_meta: vec![None; view.local_nominals.len()],
            host_nominal_meta: Vec::new(),
            primitive_scalar_records,
            byte_slice_records,
            element_view_records,
            fixed_array_records,
            reference_records,
            next_field_id,
            next_case_id,
        })
    }

    #[inline]
    pub(crate) fn kind(&self, type_id: ExternalTypeId) -> LoweredTypeKind {
        self.types[type_id.0 as usize]
    }

    pub(crate) fn value_type(&self, type_id: ExternalTypeId) -> Option<ValueType> {
        match self.kind(type_id) {
            LoweredTypeKind::Unit => None,
            LoweredTypeKind::Scalar {
                scalar_type,
                qualification,
                ..
            } => Some(ValueType::Scalar(scalar_type, qualification)),
            LoweredTypeKind::FixedArray { record_id, .. }
            | LoweredTypeKind::Slice { record_id, .. }
            | LoweredTypeKind::Reference { record_id, .. }
            | LoweredTypeKind::LocalNominal { record_id, .. }
            | LoweredTypeKind::HostNominal { record_id, .. }
            | LoweredTypeKind::PackedVector { record_id, .. } => Some(ValueType::Record(
                record_id,
                Qualification::NONE,
                Regions::NONE,
            )),
        }
    }

    pub(crate) fn intern_kind(&mut self, kind: LoweredTypeKind) -> ExternalTypeId {
        if let Some(existing) = self.types.iter().position(|entry| *entry == kind) {
            return ExternalTypeId(existing as u32);
        }
        let id = ExternalTypeId(self.types.len() as u32);
        self.types.push(kind);
        id
    }

    pub(crate) fn intern_scalar(
        &mut self,
        chi_scalar: ChiScalarType,
        secrecy: ChiSecrecy,
        policy: ChiOverflowPolicy,
    ) -> Result<ExternalTypeId, String> {
        let scalar_type = lower_scalar_type(chi_scalar)?;
        // Validate policy compatibility, but keep Chi overflow policy separate
        // from Psi scalar qualification domains so wrapping/saturating
        // arithmetic lowers directly to `WrappingInteger*` /
        // `SaturatingInteger*` ops without splitting a coercion block on every
        // constant, expression, and cast (matching Omega source `+%`/`-%`/%).
        let _ = lower_overflow_policy(policy, chi_scalar)?;
        let qualification = Qualification::NONE.with_secrecy(lower_secrecy(secrecy));
        Ok(self.intern_kind(LoweredTypeKind::Scalar {
            chi_scalar,
            chi_policy: policy,
            scalar_type,
            qualification,
        }))
    }

    pub(crate) fn intern_packed_vector(
        &mut self,
        element: ChiScalarType,
        lanes: u16,
        secrecy: ChiSecrecy,
    ) -> Result<ExternalTypeId, String> {
        let scalar_type = lower_scalar_type(element)?;
        let qualification = Qualification::NONE.with_secrecy(lower_secrecy(secrecy));
        let elem_record = self.intern_primitive_scalar_record(scalar_type, qualification);
        let record_id = self.intern_fixed_array_record(
            elem_record,
            qualification,
            u64::from(lanes),
            StructuralMultiplicity::Unrestricted,
        );
        Ok(self.intern_kind(LoweredTypeKind::PackedVector {
            record_id,
            element,
            lanes,
            secrecy,
        }))
    }

    pub(crate) fn intern_slice(
        &mut self,
        element_type: ExternalTypeId,
        mutable: bool,
    ) -> Result<ExternalTypeId, String> {
        let access = if mutable {
            StructuralAccess::MutableBorrow
        } else {
            StructuralAccess::SharedBorrow
        };
        let is_byte_slice = matches!(
            self.kind(element_type),
            LoweredTypeKind::Scalar {
                chi_scalar: ChiScalarType::U8,
                qualification,
                ..
            } if qualification.is_none()
        );
        let record_id = if is_byte_slice {
            self.intern_byte_slice_record(Some(access))
        } else {
            let (elem_record, elem_qual) = self.storage_record_for_element(element_type)?;
            self.intern_element_view_record(elem_record, elem_qual, Some(access), None)
        };
        Ok(self.intern_kind(LoweredTypeKind::Slice {
            record_id,
            element_type,
            mutable,
            is_byte_slice,
        }))
    }

    pub(crate) fn intern_fixed_array(
        &mut self,
        element_type: ExternalTypeId,
        length: u64,
    ) -> Result<ExternalTypeId, String> {
        let (elem_record, elem_qual) = self.storage_record_for_element(element_type)?;
        let multiplicity = self.multiplicity_of_type(element_type);
        let record_id =
            self.intern_fixed_array_record(elem_record, elem_qual, length, multiplicity);
        Ok(self.intern_kind(LoweredTypeKind::FixedArray {
            record_id,
            element_type,
            length,
        }))
    }

    pub(crate) fn intern_reference(
        &mut self,
        target_type: ExternalTypeId,
        mutable: bool,
    ) -> Result<ExternalTypeId, String> {
        let access = if mutable {
            StructuralAccess::MutableBorrow
        } else {
            StructuralAccess::SharedBorrow
        };
        let (target_record, _) = self.storage_record_for_element(target_type)?;
        let record_id = self.intern_reference_record(target_record, access);
        Ok(self.intern_kind(LoweredTypeKind::Reference {
            record_id,
            target_type,
            mutable,
        }))
    }

    pub(crate) fn lower_chi_type(
        &mut self,
        type_id: ChiTypeId,
        view: ChiModuleView<'_>,
        resolved_nominals: &[ResolvedHostNominalId],
        environment: &ReceivingEnvironment,
    ) -> Result<ExternalTypeId, String> {
        let slot = type_id
            .index()
            .ok_or_else(|| format!("invalid ChiTypeId({})", type_id.raw()))?;
        if let Some(existing) = self.chi_type_map.get(slot).copied().flatten() {
            return Ok(existing);
        }
        let chi_type = view
            .get_type(type_id)
            .ok_or_else(|| format!("out-of-range ChiTypeId({})", type_id.raw()))?;
        let lowered = match chi_type {
            ChiType::Unit => self.intern_kind(LoweredTypeKind::Unit),
            ChiType::Scalar {
                scalar,
                secrecy,
                policy,
            } => self.intern_scalar(scalar, secrecy, policy)?,
            ChiType::FixedArray { element, length } => {
                let elem_type =
                    self.lower_chi_type(element, view, resolved_nominals, environment)?;
                self.intern_fixed_array(elem_type, length)?
            }
            ChiType::SharedSlice { element } => {
                let elem_type =
                    self.lower_chi_type(element, view, resolved_nominals, environment)?;
                self.intern_slice(elem_type, false)?
            }
            ChiType::MutableSlice { element } => {
                let elem_type =
                    self.lower_chi_type(element, view, resolved_nominals, environment)?;
                self.intern_slice(elem_type, true)?
            }
            ChiType::SharedRef { target } => {
                let target_type =
                    self.lower_chi_type(target, view, resolved_nominals, environment)?;
                self.intern_reference(target_type, false)?
            }
            ChiType::MutableRef { target } => {
                let target_type =
                    self.lower_chi_type(target, view, resolved_nominals, environment)?;
                self.intern_reference(target_type, true)?
            }
            ChiType::LocalNominal { decl_index } => {
                self.lower_local_nominal(decl_index, view, resolved_nominals, environment)?
            }
            ChiType::ImportedNominal { import_index } => {
                let host_id = *resolved_nominals
                    .get(import_index as usize)
                    .ok_or_else(|| format!("unresolved imported nominal index {import_index}"))?;
                self.lower_host_nominal(host_id, environment)?
            }
            ChiType::PackedVector {
                element,
                lanes,
                secrecy,
            } => self.intern_packed_vector(element, lanes, secrecy)?,
        };
        if slot >= self.chi_type_map.len() {
            self.chi_type_map.resize(slot + 1, None);
        }
        self.chi_type_map[slot] = Some(lowered);
        Ok(lowered)
    }

    pub(crate) fn lower_host_type(
        &mut self,
        type_id: HostTypeId,
        environment: &ReceivingEnvironment,
    ) -> Result<ExternalTypeId, String> {
        let slot = type_id
            .index()
            .ok_or_else(|| format!("invalid HostTypeId({})", type_id.0))?;
        if let Some(existing) = self.host_type_map.get(slot).copied().flatten() {
            return Ok(existing);
        }
        let host_type = environment
            .host_type(type_id)
            .ok_or_else(|| format!("out-of-range HostTypeId({})", type_id.0))?;
        let lowered = match host_type {
            HostType::Unit => self.intern_kind(LoweredTypeKind::Unit),
            HostType::Scalar {
                scalar,
                secrecy,
                policy,
            } => self.intern_scalar(scalar, secrecy, policy)?,
            HostType::FixedArray { element, length } => {
                let elem_type = self.lower_host_type(element, environment)?;
                self.intern_fixed_array(elem_type, length)?
            }
            HostType::SharedSlice { element } => {
                let elem_type = self.lower_host_type(element, environment)?;
                self.intern_slice(elem_type, false)?
            }
            HostType::MutableSlice { element } => {
                let elem_type = self.lower_host_type(element, environment)?;
                self.intern_slice(elem_type, true)?
            }
            HostType::SharedRef { target } => {
                let target_type = self.lower_host_type(target, environment)?;
                self.intern_reference(target_type, false)?
            }
            HostType::MutableRef { target } => {
                let target_type = self.lower_host_type(target, environment)?;
                self.intern_reference(target_type, true)?
            }
            HostType::HostNominal { nominal_id } => {
                self.lower_host_nominal(nominal_id, environment)?
            }
            HostType::PackedVector {
                element,
                lanes,
                secrecy,
            } => self.intern_packed_vector(element, lanes, secrecy)?,
        };
        if slot >= self.host_type_map.len() {
            self.host_type_map.resize(slot + 1, None);
        }
        self.host_type_map[slot] = Some(lowered);
        Ok(lowered)
    }

    fn lower_local_nominal(
        &mut self,
        decl_index: u32,
        view: ChiModuleView<'_>,
        resolved_nominals: &[ResolvedHostNominalId],
        environment: &ReceivingEnvironment,
    ) -> Result<ExternalTypeId, String> {
        let decl = *view
            .local_nominals
            .get(decl_index as usize)
            .ok_or_else(|| format!("invalid local nominal index {decl_index}"))?;
        if let Some(existing) = self
            .local_nominal_meta
            .get(decl_index as usize)
            .and_then(|entry| entry.as_ref())
        {
            return Ok(self.intern_kind(LoweredTypeKind::LocalNominal {
                decl_index,
                record_id: existing.record_id,
                kind: decl.kind,
                multiplicity: decl.multiplicity,
            }));
        }
        let decl_name = view
            .str_text(decl.name)
            .ok_or_else(|| format!("local nominal {decl_index} has invalid name"))?;
        let identity_text: Arc<str> = Arc::from(format!("chi::local::{decl_name}"));
        let multiplicity = lower_multiplicity(decl.multiplicity);

        let (shape, fields_meta, cases_meta, field_names, case_names, case_field_names) = match decl
            .kind
        {
            ChiNominalKind::Record => {
                let raw_fields = decl
                    .fields
                    .checked_slice(view.record_fields)
                    .ok_or_else(|| format!("local record `{decl_name}` has invalid fields"))?;
                let mut record_fields = Vec::with_capacity(raw_fields.len());
                let mut meta = Vec::with_capacity(raw_fields.len());
                let mut names = Vec::with_capacity(raw_fields.len());
                for (field_index, field) in raw_fields.iter().enumerate() {
                    let field_name = view.str_text(field.name).ok_or_else(|| {
                        format!("local record `{decl_name}` field has invalid name")
                    })?;
                    let field_type = self.lower_chi_type(
                        field.field_type,
                        view,
                        resolved_nominals,
                        environment,
                    )?;
                    let field_value_type = self.value_type(field_type).ok_or_else(|| {
                        format!("local record `{decl_name}` field `{field_name}` cannot be Unit")
                    })?;
                    let field_id = self.next_field_id()?;
                    record_fields.push(RecordField {
                        id: field_id,
                        identity: Arc::from(field_name),
                        value_type: field_value_type,
                        byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                    });
                    meta.push(LoweredFieldMeta {
                        name: Box::from(field_name),
                        field_index,
                        field_id,
                        field_type,
                    });
                    names.push(Arc::from(format!("{identity_text}::{field_name}")));
                }
                (
                    StorageShape::Record(Arc::from(record_fields)),
                    meta.into_boxed_slice(),
                    Vec::new().into_boxed_slice(),
                    names,
                    Vec::new(),
                    CaseFieldNames::new(),
                )
            }
            ChiNominalKind::Sum => {
                let raw_cases = decl
                    .cases
                    .checked_slice(view.sum_cases)
                    .ok_or_else(|| format!("local sum `{decl_name}` has invalid cases"))?;
                let mut sum_cases = Vec::with_capacity(raw_cases.len());
                let mut meta = Vec::with_capacity(raw_cases.len());
                let mut case_names = Vec::with_capacity(raw_cases.len());
                let mut case_field_names = CaseFieldNames::new();
                for (case_index, sum_case) in raw_cases.iter().enumerate() {
                    let case_name = view
                        .str_text(sum_case.name)
                        .ok_or_else(|| format!("local sum `{decl_name}` case has invalid name"))?;
                    let case_id = self.next_case_id()?;
                    let (case_fields, payload_ext_type) = if let Some(payload_chi_ty) =
                        sum_case.payload_type
                    {
                        let payload_ext = self.lower_chi_type(
                            payload_chi_ty,
                            view,
                            resolved_nominals,
                            environment,
                        )?;
                        let payload_vt = self.value_type(payload_ext).ok_or_else(|| {
                            format!("local sum `{decl_name}::{case_name}` payload cannot be Unit")
                        })?;
                        let field_id = self.next_field_id()?;
                        case_field_names.push_field("payload");
                        (
                            vec![RecordField {
                                id: field_id,
                                identity: Arc::from("payload"),
                                value_type: payload_vt,
                                byte_predicates:
                                    semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                            }],
                            Some(payload_ext),
                        )
                    } else {
                        (Vec::new(), None)
                    };
                    case_field_names.finish_case();
                    sum_cases.push(CaseType {
                        id: case_id,
                        identity: Arc::from(case_name),
                        fields: Arc::from(case_fields),
                    });
                    meta.push(LoweredCaseMeta {
                        name: Box::from(case_name),
                        case_index,
                        payload_type: payload_ext_type,
                    });
                    case_names.push(Arc::from(case_name));
                }
                (
                    StorageShape::Sum(Arc::from(sum_cases)),
                    Vec::new().into_boxed_slice(),
                    meta.into_boxed_slice(),
                    Vec::new(),
                    case_names,
                    case_field_names,
                )
            }
        };

        let record_id = self.records.push(RecordType {
            multiplicity,
            cleanup: None,
            identity: Arc::clone(&identity_text),
            declaration_identity: RecordIdentity::Nominal(Arc::clone(&identity_text)),
            shape,
            requires: Arc::from([]),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Arc::from([]),
        });
        self.record_declarations.push(RecordDeclarationIdentity {
            record_id,
            declaration: identity_text,
            field_names: Arc::from(field_names),
            case_names: Arc::from(case_names),
            case_field_names,
        });
        self.local_nominal_meta[decl_index as usize] = Some(LoweredNominalMeta {
            record_id,
            fields: fields_meta,
            cases: cases_meta,
        });
        Ok(self.intern_kind(LoweredTypeKind::LocalNominal {
            decl_index,
            record_id,
            kind: decl.kind,
            multiplicity: decl.multiplicity,
        }))
    }

    fn lower_host_nominal(
        &mut self,
        host_id: ResolvedHostNominalId,
        environment: &ReceivingEnvironment,
    ) -> Result<ExternalTypeId, String> {
        let host = *environment
            .nominal(host_id)
            .ok_or_else(|| format!("missing resolved host nominal {}", host_id.0))?;
        if let Some((_, existing)) = self.host_nominal_meta.iter().find(|(id, _)| *id == host_id) {
            return Ok(self.intern_kind(LoweredTypeKind::HostNominal {
                host_id,
                record_id: existing.record_id,
                kind: host.kind,
                multiplicity: host.multiplicity,
            }));
        }
        // Mixed source + Chi path: reuse the exact authored host `StructuralTypeId`
        // and its existing field/case identities directly without minting duplicates.
        if let Some(&(_, host_record_id)) = self
            .host_nominal_bindings
            .iter()
            .find(|(bound_id, _)| *bound_id == host_id)
        {
            let existing_shape = self
                .records
                .get(host_record_id)
                .ok_or_else(|| {
                    format!(
                        "bound host nominal {} references missing StructuralTypeId({})",
                        host_id.0,
                        host_record_id.get()
                    )
                })?
                .shape
                .clone();
            let (fields_meta, cases_meta) = match (host.kind, existing_shape) {
                (ChiNominalKind::Record, StorageShape::Record(existing_fields)) => {
                    let raw_fields = environment
                        .nominal_fields(&host)
                        .ok_or_else(|| "host record has invalid fields".to_owned())?;
                    if raw_fields.len() != existing_fields.len() {
                        return Err(format!(
                            "bound host record field count mismatch: environment has {}, host has {}",
                            raw_fields.len(),
                            existing_fields.len()
                        ));
                    }
                    let mut meta = Vec::with_capacity(raw_fields.len());
                    for (field_index, (host_field, existing_field)) in
                        raw_fields.iter().zip(existing_fields.iter()).enumerate()
                    {
                        let field_name = environment
                            .str_text(host_field.name)
                            .ok_or_else(|| "host record field has invalid name".to_owned())?;
                        let field_type =
                            self.lower_host_type(host_field.field_type, environment)?;
                        meta.push(LoweredFieldMeta {
                            name: Box::from(field_name),
                            field_index,
                            field_id: existing_field.id,
                            field_type,
                        });
                    }
                    (meta.into_boxed_slice(), Vec::new().into_boxed_slice())
                }
                (ChiNominalKind::Sum, StorageShape::Sum(existing_cases)) => {
                    let raw_cases = environment
                        .nominal_cases(&host)
                        .ok_or_else(|| "host sum has invalid cases".to_owned())?;
                    if raw_cases.len() != existing_cases.len() {
                        return Err(format!(
                            "bound host sum case count mismatch: environment has {}, host has {}",
                            raw_cases.len(),
                            existing_cases.len()
                        ));
                    }
                    let mut meta = Vec::with_capacity(raw_cases.len());
                    for (case_index, host_case) in raw_cases.iter().enumerate() {
                        let case_name = environment
                            .str_text(host_case.name)
                            .ok_or_else(|| "host sum case has invalid name".to_owned())?;
                        let payload_type = match host_case.payload_type {
                            Some(payload_host_ty) => {
                                Some(self.lower_host_type(payload_host_ty, environment)?)
                            }
                            None => None,
                        };
                        meta.push(LoweredCaseMeta {
                            name: Box::from(case_name),
                            case_index,
                            payload_type,
                        });
                    }
                    (Vec::new().into_boxed_slice(), meta.into_boxed_slice())
                }
                _ => {
                    return Err(format!(
                        "bound host nominal {} kind does not match host storage shape",
                        host_id.0
                    ));
                }
            };
            self.host_nominal_meta.push((
                host_id,
                LoweredNominalMeta {
                    record_id: host_record_id,
                    fields: fields_meta,
                    cases: cases_meta,
                },
            ));
            return Ok(self.intern_kind(LoweredTypeKind::HostNominal {
                host_id,
                record_id: host_record_id,
                kind: host.kind,
                multiplicity: host.multiplicity,
            }));
        }
        let package_name = environment.str_text(host.package_name).unwrap_or("");
        let module_path = environment.str_text(host.module_path).unwrap_or("");
        let decl_name = environment
            .str_text(host.declaration_name)
            .ok_or_else(|| format!("host nominal {} has invalid name", host_id.0))?;
        let identity_text: Arc<str> = if module_path.is_empty() {
            Arc::from(format!("chi::host::{package_name}::{decl_name}"))
        } else {
            Arc::from(format!(
                "chi::host::{package_name}::{module_path}::{decl_name}"
            ))
        };
        let multiplicity = lower_multiplicity(host.multiplicity);

        let (shape, fields_meta, cases_meta, field_names, case_names, case_field_names) = match host
            .kind
        {
            ChiNominalKind::Record => {
                let raw_fields = environment
                    .nominal_fields(&host)
                    .ok_or_else(|| format!("host record `{decl_name}` has invalid fields"))?;
                let mut record_fields = Vec::with_capacity(raw_fields.len());
                let mut meta = Vec::with_capacity(raw_fields.len());
                let mut names = Vec::with_capacity(raw_fields.len());
                for (field_index, field) in raw_fields.iter().enumerate() {
                    let field_name = environment.str_text(field.name).ok_or_else(|| {
                        format!("host record `{decl_name}` field has invalid name")
                    })?;
                    let field_type = self.lower_host_type(field.field_type, environment)?;
                    let field_value_type = self.value_type(field_type).ok_or_else(|| {
                        format!("host record `{decl_name}` field `{field_name}` cannot be Unit")
                    })?;
                    let field_id = self.next_field_id()?;
                    record_fields.push(RecordField {
                        id: field_id,
                        identity: Arc::from(field_name),
                        value_type: field_value_type,
                        byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                    });
                    meta.push(LoweredFieldMeta {
                        name: Box::from(field_name),
                        field_index,
                        field_id,
                        field_type,
                    });
                    names.push(Arc::from(format!("{identity_text}::{field_name}")));
                }
                (
                    StorageShape::Record(Arc::from(record_fields)),
                    meta.into_boxed_slice(),
                    Vec::new().into_boxed_slice(),
                    names,
                    Vec::new(),
                    CaseFieldNames::new(),
                )
            }
            ChiNominalKind::Sum => {
                let raw_cases = environment
                    .nominal_cases(&host)
                    .ok_or_else(|| format!("host sum `{decl_name}` has invalid cases"))?;
                let mut sum_cases = Vec::with_capacity(raw_cases.len());
                let mut meta = Vec::with_capacity(raw_cases.len());
                let mut case_names = Vec::with_capacity(raw_cases.len());
                let mut case_field_names = CaseFieldNames::new();
                for (case_index, sum_case) in raw_cases.iter().enumerate() {
                    let case_name = environment
                        .str_text(sum_case.name)
                        .ok_or_else(|| format!("host sum `{decl_name}` case has invalid name"))?;
                    let case_id = self.next_case_id()?;
                    let (case_fields, payload_ext_type) = if let Some(payload_host_ty) =
                        sum_case.payload_type
                    {
                        let payload_ext = self.lower_host_type(payload_host_ty, environment)?;
                        let payload_vt = self.value_type(payload_ext).ok_or_else(|| {
                            format!("host sum `{decl_name}::{case_name}` payload cannot be Unit")
                        })?;
                        let field_id = self.next_field_id()?;
                        case_field_names.push_field("payload");
                        (
                            vec![RecordField {
                                id: field_id,
                                identity: Arc::from("payload"),
                                value_type: payload_vt,
                                byte_predicates:
                                    semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                            }],
                            Some(payload_ext),
                        )
                    } else {
                        (Vec::new(), None)
                    };
                    case_field_names.finish_case();
                    sum_cases.push(CaseType {
                        id: case_id,
                        identity: Arc::from(case_name),
                        fields: Arc::from(case_fields),
                    });
                    meta.push(LoweredCaseMeta {
                        name: Box::from(case_name),
                        case_index,
                        payload_type: payload_ext_type,
                    });
                    case_names.push(Arc::from(case_name));
                }
                (
                    StorageShape::Sum(Arc::from(sum_cases)),
                    Vec::new().into_boxed_slice(),
                    meta.into_boxed_slice(),
                    Vec::new(),
                    case_names,
                    case_field_names,
                )
            }
        };

        let record_id = self.records.push(RecordType {
            multiplicity,
            cleanup: None,
            identity: Arc::clone(&identity_text),
            declaration_identity: RecordIdentity::Nominal(Arc::clone(&identity_text)),
            shape,
            requires: Arc::from([]),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Arc::from([]),
        });
        self.record_declarations.push(RecordDeclarationIdentity {
            record_id,
            declaration: identity_text,
            field_names: Arc::from(field_names),
            case_names: Arc::from(case_names),
            case_field_names,
        });
        self.host_nominal_meta.push((
            host_id,
            LoweredNominalMeta {
                record_id,
                fields: fields_meta,
                cases: cases_meta,
            },
        ));
        Ok(self.intern_kind(LoweredTypeKind::HostNominal {
            host_id,
            record_id,
            kind: host.kind,
            multiplicity: host.multiplicity,
        }))
    }

    pub(crate) fn nominal_meta(&self, type_id: ExternalTypeId) -> Option<&LoweredNominalMeta> {
        let unwrapped = self.unwrap_ref(type_id);
        match self.kind(unwrapped) {
            LoweredTypeKind::LocalNominal { decl_index, .. } => {
                self.local_nominal_meta.get(decl_index as usize)?.as_ref()
            }
            LoweredTypeKind::HostNominal { host_id, .. } => self
                .host_nominal_meta
                .iter()
                .find(|(id, _)| *id == host_id)
                .map(|(_, meta)| meta),
            LoweredTypeKind::Unit
            | LoweredTypeKind::Scalar { .. }
            | LoweredTypeKind::FixedArray { .. }
            | LoweredTypeKind::Slice { .. }
            | LoweredTypeKind::Reference { .. }
            | LoweredTypeKind::PackedVector { .. } => None,
        }
    }

    pub(crate) fn unwrap_ref(&self, type_id: ExternalTypeId) -> ExternalTypeId {
        match self.kind(type_id) {
            LoweredTypeKind::Reference { target_type, .. } => target_type,
            LoweredTypeKind::Unit
            | LoweredTypeKind::Scalar { .. }
            | LoweredTypeKind::FixedArray { .. }
            | LoweredTypeKind::Slice { .. }
            | LoweredTypeKind::LocalNominal { .. }
            | LoweredTypeKind::HostNominal { .. }
            | LoweredTypeKind::PackedVector { .. } => type_id,
        }
    }

    pub(crate) fn field_meta(
        &self,
        owner_type: ExternalTypeId,
        field_name: &str,
    ) -> Result<&LoweredFieldMeta, String> {
        let meta = self
            .nominal_meta(owner_type)
            .ok_or_else(|| format!("field `{field_name}` accessed on non-nominal type"))?;
        meta.fields
            .iter()
            .find(|field| field.name.as_ref() == field_name)
            .ok_or_else(|| format!("unknown record field `{field_name}`"))
    }

    pub(crate) fn case_meta(
        &self,
        owner_type: ExternalTypeId,
        case_name: &str,
    ) -> Result<&LoweredCaseMeta, String> {
        let meta = self
            .nominal_meta(owner_type)
            .ok_or_else(|| format!("sum case `{case_name}` accessed on non-nominal type"))?;
        meta.cases
            .iter()
            .find(|sum_case| sum_case.name.as_ref() == case_name)
            .ok_or_else(|| format!("unknown sum case `{case_name}`"))
    }

    pub(crate) fn storage_record_for_element(
        &mut self,
        element_type: ExternalTypeId,
    ) -> Result<(StructuralTypeId, Qualification), String> {
        match self.kind(element_type) {
            LoweredTypeKind::Scalar {
                scalar_type,
                qualification,
                ..
            } => Ok((
                self.intern_primitive_scalar_record(scalar_type, qualification),
                qualification,
            )),
            LoweredTypeKind::FixedArray { record_id, .. }
            | LoweredTypeKind::Slice { record_id, .. }
            | LoweredTypeKind::Reference { record_id, .. }
            | LoweredTypeKind::LocalNominal { record_id, .. }
            | LoweredTypeKind::HostNominal { record_id, .. }
            | LoweredTypeKind::PackedVector { record_id, .. } => {
                Ok((record_id, Qualification::NONE))
            }
            LoweredTypeKind::Unit => {
                Err("Unit cannot be used as a storage element type".to_owned())
            }
        }
    }

    pub(crate) fn intern_primitive_scalar_record(
        &mut self,
        scalar_type: ScalarType,
        qualification: Qualification,
    ) -> StructuralTypeId {
        if let Some((_, _, existing)) =
            self.primitive_scalar_records
                .iter()
                .find(|(existing_scalar, existing_qual, _)| {
                    *existing_scalar == scalar_type && *existing_qual == qualification
                })
        {
            return *existing;
        }
        let identity = scalar_home_identity(scalar_type, qualification);
        let id = self.records.push(RecordType::structural(
            identity,
            StructuralMultiplicity::Unrestricted,
            StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            },
        ));
        self.primitive_scalar_records
            .push((scalar_type, qualification, id));
        id
    }

    /// Canonical parameter carrier for a borrowed slice formal parameter.
    /// Matches `source-to-chi`'s `parameter_carrier_type`: for `@mutable [T]`
    /// parameters, the formal's `ValueType` carries the canonical inner `[T]`
    /// view (`access: None`, `Unrestricted`) while `BorrowedReferent::Slice`
    /// carries the mutable loan authority so `is_canonical_view_descriptor()`
    /// holds across block-parameter joins and tail transitions.
    pub(crate) fn slice_parameter_value_type(
        &mut self,
        ext_type: ExternalTypeId,
    ) -> Result<ValueType, String> {
        match self.kind(ext_type) {
            LoweredTypeKind::Slice {
                mutable: true,
                is_byte_slice: true,
                ..
            } => Ok(ValueType::record(self.intern_byte_slice_record(None))),
            LoweredTypeKind::Slice {
                mutable: true,
                is_byte_slice: false,
                element_type,
                ..
            } => {
                let (elem_record, elem_qual) = self.storage_record_for_element(element_type)?;
                let elem_mult = self.multiplicity_of_type(element_type);
                let id =
                    self.intern_element_view_record(elem_record, elem_qual, None, Some(elem_mult));
                Ok(ValueType::record(id))
            }
            LoweredTypeKind::Slice { mutable: false, .. } => self
                .value_type(ext_type)
                .ok_or_else(|| "slice parameter has no structural type".to_owned()),
            LoweredTypeKind::Unit
            | LoweredTypeKind::Scalar { .. }
            | LoweredTypeKind::FixedArray { .. }
            | LoweredTypeKind::Reference { .. }
            | LoweredTypeKind::LocalNominal { .. }
            | LoweredTypeKind::HostNominal { .. }
            | LoweredTypeKind::PackedVector { .. } => {
                Err("slice_parameter_value_type called on non-slice type".to_owned())
            }
        }
    }

    pub(crate) fn intern_byte_slice_record(
        &mut self,
        access: Option<StructuralAccess>,
    ) -> StructuralTypeId {
        if let Some((_, existing)) = self
            .byte_slice_records
            .iter()
            .find(|(existing_access, _)| *existing_access == access)
        {
            return *existing;
        }
        let (identity, multiplicity) = match access {
            Some(StructuralAccess::MutableBorrow) => {
                ("@mutable [u8]", StructuralMultiplicity::Affine)
            }
            Some(
                StructuralAccess::SharedBorrow
                | StructuralAccess::Owned
                | StructuralAccess::WriteOnlyBorrow,
            ) => ("@[u8]", StructuralMultiplicity::Unrestricted),
            None => ("[u8]", StructuralMultiplicity::Unrestricted),
        };
        let id = self.records.push(RecordType::structural(
            Arc::from(identity),
            multiplicity,
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }),
        ));
        self.byte_slice_records.push((access, id));
        id
    }

    fn intern_element_view_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        access: Option<StructuralAccess>,
        canonical_multiplicity: Option<StructuralMultiplicity>,
    ) -> StructuralTypeId {
        let elem_carries_qual = matches!(
            self.records.get(element).map(|row| &row.shape),
            Some(StorageShape::PrimitiveScalar {
                qualification: scalar_qual,
                ..
            }) if *scalar_qual == qualification
        );
        if let Some((_, _, _, existing)) = self.element_view_records.iter().find(
            |(existing_elem, existing_qual, existing_access, _)| {
                *existing_elem == element
                    && (*existing_qual == qualification
                        || (elem_carries_qual && *existing_qual == Qualification::NONE))
                    && *existing_access == access
            },
        ) {
            return *existing;
        }
        let elem_identity = self
            .records
            .get(element)
            .map(|row| row.identity.as_ref())
            .unwrap_or("element");
        let (prefix, multiplicity) = match access {
            Some(StructuralAccess::MutableBorrow) => ("@mutable ", StructuralMultiplicity::Affine),
            Some(
                StructuralAccess::SharedBorrow
                | StructuralAccess::Owned
                | StructuralAccess::WriteOnlyBorrow,
            ) => ("@", StructuralMultiplicity::Unrestricted),
            None => (
                "",
                canonical_multiplicity.unwrap_or(StructuralMultiplicity::Unrestricted),
            ),
        };
        let identity: Arc<str> = Arc::from(format!("{prefix}[{elem_identity}]"));
        let id = self.records.push(RecordType::structural(
            identity,
            multiplicity,
            StorageShape::ElementView {
                element,
                qualification,
                access,
            },
        ));
        self.element_view_records
            .push((element, qualification, access, id));
        id
    }

    fn intern_fixed_array_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        length: u64,
        multiplicity: StructuralMultiplicity,
    ) -> StructuralTypeId {
        let elem_carries_qual = matches!(
            self.records.get(element).map(|row| &row.shape),
            Some(StorageShape::PrimitiveScalar {
                qualification: scalar_qual,
                ..
            }) if *scalar_qual == qualification
        );
        if let Some((_, _, _, existing)) = self.fixed_array_records.iter().find(
            |(existing_elem, existing_qual, existing_len, _)| {
                *existing_elem == element
                    && (*existing_qual == qualification
                        || (elem_carries_qual && *existing_qual == Qualification::NONE))
                    && *existing_len == length
            },
        ) {
            return *existing;
        }
        let elem_identity = self
            .records
            .get(element)
            .map(|row| row.identity.as_ref())
            .unwrap_or("element");
        let identity: Arc<str> = Arc::from(format!("[{elem_identity}; {length}]"));
        let id = self.records.push(RecordType::structural(
            identity,
            multiplicity,
            StorageShape::FixedArray {
                element,
                qualification,
                length: ArrayExtent::Literal(length),
            },
        ));
        self.fixed_array_records
            .push((element, qualification, length, id));
        id
    }

    fn intern_reference_record(
        &mut self,
        referent: StructuralTypeId,
        access: StructuralAccess,
    ) -> StructuralTypeId {
        if let Some((_, _, existing)) =
            self.reference_records
                .iter()
                .find(|(existing_ref, existing_access, _)| {
                    *existing_ref == referent && *existing_access == access
                })
        {
            return *existing;
        }
        let target_identity = self
            .records
            .get(referent)
            .map(|row| row.identity.as_ref())
            .unwrap_or("referent");
        let (prefix, multiplicity) = match access {
            StructuralAccess::MutableBorrow => ("@mutable ", StructuralMultiplicity::Affine),
            StructuralAccess::SharedBorrow
            | StructuralAccess::Owned
            | StructuralAccess::WriteOnlyBorrow => ("@", StructuralMultiplicity::Unrestricted),
        };
        let identity: Arc<str> = Arc::from(format!("{prefix}{target_identity}"));
        let id = self.records.push(RecordType::structural(
            identity,
            multiplicity,
            StorageShape::Reference { referent, access },
        ));
        self.reference_records.push((referent, access, id));
        id
    }

    fn multiplicity_of_type(&self, type_id: ExternalTypeId) -> StructuralMultiplicity {
        match self.kind(type_id) {
            LoweredTypeKind::Unit
            | LoweredTypeKind::Scalar { .. }
            | LoweredTypeKind::PackedVector { .. } => StructuralMultiplicity::Unrestricted,
            LoweredTypeKind::FixedArray { element_type, .. } => {
                self.multiplicity_of_type(element_type)
            }
            LoweredTypeKind::Slice { mutable, .. } | LoweredTypeKind::Reference { mutable, .. } => {
                if mutable {
                    StructuralMultiplicity::Affine
                } else {
                    StructuralMultiplicity::Unrestricted
                }
            }
            LoweredTypeKind::LocalNominal { multiplicity, .. }
            | LoweredTypeKind::HostNominal { multiplicity, .. } => lower_multiplicity(multiplicity),
        }
    }

    fn next_field_id(&mut self) -> Result<StructuralFieldId, String> {
        let id = StructuralFieldId::new(self.next_field_id)
            .ok_or_else(|| "structural field identity overflow".to_owned())?;
        self.next_field_id = self
            .next_field_id
            .checked_add(1)
            .ok_or_else(|| "structural field identity overflow".to_owned())?;
        Ok(id)
    }

    fn next_case_id(&mut self) -> Result<StructuralCaseId, String> {
        let id = StructuralCaseId::new(self.next_case_id)
            .ok_or_else(|| "structural case identity overflow".to_owned())?;
        self.next_case_id = self
            .next_case_id
            .checked_add(1)
            .ok_or_else(|| "structural case identity overflow".to_owned())?;
        Ok(id)
    }
}

pub(crate) fn lower_scalar_type(scalar: ChiScalarType) -> Result<ScalarType, String> {
    let make_int = |sign: IntegerSign, bits: u16| -> ScalarType {
        ScalarType::Integer(IntegerType::new(sign, bits).expect("fixed Chi integer width is valid"))
    };
    match scalar {
        ChiScalarType::Bool8 => Ok(ScalarType::BooleanBits(BooleanWidth::BYTE)),
        ChiScalarType::U8 => Ok(make_int(IntegerSign::Unsigned, 8)),
        ChiScalarType::U16 => Ok(make_int(IntegerSign::Unsigned, 16)),
        ChiScalarType::U32 => Ok(make_int(IntegerSign::Unsigned, 32)),
        ChiScalarType::U64 | ChiScalarType::Usize => Ok(make_int(IntegerSign::Unsigned, 64)),
        ChiScalarType::U128 => Ok(make_int(IntegerSign::Unsigned, 128)),
        ChiScalarType::I8 => Ok(make_int(IntegerSign::Signed, 8)),
        ChiScalarType::I16 => Ok(make_int(IntegerSign::Signed, 16)),
        ChiScalarType::I32 => Ok(make_int(IntegerSign::Signed, 32)),
        ChiScalarType::I64 | ChiScalarType::Isize => Ok(make_int(IntegerSign::Signed, 64)),
        ChiScalarType::I128 => Ok(make_int(IntegerSign::Signed, 128)),
        ChiScalarType::F32 => Ok(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
        ChiScalarType::F64 => Ok(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
        ChiScalarType::F16 => {
            Err("Chi scalar type `f16` is not supported in Terminal Psi yet".to_owned())
        }
    }
}

pub(crate) const fn lower_secrecy(secrecy: ChiSecrecy) -> ScalarSecrecy {
    match secrecy {
        ChiSecrecy::Public => ScalarSecrecy::Public,
        ChiSecrecy::Secret => ScalarSecrecy::Secret,
    }
}

pub(crate) fn lower_overflow_policy(
    policy: ChiOverflowPolicy,
    scalar: ChiScalarType,
) -> Result<Option<Policy>, String> {
    match policy {
        ChiOverflowPolicy::Exact => Ok(None),
        ChiOverflowPolicy::Wrapping => {
            if !scalar.is_integer() {
                return Err("Wrapping overflow policy is valid only on integer scalars".to_owned());
            }
            Ok(Some(Policy::Wrapping))
        }
        ChiOverflowPolicy::Saturating => {
            if !scalar.is_integer() {
                return Err(
                    "Saturating overflow policy is valid only on integer scalars".to_owned(),
                );
            }
            Ok(Some(Policy::Saturating))
        }
    }
}

#[allow(dead_code)]
pub(crate) fn lower_qualification(
    secrecy: ChiSecrecy,
    policy: ChiOverflowPolicy,
    scalar: ChiScalarType,
) -> Result<Qualification, String> {
    let lowered_policy = lower_overflow_policy(policy, scalar)?;
    Ok(Qualification {
        secrecy: lower_secrecy(secrecy),
        policy: lowered_policy,
        domains: DomainSet::EMPTY,
    })
}

pub(crate) const fn lower_multiplicity(multiplicity: ChiMultiplicity) -> StructuralMultiplicity {
    match multiplicity {
        ChiMultiplicity::Copy => StructuralMultiplicity::Unrestricted,
        ChiMultiplicity::Linear => StructuralMultiplicity::Linear,
    }
}

pub(crate) fn scalar_home_identity(
    scalar_type: ScalarType,
    qualification: Qualification,
) -> Arc<str> {
    let base = crate::handoff::format_scalar_carrier_name(scalar_type);
    let mut name = String::new();
    if qualification.secrecy.is_secret() {
        name.push_str("Secret<");
    }
    name.push_str(&base);
    if let Some(policy) = qualification.policy {
        match policy {
            Policy::Wrapping => name.push_str(" in Wrapping"),
            Policy::Saturating => name.push_str(" in Saturating"),
            Policy::Trapping => name.push_str(" in Trapping"),
        }
    }
    if qualification.secrecy.is_secret() {
        name.push('>');
    }
    Arc::from(name)
}

pub(crate) fn u64_integer_type() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid")
}

pub(crate) fn u64_scalar_type() -> ScalarType {
    ScalarType::Integer(u64_integer_type())
}
