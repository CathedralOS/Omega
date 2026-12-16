//! Placed access views: joins an evaluated `LayoutStorage<Schema, Layout>` with an
//! evaluated `AccessPolicy` domain into an `AccessView` record, its per-field
//! `Accessor` leaf types and boundary operations, and publishes `TerminalAccessViewPlan`
//! and `TerminalAccessViewInput` onto `TerminalModule`.

use access_admission::{AccessFields, ValidatedPlacement, validate_placement};
use access_vocabulary::{
    AccessExposure, AccessPermissions, ExternalRead, FieldAccess, ObservationDemand,
    ObservationModel, StablePermissions,
};
use language_core::ReferenceAccess;
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, BoundaryCompletion, BoundaryMachineId,
    BoundaryRequirementKind, MachineId, StructuralFieldId, StructuralTypeId,
};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{
    ArrayExtent, StructuralAccess, StructuralMultiplicity, StructuralRecordStorage,
    StructuralTypeShape, TerminalAccessFieldPlan, TerminalAccessViewInput, TerminalAccessViewPlan,
    TerminalAccessor, TerminalAccessorKind, TerminalCallableTermination, TerminalModule,
};

use super::{Program, refuse_at};
use crate::body::{
    Borrowed, BorrowedReferent, CallTarget, Ceiling, CrashCeiling, DomainInstance, Expression,
    ExpressionKind, OperationalCeilings, Qualification, RecordField, RecordType, Regions,
    Signature, StorageShape, Termination, ValueType,
};
use crate::declare::boundaries::{BoundarySource, GeneratedAccessorBoundary};
use crate::publication::identity as foreign;
use crate::{SourceOrigin, Unserved, refuse};

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessViewField {
    pub access_slot: u32,
    pub schema_field_symbol: SymbolHandle,
    pub schema_field_identity: String,
    pub view_field_id: StructuralFieldId,
    pub view_field_identity: String,
    pub accessor: StructuralTypeId,
    pub accessor_leaf: StructuralTypeId,
    pub byte_offset: u64,
    pub leaf_byte_size: u64,
    pub operations: Vec<TerminalAccessor>,
}

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessView {
    pub carrier: StructuralTypeId,
    pub schema: StructuralTypeId,
    pub layout_record: StructuralTypeId,
    pub domain: DomainInstance,
    pub policy_identity: String,
    pub policy_plan_machine_identity: String,
    pub schema_identity: String,
    pub view_identity: String,
    pub placement: ValidatedPlacement,
    pub image_fields: Vec<StructuralFieldId>,
    pub fields: Vec<ReadAccessViewField>,
}

#[derive(Debug, Clone)]
pub(crate) enum ReadAccessLifecycleTarget {
    Resident {
        view_index: usize,
        extent_carrier: StructuralTypeId,
    },
    Run {
        schema: StructuralTypeId,
        schema_identity: String,
        policy_identity: String,
        policy_plan_machine_identity: String,
    },
}

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessLifecycle {
    pub boundary: BoundaryMachineId,
    pub operation: terminal_psi::TerminalAccessLifecycleOperation,
    pub target: ReadAccessLifecycleTarget,
    pub profile_carrier: StructuralTypeId,
    pub role_identities: Vec<crate::source_state::type_identity::NormalizedTypeIdentity>,
}

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessAccessor {
    pub accessor_leaf: StructuralTypeId,
    pub view_index: usize,
    pub field_index: usize,
    pub value: ValueType,
}

impl Program<'_> {
    /// Returns placed access view metadata when `record` is an `AccessView` record.
    pub(crate) fn access_view_for_carrier(
        &self,
        record: StructuralTypeId,
    ) -> Option<&ReadAccessView> {
        self.access_views.iter().find(|view| view.carrier == record)
    }

    /// Returns the accessor-leaf metadata when `value_type` is an `Accessor` leaf record.
    pub(super) fn accessor_leaf_info(&self, value_type: ValueType) -> Option<&ReadAccessAccessor> {
        let ValueType::Record(record, _, _) = value_type else {
            return None;
        };
        self.access_view_accessors
            .iter()
            .find(|entry| entry.accessor_leaf == record)
    }

    pub(super) fn is_generated_accessor_boundary(&self, boundary: BoundaryMachineId) -> bool {
        self.access_views
            .iter()
            .flat_map(|view| &view.fields)
            .flat_map(|field| &field.operations)
            .any(|op| op.boundary == boundary)
    }

    /// Returns `true` if `record` is an `AccessView`, an `Accessor` leaf, or a
    /// fixed array of `Accessor` leaves.
    pub(super) fn is_access_projection_record(&self, mut record: StructuralTypeId) -> bool {
        if self.access_views.is_empty() && self.access_view_accessors.is_empty() {
            return false;
        }
        if self.access_view_for_carrier(record).is_some() {
            return true;
        }
        if self.access_view_accessors.is_empty() {
            return false;
        }
        let mut depth = 0usize;
        while depth < 16 {
            depth += 1;
            if self
                .access_view_accessors
                .iter()
                .any(|entry| entry.accessor_leaf == record)
            {
                return true;
            }
            match self.records.get(record).map(|row| &row.shape) {
                Some(StorageShape::FixedArray { element, .. }) => record = *element,
                _ => return false,
            }
        }
        false
    }

    /// Returns `true` when `accessor_record` is a fixed-array wrapper around an
    /// `Accessor` leaf whose dimensions and leaf scalar type match `declared`.
    pub(super) fn accessor_array_matches_declared(
        &self,
        mut accessor_record: StructuralTypeId,
        declared: ValueType,
    ) -> bool {
        if self.access_view_accessors.is_empty() {
            return false;
        }
        let ValueType::Record(mut declared_record, _, _) = declared else {
            return false;
        };
        for _ in 0..16 {
            let (
                Some(StorageShape::FixedArray {
                    element: acc_elem,
                    length: acc_len,
                    ..
                }),
                Some(StorageShape::FixedArray {
                    element: decl_elem,
                    length: decl_len,
                    ..
                }),
            ) = (
                self.records.get(accessor_record).map(|row| &row.shape),
                self.records.get(declared_record).map(|row| &row.shape),
            )
            else {
                return false;
            };
            if acc_len != decl_len {
                return false;
            }
            if let Some(accessor) = self
                .access_view_accessors
                .iter()
                .find(|entry| entry.accessor_leaf == *acc_elem)
            {
                return match accessor.value {
                    ValueType::Scalar(scalar, _) => matches!(
                        self.records.get(*decl_elem).map(|row| &row.shape),
                        Some(StorageShape::PrimitiveScalar { scalar_type, .. }) if *scalar_type == scalar
                    ),
                    ValueType::Record(record, _, _) => record == *decl_elem,
                    ValueType::Rigid(_) => false,
                };
            }
            accessor_record = *acc_elem;
            declared_record = *decl_elem;
        }
        false
    }

    /// Returns `value_type`'s domains, including any domain absorbed into an
    /// `AccessView` (owned or borrowed by reference).
    pub(super) fn effective_qualification(&self, value_type: ValueType) -> Qualification {
        let mut qualification = value_type.qualification();
        if self.access_views.is_empty() {
            return qualification;
        }
        if let ValueType::Record(record, _, _) = value_type {
            let view_carrier = match self.records.get(record).map(|row| &row.shape) {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => record,
            };
            if let Some(view) = self.access_view_for_carrier(view_carrier)
                && !qualification.domains.contains(view.domain)
                && let Some(updated) = qualification.domains.with(view.domain)
            {
                qualification.domains = updated;
            }
        }
        qualification
    }

    /// Returns the `(base, length)` field IDs of an `Extent` record.
    pub(super) fn extent_geometry_fields(
        &self,
        id: MachineId,
        extent: StructuralTypeId,
    ) -> Checked<(StructuralFieldId, StructuralFieldId)> {
        let row = self.data_type(id, extent)?;
        let StorageShape::Record(fields) = &row.shape else {
            return Err(foreign(id, "resident extent carrier is not a record"));
        };
        let base = fields
            .iter()
            .find(|field| field.identity == "base")
            .map(|field| field.id);
        let length = fields
            .iter()
            .find(|field| field.identity == "length")
            .map(|field| field.id);
        match (base, length) {
            (Some(base), Some(length)) => Ok((base, length)),
            _ => Err(foreign(
                id,
                "resident extent carrier lost its base/length fields",
            )),
        }
    }

    /// Materializes or reuses an `AccessView` record when `carrier` is a
    /// `LayoutStorage<Schema, Layout>` qualified by an observation-backed `AccessPolicy`.
    pub(super) fn try_placed_access_view(
        &mut self,
        id: MachineId,
        carrier: ValueType,
        qualification: Qualification,
        regions: Regions,
    ) -> Checked<Option<ValueType>> {
        if qualification.domains.is_empty() {
            return Ok(None);
        }
        let ValueType::Record(layout_record, _, _) = carrier else {
            return Ok(None);
        };
        let Some(storage) = self
            .record_sources
            .get(layout_record)
            .and_then(|source| source.application.as_ref())
            .and_then(|application| self.typed.layout_storage_arguments(application.reference))
        else {
            return Ok(None);
        };
        let mut policy_domain = None;
        for domain in qualification.domains.members() {
            let definition = self.domain_theory(id, domain)?;
            let Some(policy) = &definition.access_policy else {
                continue;
            };
            if let crate::source_state::domain::AccessPlanJudgment::Checked(checked) = &policy.plan
                && checked.normalized.requires_observation_backing()
            {
                if policy_domain.is_some() {
                    return Err(refuse_at(
                        id,
                        Unserved::Type(
                            "placed access view combines multiple observation-backed access policies",
                        ),
                    ));
                }
                policy_domain = Some(domain);
            }
        }
        let Some(domain) = policy_domain else {
            return Ok(None);
        };

        // Remaining qualifications after absorbing the access-policy domain.
        let mut remaining_domains = crate::body::DomainSet::EMPTY;
        for other in qualification.domains.members() {
            if other != domain {
                remaining_domains = remaining_domains
                    .with(other)
                    .ok_or_else(|| foreign(id, "placed access view domain overflow"))?;
            }
        }
        let remaining = Qualification {
            policy: qualification.policy,
            domains: remaining_domains,
        };

        if let Some(existing) = self
            .access_views
            .iter()
            .find(|view| view.layout_record == layout_record && view.domain == domain)
        {
            return Ok(Some(ValueType::Record(
                existing.carrier,
                remaining,
                regions,
            )));
        }

        let carrier_id = self.build_placed_access_view(id, layout_record, storage, domain)?;
        Ok(Some(ValueType::Record(carrier_id, remaining, regions)))
    }

    fn build_placed_access_view(
        &mut self,
        id: MachineId,
        layout_record: StructuralTypeId,
        storage: crate::source_state::layout_storage::LayoutStorageArguments,
        domain: DomainInstance,
    ) -> Checked<StructuralTypeId> {
        let typed = self.typed;

        // 1. Locate the evaluated FixedLayout geometry for this LayoutStorage<Schema, Layout>.
        let (_, plan_laid) = self.layout_plan(storage.application).ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Type("placed access view needs an evaluated FixedLayout plan"),
            )
        })?;
        let geometry = plan_laid
            .geometry_for_target(typed, None)
            .or_else(|| {
                let mut all = plan_laid.geometries(typed);
                let first = all.next()?;
                if all.all(|other| other.validated_layout == first.validated_layout) {
                    Some(first)
                } else {
                    None
                }
            })
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Type("placed access view needs target-resolved FixedLayout geometry"),
                )
            })?
            .clone();
        let selected_schemas: Vec<_> = match &plan_laid.realizations {
            crate::source_state::PlanLaidRealizations::Invariant(_) => {
                vec![plan_laid.schema_argument]
            }
            crate::source_state::PlanLaidRealizations::TargetInputs(span) => typed
                .plan_laid_target_layouts
                .span_or_empty(*span)
                .iter()
                .map(|member| member.schema_argument)
                .collect(),
        };
        let schema_geometry = |symbol| {
            let mut sizes = selected_schemas.iter().map(|schema| {
                let row = typed
                    .plan_laid_schema_fields
                    .span(schema.as_ref()?.fields)?
                    .iter()
                    .find(|row| row.schema_field == symbol)?;
                Some((row.byte_size, row.byte_alignment))
            });
            let first = sizes.next()??;
            sizes
                .all(|geometry| geometry == Some(first))
                .then_some(first)
        };
        let layout_report = geometry
            .validated_layout
            .record()
            .map_err(|detail| foreign(id, detail))?
            .clone();
        let layout_size = layout_report
            .size
            .ok_or_else(|| foreign(id, "placed access view layout has no fixed byte size"))?;
        let layout_align = layout_report.align;

        // 2. Resolve the semantic schema record.
        let schema_value = self.value_type(id, storage.semantic_type)?;
        let ValueType::Record(schema_record, _, _) = schema_value else {
            return Err(foreign(id, "placed access view schema is not a record"));
        };
        let schema_fields_info: Vec<(StructuralFieldId, String, ValueType, SymbolHandle)> = {
            let schema_row = self.data_type(id, schema_record)?;
            let schema_source = terminal_check_tables::row(
                &self.record_sources,
                schema_record,
                id,
                Construct::Machine,
            )?;
            let StorageShape::Record(fields) = &schema_row.shape else {
                return Err(foreign(id, "placed access view schema is not a record"));
            };
            fields
                .iter()
                .zip(&schema_source.fields)
                .map(|(field, symbol)| {
                    (field.id, field.identity.clone(), field.value_type, *symbol)
                })
                .collect()
        };
        let schema_identity = self.data_type(id, schema_record)?.identity.clone();

        // 3. Read the domain's evaluated CheckedDomainAccessPlan.
        let definition = self.domain_theory(id, domain)?.clone();
        let Some(policy) = &definition.access_policy else {
            return Err(foreign(id, "placed access view lost its access policy"));
        };
        let crate::source_state::domain::AccessPlanJudgment::Checked(checked) = &policy.plan else {
            return Err(foreign(id, "placed access view policy is not evaluated"));
        };
        let checked = checked.clone();

        // 4. Compute canonical identities for policy, plan machine, and view.
        let sources = match self.shared.exact_toolchain_sources(typed) {
            Ok(sources) => sources.to_vec(),
            Err(_) => Vec::new(),
        };
        let mut temp_identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let domain_id_idx =
            crate::qualifications::domain_identity(typed, &sources, domain, &mut temp_identities)
                .map_err(|detail| foreign(id, detail))?;
        let domain_id_text = temp_identities
            .text(domain_id_idx)
            .ok_or_else(|| foreign(id, "placed access view domain lost its identity"))?
            .to_owned();
        let layout_policy_text = storage
            .native_policy_identity(typed)
            .map_err(|_| foreign(id, "placed access view layout lost its policy identity"))?;
        let policy_identity = format!("{domain_id_text}@{layout_policy_text}");
        let policy_plan_machine_identity = typed
            .normalized_hermetic_symbol_identity(checked.plan_machine)
            .unwrap_or_else(|_| typed.symbols.display_path(checked.plan_machine, "::"));
        let view_identity =
            terminal_psi::canonical_access_view_identity(&policy_identity, &schema_identity);

        // 5. Join CheckedDomainAccessPlan observations with LayoutPlanReport into ValidatedPlacement.
        let governed_fields = checked
            .normalized
            .schema
            .governed_fields()
            .map_err(|_| foreign(id, "placed access view schema lost its governed fields"))?;

        let mut access_fields = AccessFields::inaccessible(&layout_report)
            .map_err(|_| foreign(id, "placed access view could not initialize access slots"))?;

        // Group observations by governed field name/member_identity.
        for (region_node, demand) in &checked.normalized.observations {
            let Some((field_name, field_number)) = governed_fields
                .iter()
                .find(|(handle, _)| handle == region_node)
                .map(|(_, field)| (field.name.as_str(), field.stable_number))
            else {
                return Err(foreign(
                    id,
                    "placed access view observation names an absent schema field",
                ));
            };
            let canonical_member =
                field_number.map_or_else(|| field_name.to_owned(), |number| format!("#{number}"));
            let slot_index = access_fields
                .entries()
                .iter()
                .position(|entry| {
                    layout_report.entries.iter().any(|layout_entry| {
                        layout_entry.field == entry.field()
                            && (layout_entry.field == field_name
                                || (field_number.is_some()
                                    && layout_entry.member_identity == field_number))
                    })
                })
                .ok_or_else(|| {
                    foreign(
                        id,
                        "placed access view observation field is absent from layout",
                    )
                })?;
            let key = access_fields
                .key_at(slot_index)
                .ok_or_else(|| foreign(id, "placed access view lost its access key"))?;
            let Some((_, _, schema_field_type, field_symbol)) = schema_fields_info
                .iter()
                .find(|(_, ident, _, _)| ident == &canonical_member || ident == field_name)
            else {
                return Err(foreign(
                    id,
                    "placed access view observation field is absent from semantic record",
                ));
            };
            let field_access = match demand {
                None => FieldAccess::Inaccessible,
                Some((observation, exposure)) => self.build_field_access(
                    id,
                    *schema_field_type,
                    schema_geometry(*field_symbol),
                    *observation,
                    *exposure,
                )?,
            };
            access_fields
                .set(key, field_access)
                .map_err(|_| foreign(id, "placed access view rejected field access entry"))?;
        }

        let placement = validate_placement(
            layout_report,
            access_fields,
            checked.normalized.reach.clone(),
        )
        .map_err(|diagnostic| {
            crate::reject(
                id,
                SourceOrigin::of(policy.source_span),
                format!("invalid placed access policy: {}", diagnostic.0),
            )
        })?;

        // 6. Create Accessor leaves, array wrappers, boundaries, and AccessView fields.
        let view_index = self.access_views.len();
        let mut view_record_fields = Vec::new();
        let mut view_field_symbols = Vec::new();
        let mut read_fields = Vec::new();

        for entry in placement.access().plan().entries() {
            if matches!(entry.access(), FieldAccess::Inaccessible) {
                continue;
            }
            let access_slot = entry.key().slot();
            let layout_entry = placement
                .layout()
                .entries
                .iter()
                .find(|row| row.field == entry.field())
                .ok_or_else(|| foreign(id, "placed access view lost its layout entry"))?;
            let canonical_member = layout_entry.member_identity.map_or_else(
                || layout_entry.field.clone(),
                |identity| format!("#{identity}"),
            );
            let Some((_, schema_field_identity, schema_field_type, schema_field_symbol)) =
                schema_fields_info
                    .iter()
                    .find(|(_, ident, _, _)| ident == &canonical_member)
                    .cloned()
            else {
                return Err(foreign(
                    id,
                    "placed access view could not match canonical schema field",
                ));
            };

            let (leaf_value, array_dimensions) =
                self.unwrap_access_field_shape(id, schema_field_type)?;
            let descriptor = placement.access().field_descriptor(entry.key());
            let region = placement.access().field_region(entry.key());
            let leaf_byte_size = if let Some(region) = region {
                let elements = array_dimensions
                    .iter()
                    .try_fold(1u64, |count, dim| count.checked_mul(*dim))
                    .ok_or_else(|| foreign(id, "placed accessor element count overflows"))?;
                region.byte_length() / elements
            } else {
                descriptor.map_or(0, |d| d.effect_footprint().length_bytes())
            };
            let byte_offset = descriptor
                .map(|d| d.container_byte_offset())
                .or_else(|| region.map(|r| r.byte_offset()))
                .ok_or_else(|| foreign(id, "placed access view field has no byte offset"))?;

            // Push Accessor leaf record FIRST (so FixedArray wrappers refer to earlier IDs).
            let accessor_leaf_identity = format!("{view_identity}::accessor::{canonical_member}");
            let accessor_leaf = self.push_record_row(
                RecordType {
                    multiplicity: StructuralMultiplicity::Affine,
                    cleanup: None,
                    identity: accessor_leaf_identity.clone(),
                    shape: StorageShape::Record(Vec::new()),
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                },
                super::places::RecordSource {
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

            // Wrap in FixedArray dimensions from innermost to outermost so field.accessor
            // mirrors schema_field's exact array shape.
            let mut field_accessor = accessor_leaf;
            for (dim_index, &length) in array_dimensions.iter().rev().enumerate() {
                let array_identity = format!("{accessor_leaf_identity}::dim{dim_index}[{length}]");
                field_accessor = self.push_record_row(
                    RecordType {
                        multiplicity: StructuralMultiplicity::Affine,
                        cleanup: None,
                        identity: array_identity,
                        shape: StorageShape::FixedArray {
                            element: field_accessor,
                            qualification: Qualification::NONE,
                            length: ArrayExtent::Literal(length),
                        },
                        requires: Vec::new(),
                        authored_layout: None,
                        has_erased_lifetimes: false,
                        erased: Vec::new(),
                    },
                    super::places::RecordSource {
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
            }

            // Repeatable reads require a copyable resident value.
            let copyable = match leaf_value {
                ValueType::Record(record, _, _) => {
                    self.data_type(id, record)?.multiplicity == StructuralMultiplicity::Unrestricted
                }
                _ => true,
            };
            let mut operations = Vec::new();
            for op_name in entry.access().operation_names() {
                let kind = match op_name {
                    "read" if copyable => TerminalAccessorKind::Read,
                    "take" => TerminalAccessorKind::Take,
                    "write" => TerminalAccessorKind::Write,
                    "swap" => TerminalAccessorKind::Swap,
                    _ => continue,
                };
                let boundary = self.register_accessor_boundary(
                    &view_identity,
                    &canonical_member,
                    accessor_leaf,
                    leaf_value,
                    kind,
                );
                operations.push(TerminalAccessor { kind, boundary });
            }

            let view_field_id = self.mint_access_field_id(id)?;
            let field_index = read_fields.len();
            view_record_fields.push(RecordField {
                id: view_field_id,
                identity: schema_field_identity.clone(),
                value_type: ValueType::record(field_accessor),
                byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
            });
            view_field_symbols.push(schema_field_symbol);
            read_fields.push(ReadAccessViewField {
                access_slot,
                schema_field_symbol,
                schema_field_identity: schema_field_identity.clone(),
                view_field_id,
                view_field_identity: schema_field_identity,
                accessor: field_accessor,
                accessor_leaf,
                byte_offset,
                leaf_byte_size,
                operations,
            });
            self.access_view_accessors.push(ReadAccessAccessor {
                accessor_leaf,
                view_index,
                field_index,
                value: leaf_value,
            });
        }

        // Push the AccessView record last (after all Accessor fields).
        let _ = (layout_size, layout_align);
        let carrier = self.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Affine,
                cleanup: None,
                identity: view_identity.clone(),
                shape: StorageShape::Record(view_record_fields),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            super::places::RecordSource {
                constant_input_owner: None,
                declaration: SymbolHandle::invalid(),
                cleanup: None,
                application: None,
                region_owner: SymbolHandle::invalid(),
                fields: view_field_symbols,
                cases: Vec::new(),
                erased: Vec::new(),
            },
        );

        let mut image_fields = Vec::with_capacity(placement.access().plan().entries().len());
        for entry in placement.access().plan().entries() {
            let entry_name = entry.field();
            let member_id = placement
                .layout()
                .entries
                .iter()
                .find(|layout_entry| layout_entry.field == entry_name)
                .and_then(|layout_entry| layout_entry.member_identity);
            let canonical_member = member_id.map(|number| format!("#{number}"));
            let (field_id, _, _, _) = schema_fields_info
                .iter()
                .find(|(_, ident, _, _)| {
                    ident == entry_name
                        || canonical_member
                            .as_ref()
                            .is_some_and(|member| ident == member)
                })
                .ok_or_else(|| {
                    foreign(
                        id,
                        "placed access view layout slot is absent from semantic record",
                    )
                })?;
            image_fields.push(*field_id);
        }

        self.access_views.push(ReadAccessView {
            carrier,
            schema: schema_record,
            layout_record,
            domain,
            policy_identity,
            policy_plan_machine_identity,
            schema_identity,
            view_identity,
            placement,
            image_fields,
            fields: read_fields,
        });

        Ok(carrier)
    }

    fn mint_access_field_id(&mut self, id: MachineId) -> Checked<StructuralFieldId> {
        let next = self
            .fields_minted
            .checked_add(1)
            .and_then(StructuralFieldId::new)
            .ok_or_else(|| foreign(id, "structural field id overflow"))?;
        self.fields_minted += 1;
        Ok(next)
    }

    fn unwrap_access_field_shape(
        &self,
        id: MachineId,
        mut value_type: ValueType,
    ) -> Checked<(ValueType, Vec<u64>)> {
        let mut dimensions = Vec::new();
        loop {
            match value_type {
                ValueType::Scalar(..) => return Ok((value_type, dimensions)),
                ValueType::Record(record, _, _) => match &self.data_type(id, record)?.shape {
                    StorageShape::PrimitiveScalar { scalar_type, .. } => {
                        return Ok((
                            ValueType::Scalar(*scalar_type, Qualification::NONE),
                            dimensions,
                        ));
                    }
                    StorageShape::FixedArray {
                        element,
                        qualification,
                        length: ArrayExtent::Literal(length),
                    } if *length != 0 => {
                        dimensions.push(*length);
                        value_type = self.storage_value_type(id, *element, *qualification)?;
                    }
                    StorageShape::Record(_) | StorageShape::Sum(_) => {
                        return Ok((value_type, dimensions));
                    }
                    _ => {
                        return Err(refuse_at(
                            id,
                            Unserved::Type("placed field requires fixed resident storage"),
                        ));
                    }
                },
                ValueType::Rigid(_) => {
                    return Err(refuse_at(
                        id,
                        Unserved::Type("placed access field has a rigid type parameter"),
                    ));
                }
            }
        }
    }

    fn build_field_access(
        &self,
        id: MachineId,
        schema_field_type: ValueType,
        field_geometry: Option<(u64, u64)>,
        observation: ObservationDemand,
        exposure: AccessExposure,
    ) -> Checked<FieldAccess> {
        let (leaf, dimensions) = self.unwrap_access_field_shape(id, schema_field_type)?;
        let scalar_bytes = match leaf {
            ValueType::Scalar(scalar, _) => {
                let bytes = match terminal_semantics::reference_storage_byte_width(scalar) {
                    Some(width) => u64::from(width),
                    None => {
                        let (size, _) = field_geometry.ok_or_else(|| {
                            foreign(id, "placed accessor scalar has no fixed width")
                        })?;
                        let count = dimensions
                            .iter()
                            .try_fold(1u64, |acc, dim| acc.checked_mul(*dim))
                            .ok_or_else(|| {
                                foreign(id, "placed access array byte length overflows")
                            })?;
                        if count == 0 || size == 0 || size % count != 0 {
                            return Err(foreign(id, "placed accessor scalar has no fixed width"));
                        }
                        size / count
                    }
                };
                Some(bytes)
            }
            _ => None,
        };
        if let Some(bytes) = scalar_bytes
            && dimensions.is_empty()
        {
            let transfer_width_bits = (bytes * 8) as u16;
            match observation {
                ObservationDemand::Stable {
                    read,
                    take,
                    write,
                    swap,
                } => Ok(FieldAccess::Stable {
                    transfer_width_bits,
                    operations: StablePermissions {
                        read,
                        take,
                        write,
                        swap,
                    },
                    exposure,
                }),
                ObservationDemand::External { read, write } => Ok(FieldAccess::External {
                    transfer_width_bits,
                    read,
                    write,
                    exposure,
                }),
                ObservationDemand::Atomic(operations) => Ok(FieldAccess::Atomic {
                    transfer_width_bits,
                    operations,
                    exposure,
                }),
            }
        } else {
            let (byte_length, byte_alignment, transfer_bytes) = if let Some(bytes) = scalar_bytes {
                let length = dimensions
                    .iter()
                    .try_fold(bytes, |length, dim| length.checked_mul(*dim))
                    .ok_or_else(|| foreign(id, "placed access array byte length overflows"))?;
                (length, bytes, bytes)
            } else {
                if !matches!(observation, ObservationDemand::Stable { .. }) {
                    return Err(refuse_at(
                        id,
                        Unserved::Type("placed structural value requires stable storage"),
                    ));
                }
                let (size, align) = field_geometry.ok_or_else(|| {
                    foreign(
                        id,
                        "placed structural field needs its fixed schema geometry",
                    )
                })?;
                (size, align, align.min(8))
            };
            let transfer_width_bits = (transfer_bytes * 8) as u16;
            let (model, permissions) = match observation {
                ObservationDemand::Stable {
                    read,
                    take,
                    write,
                    swap,
                } => (
                    ObservationModel::Stable,
                    AccessPermissions {
                        read,
                        take,
                        write,
                        swap,
                        atomic: Default::default(),
                    },
                ),
                ObservationDemand::External { read, write } => (
                    ObservationModel::External,
                    AccessPermissions {
                        read: read == ExternalRead::Read,
                        take: read == ExternalRead::Take,
                        swap: false,
                        write,
                        atomic: Default::default(),
                    },
                ),
                ObservationDemand::Atomic(_) => {
                    return Err(refuse_at(
                        id,
                        Unserved::Type("placed atomic region observation is not supported yet"),
                    ));
                }
            };
            Ok(FieldAccess::Region {
                byte_length,
                byte_alignment,
                transfer_width_bits,
                observation: model,
                permissions,
                exposure,
            })
        }
    }

    fn register_accessor_boundary(
        &mut self,
        view_identity: &str,
        canonical_member: &str,
        accessor_leaf: StructuralTypeId,
        leaf_value: ValueType,
        kind: TerminalAccessorKind,
    ) -> BoundaryMachineId {
        let op_name = match kind {
            TerminalAccessorKind::Read => "read",
            TerminalAccessorKind::Take => "take",
            TerminalAccessorKind::Write => "write",
            TerminalAccessorKind::Swap => "swap",
        };
        let access = match kind {
            TerminalAccessorKind::Read => ReferenceAccess::Shared,
            TerminalAccessorKind::Take
            | TerminalAccessorKind::Write
            | TerminalAccessorKind::Swap => ReferenceAccess::Mutable,
        };
        let has_value_arg = matches!(
            kind,
            TerminalAccessorKind::Write | TerminalAccessorKind::Swap
        );
        let mut parameters = Vec::with_capacity(if has_value_arg { 2 } else { 1 });
        parameters.push(ValueType::record(accessor_leaf));
        if has_value_arg {
            parameters.push(leaf_value);
        }
        let result = (kind != TerminalAccessorKind::Write).then_some(leaf_value);
        let signature = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters,
            erased: Vec::new(),
            borrowed: vec![Borrowed {
                proof_fields: Vec::new(),
                position: 0,
                access,
                referent: BorrowedReferent::Value,
                regions: Regions::NONE,
                home: None,
            }],
            result,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            crashes: CrashCeiling::DeclaredNone,
            reaches: Ceiling::Authored(Vec::new()),
            invokes: Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        let owner_identity = format!("{view_identity}::{canonical_member}");
        let identity = format!("{owner_identity}::{op_name}");
        self.boundaries.rows.push(BoundarySource {
            source: SymbolHandle::invalid(),
            kind: BoundaryRequirementKind::Machine,
            owner: SymbolHandle::invalid(),
            signature,
            envelope: crate::publication::reach::SourceEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
            completion: BoundaryCompletion::NormalReturn,
            owning_service: None,
            declaration: crate::declare::BoundaryDeclarationSource::empty(),
            accessor: Some(GeneratedAccessorBoundary {
                identity,
                owner_identity,
            }),
            names: crate::MachineNames::default(),
        })
    }

    /// Check caller read/write rules from the domain's evaluated `AccessPolicy`, if any.
    fn check_access_view_caller(
        &self,
        id: MachineId,
        view_index: usize,
        field_index: usize,
        is_write: bool,
        source: SourceOrigin,
    ) -> Checked<()> {
        let view = &self.access_views[view_index];
        let field = &view.fields[field_index];
        let definition = self.domain_theory(id, view.domain)?;
        let Some(policy) = &definition.access_policy else {
            return Ok(());
        };
        let crate::source_state::domain::AccessPlanJudgment::Checked(checked) = &policy.plan else {
            return Ok(());
        };
        let rules = if is_write {
            &checked.normalized.writers
        } else {
            &checked.normalized.readers
        };
        if rules.is_empty() {
            return Ok(());
        }
        let governed_fields = checked
            .normalized
            .schema
            .governed_fields()
            .map_err(|_| foreign(id, "access policy lost governed fields"))?;
        let field_node = governed_fields.iter().find_map(|(node, candidate)| {
            let matches = match candidate.stable_number {
                Some(n) => {
                    field
                        .schema_field_identity
                        .strip_prefix('#')
                        .filter(|rest| {
                            rest.as_bytes().first().is_some_and(|b| {
                                b.is_ascii_digit() && (*b != b'0' || rest.len() == 1)
                            })
                        })
                        .and_then(|rest| rest.parse::<u64>().ok())
                        == Some(n)
                }
                None => candidate.name == field.schema_field_identity,
            };
            matches.then_some(*node)
        });
        let root_node = checked.normalized.schema.root();
        let mut caller_pair: Option<(SymbolHandle, SymbolHandle)> = None;
        for (region, allowed) in rules {
            if *region != root_node && Some(*region) != field_node {
                continue;
            }
            let (caller_symbol, caller_template) = match caller_pair {
                Some(pair) => pair,
                None => {
                    let caller_symbol = self.machine_symbol(id)?;
                    let caller_template = self
                        .typed
                        .machine_specialization(caller_symbol)
                        .map_or(caller_symbol, |row| row.template);
                    caller_pair = Some((caller_symbol, caller_template));
                    (caller_symbol, caller_template)
                }
            };
            if allowed.is_empty() {
                return Err(crate::reject(
                    id,
                    source,
                    format!(
                        "access policy forbids {} of field `{}`",
                        if is_write { "writing" } else { "reading" },
                        field.schema_field_identity
                    ),
                ));
            }
            let bindings =
                crate::source_state::reflection::construction::callable_description_sources(
                    self.typed, allowed,
                )
                .map_err(|_| foreign(id, "access caller descriptions lost their exact sources"))?;
            let permitted = bindings.iter().any(|(_, selected, _)| {
                let target = selected.symbol;
                target == caller_symbol || target == caller_template
            });
            if !permitted {
                return Err(crate::reject(
                    id,
                    source,
                    format!(
                        "machine `{}` is not permitted to {} field `{}` under its access policy",
                        self.typed.symbols.display_path(caller_symbol, "::"),
                        if is_write { "write" } else { "read" },
                        field.schema_field_identity
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Lowers an rvalue `Accessor` leaf (`view.value`, `view.words[i]`) to a `Read`
    /// boundary call, and rejects copying an `AccessView` or `[Accessor; N]` by value.
    pub(super) fn maybe_read_access_leaf(
        &self,
        id: MachineId,
        expr: Expression,
    ) -> Checked<Expression> {
        if self.access_views.is_empty() && self.access_view_accessors.is_empty() {
            return Ok(expr);
        }
        let Some(result) = expr.result else {
            return Ok(expr);
        };
        if let Some(accessor) = self.accessor_leaf_info(result) {
            let source = expr.source;
            return self.accessor_call(
                id,
                expr,
                None,
                accessor,
                TerminalAccessorKind::Read,
                source,
            );
        }
        if let ValueType::Record(record, _, _) = result
            && self.is_access_projection_record(record)
        {
            return Err(crate::reject(
                id,
                expr.source,
                "cannot copy a placed access view or accessor region by value",
            ));
        }
        Ok(expr)
    }

    /// Lowers an `Accessor` leaf assignment (`view.value = x`) to a `Write` boundary call.
    pub(super) fn make_accessor_write_call(
        &self,
        id: MachineId,
        place: Expression,
        value: Expression,
        accessor: &ReadAccessAccessor,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        self.accessor_call(
            id,
            place,
            Some(value),
            accessor,
            TerminalAccessorKind::Write,
            source,
        )
    }

    fn accessor_call(
        &self,
        id: MachineId,
        place: Expression,
        value: Option<Expression>,
        accessor: &ReadAccessAccessor,
        kind: TerminalAccessorKind,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let field = &self.access_views[accessor.view_index].fields[accessor.field_index];
        if kind != TerminalAccessorKind::Write {
            self.check_access_view_caller(
                id,
                accessor.view_index,
                accessor.field_index,
                false,
                source,
            )?;
        }
        if kind != TerminalAccessorKind::Read {
            self.check_access_view_caller(
                id,
                accessor.view_index,
                accessor.field_index,
                true,
                source,
            )?;
        }
        if kind == TerminalAccessorKind::Read
            && let ValueType::Record(record, _, _) = accessor.value
            && self.data_type(id, record)?.multiplicity != StructuralMultiplicity::Unrestricted
        {
            return Err(crate::reject(
                id,
                source,
                "stable read cannot copy the resident field",
            ));
        }
        let Some(target) = field.operations.iter().find(|target| target.kind == kind) else {
            let reason = match kind {
                TerminalAccessorKind::Read => "is not readable",
                TerminalAccessorKind::Write => "is not writable",
                TerminalAccessorKind::Take => "does not permit take",
                TerminalAccessorKind::Swap => "does not permit swap",
            };
            return Err(crate::reject(
                id,
                source,
                format!(
                    "field `{}` {reason} under its access policy",
                    field.schema_field_identity
                ),
            ));
        };
        let boundary = target.boundary;
        let place_type = place.result;
        let borrow_arg = Expression {
            call_context: None,
            result: place_type,
            kind: ExpressionKind::Borrow {
                access: if kind == TerminalAccessorKind::Read {
                    ReferenceAccess::Shared
                } else {
                    ReferenceAccess::Mutable
                },
                place: Box::new(place),
                home: None,
                window: None,
            },
            source,
        };
        Ok(Expression {
            call_context: None,
            result: (kind != TerminalAccessorKind::Write).then_some(accessor.value),
            kind: ExpressionKind::Call {
                callee: CallTarget::Boundary {
                    boundary,
                    installed_interrupt: None,
                },
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments: std::iter::once(borrow_arg).chain(value).collect(),
                designated: None,
            },
            source,
        })
    }

    /// Confirm that a write to an `Accessor` leaf reaches a mutable access view,
    /// whether through a local `@mutable` reference or a `@mutable` borrowed parameter.
    pub(super) fn require_mutable_access_view_place(
        &self,
        id: MachineId,
        slots: &[super::Slot],
        place: &Expression,
        requested: ReferenceAccess,
        source: SourceOrigin,
    ) -> Checked<()> {
        let crossed = self.reference_place_access(id, slots, place, requested)?;
        if !crossed {
            let Some(slot) = super::storage_path::root_slot(id, place, &self.captures)? else {
                return Err(crate::reject(
                    id,
                    source,
                    "writing a placed access field requires a mutable access view",
                ));
            };
            if !slots[slot].assignable {
                return Err(crate::reject(
                    id,
                    source,
                    "writing a placed access field requires a mutable access view",
                ));
            }
        }
        Ok(())
    }

    pub(super) fn accessor_primitive_call(
        &mut self,
        id: MachineId,
        slots: &[super::Slot],
        primitive: crate::source_state::AccessorPrimitive,
        declared_value: ValueType,
        arguments: &[crate::source_state::expression::ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use super::authority::Access;
        use crate::source_state::AccessorPrimitive;
        use crate::source_state::expression::ExpressionNode;

        let (expected_access, expected_argc) = match primitive {
            AccessorPrimitive::Read => (ReferenceAccess::Shared, 1),
            AccessorPrimitive::Take => (ReferenceAccess::Mutable, 1),
            AccessorPrimitive::Write | AccessorPrimitive::Swap => (ReferenceAccess::Mutable, 2),
        };
        if arguments.len() != expected_argc {
            return Err(crate::reject(
                id,
                source,
                "placed accessor primitive received wrong argument count",
            ));
        }
        let ExpressionNode::Borrow(borrow) = self.node(id, arguments[0])? else {
            return Err(refuse_at(
                id,
                Unserved::Call(
                    "placed accessor primitive requires a direct borrow of a placed field",
                ),
            ));
        };
        if borrow.access != expected_access {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "placed accessor `{}` requires a {} borrow",
                    primitive.operation(),
                    if expected_access == ReferenceAccess::Mutable {
                        "mutable"
                    } else {
                        "shared"
                    }
                ),
            ));
        }
        let place_access = if expected_access == ReferenceAccess::Mutable {
            Access::Write
        } else {
            Access::Borrow
        };
        let place = self.place(id, slots, borrow.target, None, place_access)?;
        if expected_access == ReferenceAccess::Mutable {
            self.require_mutable_access_view_place(
                id,
                slots,
                &place,
                ReferenceAccess::Mutable,
                source,
            )?;
        } else {
            self.reference_place_access(id, slots, &place, ReferenceAccess::Shared)?;
        }
        let Some(place_type) = place.result else {
            return Err(foreign(id, "placed accessor operand has no type"));
        };
        let accessor = self
            .accessor_leaf_info(place_type)
            .cloned()
            .ok_or_else(|| {
                crate::reject(
                    id,
                    source,
                    "placed accessor operand is not a placed access field",
                )
            })?;
        if declared_value != accessor.value {
            return Err(crate::reject(
                id,
                source,
                "placed accessor value type does not match the selected field",
            ));
        }
        match primitive {
            AccessorPrimitive::Read => self.maybe_read_access_leaf(id, place),
            AccessorPrimitive::Take => self.accessor_call(
                id,
                place,
                None,
                &accessor,
                TerminalAccessorKind::Take,
                source,
            ),
            AccessorPrimitive::Write | AccessorPrimitive::Swap => {
                let value_expected = accessor.value;
                let value = self.expression(id, slots, arguments[1], Some(value_expected))?;
                if !value.diverges() && !self.agrees(value.result, Some(value_expected)) {
                    return Err(crate::reject(
                        id,
                        value.source,
                        "placed accessor replacement must have the exact field value type",
                    ));
                }
                self.accessor_call(
                    id,
                    place,
                    Some(value),
                    &accessor,
                    if primitive == AccessorPrimitive::Write {
                        TerminalAccessorKind::Write
                    } else {
                        TerminalAccessorKind::Swap
                    },
                    source,
                )
            }
        }
    }

    /// Rejects accessing a field forbidden by an `AccessView`'s access policy.
    pub(super) fn check_inaccessible_access_view_field(
        &self,
        id: MachineId,
        carrier: StructuralTypeId,
        field_symbol: SymbolHandle,
        source: SourceOrigin,
    ) -> Checked<()> {
        let Some(view) = self.access_view_for_carrier(carrier) else {
            return Ok(());
        };
        let schema_source =
            terminal_check_tables::row(&self.record_sources, view.schema, id, Construct::Machine)?;
        if schema_source.fields.contains(&field_symbol)
            && !view
                .fields
                .iter()
                .any(|field| field.schema_field_symbol == field_symbol)
        {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "field `{}` is inaccessible under its access policy",
                    self.typed.symbols.name(field_symbol)
                ),
            ));
        }
        Ok(())
    }
}

mod publication;
#[cfg(test)]
use publication::{NativeRunError, build_native_run_placements};
#[cfg(test)]
mod tests;
