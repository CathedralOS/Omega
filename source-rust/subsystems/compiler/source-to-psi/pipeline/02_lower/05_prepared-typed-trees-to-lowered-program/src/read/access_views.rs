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
        if self.access_view_for_carrier(record).is_some() {
            return true;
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
        let unavailable = |detail| refuse_at(id, Unserved::Type(detail));
        let typed = self.typed;

        // 1. Locate the evaluated FixedLayout geometry for this LayoutStorage<Schema, Layout>.
        let (_, plan_laid) = self
            .layout_plan(storage.application)
            .ok_or_else(|| unavailable("placed access view needs an evaluated FixedLayout plan"))?;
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
                unavailable("placed access view needs target-resolved FixedLayout geometry")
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
        let unavailable = |detail| refuse_at(id, Unserved::Type(detail));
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
                    return Err(unavailable(
                        "placed structural value requires stable storage",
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
                    return Err(unavailable(
                        "placed atomic region observation is not supported yet",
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
        let mut parameters = vec![ValueType::record(accessor_leaf)];
        if matches!(
            kind,
            TerminalAccessorKind::Write | TerminalAccessorKind::Swap
        ) {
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
            let canonical = candidate
                .stable_number
                .map_or_else(|| candidate.name.clone(), |n| format!("#{n}"));
            (canonical == field.schema_field_identity).then_some(*node)
        });
        let root_node = checked.normalized.schema.root();
        let applicable: Vec<_> = rules
            .iter()
            .filter(|(region, _)| *region == root_node || Some(*region) == field_node)
            .collect();
        if applicable.is_empty() {
            return Ok(());
        }
        let caller_symbol = self.machine_symbol(id)?;
        let caller_template = self
            .typed
            .machine_specialization(caller_symbol)
            .map_or(caller_symbol, |row| row.template);
        for (_, allowed) in applicable {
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

        let unavailable = |reason| refuse_at(id, Unserved::Call(reason));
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
            return Err(unavailable(
                "placed accessor primitive requires a direct borrow of a placed field",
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

    /// Patch `StructuralRecordStorage::AccessView` / `Accessor` and field direct byte offsets
    /// onto `module.types.structural_types`.
    pub(crate) fn publish_access_view_storage(
        &self,
        diagnostic: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        if self.access_views.is_empty() {
            return Ok(());
        }
        let malformed = |detail| foreign(diagnostic, detail);
        for view in &self.access_views {
            let layout_size = view
                .placement
                .layout()
                .size
                .ok_or_else(|| malformed("access view placement lost its fixed byte size"))?;
            let layout_align = view.placement.layout().align;
            let carrier_decl = module
                .types
                .structural_types
                .iter_mut()
                .find(|decl| decl.id == view.carrier)
                .ok_or_else(|| malformed("access view carrier is absent from structural types"))?;
            let StructuralTypeShape::Record { fields, storage } = &mut carrier_decl.shape else {
                return Err(malformed("access view carrier is not a record"));
            };
            *storage = StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                byte_size: layout_size,
                byte_alignment: layout_align,
            });
            for field in &view.fields {
                let target = fields
                    .iter_mut()
                    .find(|row| row.id == field.view_field_id)
                    .ok_or_else(|| malformed("access view field is absent from carrier"))?;
                target.storage = Some(AuthoredFieldStorage::Direct {
                    byte_offset: field.byte_offset,
                });
            }
            for field in &view.fields {
                let accessor_decl = module
                    .types
                    .structural_types
                    .iter_mut()
                    .find(|decl| decl.id == field.accessor_leaf)
                    .ok_or_else(|| malformed("accessor leaf is absent from structural types"))?;
                let StructuralTypeShape::Record { storage, .. } = &mut accessor_decl.shape else {
                    return Err(malformed("accessor leaf is not a record"));
                };
                *storage = StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                    byte_size: field.leaf_byte_size,
                    byte_alignment: 1,
                });
            }
        }
        Ok(())
    }

    /// Publish `TerminalAccessViewPlan` rows onto `module` before machine declarations
    /// derive static-reach operational contracts.
    pub(crate) fn publish_access_view_plans(&self, module: &mut TerminalModule) {
        if self.access_views.is_empty() {
            return;
        }
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        for view in &self.access_views {
            let policy_identity = identities.intern(&view.policy_identity);
            let policy_plan_machine_identity =
                identities.intern(&view.policy_plan_machine_identity);
            let schema_identity = identities.intern(&view.schema_identity);
            let view_identity = identities.intern(&view.view_identity);
            let mut fields = Vec::with_capacity(view.fields.len());
            for field in &view.fields {
                let schema_field = identities.intern(&field.schema_field_identity);
                let view_field = identities.intern(&field.view_field_identity);
                fields.push(TerminalAccessFieldPlan {
                    access_slot: field.access_slot,
                    schema_field,
                    view_field,
                    accessor: field.accessor,
                    operations: field.operations.clone(),
                });
            }
            module
                .access
                .access_view_plans
                .push(TerminalAccessViewPlan {
                    carrier: view.carrier,
                    schema: view.schema,
                    view_identity,
                    policy_identity,
                    policy_plan_machine_identity,
                    schema_identity,
                    placement: view.placement.clone(),
                    fields,
                });
        }
        module.identities = identities.build();
    }

    /// Publish sorted `TerminalAccessViewInput` rows onto `module` after machine declarations
    /// are attached.
    pub(crate) fn publish_access_view_inputs(
        &self,
        diagnostic: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        if self.access_views.is_empty() {
            return Ok(());
        }
        let malformed = |detail| foreign(diagnostic, detail);
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let result = (|| {
            // Collect TerminalAccessViewInput rows for every machine formal borrowing an AccessView.
            let mut inputs = Vec::new();
            for machine in &module.machines {
                let Some(declaration) = &machine.declaration else {
                    continue;
                };
                let machine_symbol = self.symbols.get(machine.id).copied();
                let source_params: Vec<_> = machine_symbol
                    .and_then(|sym| self.typed.machine_by_symbol(sym))
                    .and_then(|m| self.typed.machine_states(m).first())
                    .map(|state| self.typed.state_parameters(state).to_vec())
                    .unwrap_or_default();

                // Map runtime structural parameter position back to source formal position.
                let sig_borrowed: Vec<_> = self
                    .signatures
                    .get(machine.id)
                    .map(|sig| {
                        sig.parameters
                            .iter()
                            .enumerate()
                            .filter(|(pos, ty)| {
                                !sig.erased.contains(pos)
                                    && (matches!(ty, ValueType::Record(..))
                                        || sig.borrowed.iter().any(|b| b.position == *pos))
                            })
                            .map(|(pos, _)| pos)
                            .collect()
                    })
                    .unwrap_or_default();

                for (runtime_position, parameter) in
                    machine.structural_parameters.iter().enumerate()
                {
                    if parameter.access == StructuralAccess::Owned {
                        continue;
                    }
                    let Some(plan) = module
                        .access
                        .access_view_plans
                        .iter()
                        .find(|plan| plan.carrier == parameter.structural_type)
                    else {
                        continue;
                    };
                    let carrier_decl = module
                        .types
                        .structural_types
                        .iter()
                        .find(|row| row.id == parameter.structural_type)
                        .ok_or_else(|| malformed("access view input carrier is missing"))?;
                    let source_pos = sig_borrowed
                        .get(runtime_position)
                        .copied()
                        .unwrap_or(runtime_position);
                    let source_param = source_params.get(source_pos);
                    let source_param_text = source_param
                        .map(|p| {
                            self.typed
                                .normalized_hermetic_symbol_identity(p.symbol)
                                .unwrap_or_else(|_| self.typed.symbols.name(p.symbol).to_owned())
                        })
                        .unwrap_or_else(|| format!("param#{source_pos}"));
                    let source_parameter_identity = identities.intern(&source_param_text);
                    inputs.push(TerminalAccessViewInput {
                        machine: machine.id,
                        position: u32::try_from(source_pos)
                            .map_err(|_| malformed("access view input position overflow"))?,
                        runtime_position: u32::try_from(runtime_position)
                            .map_err(|_| malformed("access view runtime position overflow"))?,
                        carrier_identity: carrier_decl.identity,
                        source_machine_identity: declaration.machine.identity(),
                        source_state_identity: declaration.state.identity(),
                        source_parameter_identity,
                        access: parameter.access,
                        binding_is_const: source_param.is_some_and(|p| p.is_const),
                        binding_is_mutable: source_param.is_some_and(|p| p.is_mutable),
                        view_identity: plan.view_identity,
                        policy_identity: plan.policy_identity,
                        policy_plan_machine_identity: plan.policy_plan_machine_identity,
                        schema_identity: plan.schema_identity,
                        placement_report_fingerprint: plan
                            .placement
                            .identity()
                            .compatibility_fingerprint(),
                        placement_commitment: plan.placement.content_interpretation().commitment(),
                    });
                }
            }
            inputs.sort_unstable_by_key(|row| (row.machine, row.runtime_position));
            module.access.access_view_inputs = inputs;
            Ok(())
        })();
        module.identities = identities.build();
        result
    }

    /// Records a specialized `PlacementLifecycle` boundary (`view_from_profile`,
    /// `view_mut_from_profile`, `initialize_from_profile`, `extract_resident`) with
    /// its placement, extent/profile types, and `Role`.
    pub(in crate::read) fn record_access_lifecycle(
        &mut self,
        context: MachineId,
        boundary: BoundaryMachineId,
        target: SymbolHandle,
        signature: &Signature,
    ) -> Checked<()> {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        use language_core::sealed_intrinsics::{
            PlacementContent, PlacementOperation, SealedIntrinsic,
        };
        use terminal_psi::TerminalAccessLifecycleOperation;

        if self
            .access_lifecycles
            .iter()
            .any(|row| row.boundary == boundary)
        {
            return Ok(());
        }
        let Some(SealedIntrinsic::PlacementLifecycle {
            operation: placement_op,
            content,
        }) = self.typed.sealed_callable(target)
        else {
            return Err(foreign(
                context,
                "access lifecycle lost its sealed declaration",
            ));
        };
        let operation = match placement_op {
            PlacementOperation::View => TerminalAccessLifecycleOperation::View,
            PlacementOperation::Initialize => TerminalAccessLifecycleOperation::Initialize,
            PlacementOperation::MoveOut => TerminalAccessLifecycleOperation::MoveOut,
            PlacementOperation::Relocate => TerminalAccessLifecycleOperation::Relocate,
        };
        let instantiation = self
            .typed
            .machine_instantiation(target)
            .map_err(|reason| foreign(context, reason))?
            .ok_or_else(|| foreign(context, "access lifecycle lost its specialization receipt"))?;
        let template_symbol = instantiation.template();
        let template_machine = self
            .typed
            .machine(template_symbol)
            .ok_or_else(|| foreign(context, "access lifecycle lost its template declaration"))?;
        let type_params = self.typed.machine_type_parameters(template_machine);
        let bindings = self
            .typed
            .expression_table
            .static_machine_application_bindings(instantiation.binding_application());
        let bound_type =
            |param: SymbolHandle| -> Option<crate::source_state::types::TypeReferenceHandle> {
                bindings.iter().find_map(|binding| match binding.value {
                    StaticMachineBindingValue::Type(reference) if binding.parameter == param => {
                        Some(reference)
                    }
                    _ => None,
                })
            };
        let source = SourceOrigin::of(
            self.typed
                .symbols
                .symbol_source_span(target)
                .unwrap_or_default(),
        );

        let profile_param_index = match operation {
            TerminalAccessLifecycleOperation::Initialize => 2,
            TerminalAccessLifecycleOperation::MoveOut | TerminalAccessLifecycleOperation::View => 1,
            TerminalAccessLifecycleOperation::Relocate => 2,
        };
        let Some(ValueType::Record(profile_carrier, _, _)) =
            signature.parameters.get(profile_param_index).copied()
        else {
            return Err(foreign(
                context,
                "access lifecycle lost its ResourceProfile carrier",
            ));
        };

        let (lifecycle_target, role_refs) = match content {
            PlacementContent::Resident => {
                let (view_index, role_ref) = match operation {
                    TerminalAccessLifecycleOperation::View => {
                        let Some([view_param, role_param]) = type_params.as_array() else {
                            return Err(foreign(
                                context,
                                "borrowed access lifecycle lost its View and Role binders",
                            ));
                        };
                        let (Some(view_ref), Some(role_ref)) =
                            (bound_type(view_param.symbol), bound_type(role_param.symbol))
                        else {
                            return Err(foreign(
                                context,
                                "borrowed access lifecycle needs concrete View and Role arguments",
                            ));
                        };
                        let view_value = self.value_type(context, view_ref)?;
                        let ValueType::Record(view_carrier, _, _) = view_value else {
                            return Err(crate::reject(
                                context,
                                source,
                                "borrowed placement View argument must name a placed access view",
                            ));
                        };
                        let view_index = self
                            .access_views
                            .iter()
                            .position(|view| view.carrier == view_carrier)
                            .ok_or_else(|| {
                                crate::reject(
                                    context,
                                    source,
                                    "borrowed placement View argument must name a LayoutStorage type qualified by an observation-backed access policy",
                                )
                            })?;
                        (view_index, role_ref)
                    }
                    TerminalAccessLifecycleOperation::Initialize
                    | TerminalAccessLifecycleOperation::MoveOut => {
                        let Some([placement_param, schema_param, storage_param, role_param]) =
                            type_params.as_array()
                        else {
                            return Err(foreign(
                                context,
                                "resident access lifecycle lost its P, T, Storage, and Role binders",
                            ));
                        };
                        let (Some(p_ref), Some(t_ref), Some(storage_ref), Some(role_ref)) = (
                            bound_type(placement_param.symbol),
                            bound_type(schema_param.symbol),
                            bound_type(storage_param.symbol),
                            bound_type(role_param.symbol),
                        ) else {
                            return Err(foreign(
                                context,
                                "resident access lifecycle needs concrete P, T, Storage, and Role arguments",
                            ));
                        };
                        let Some(layout_args) = self.typed.layout_storage_arguments(storage_ref)
                        else {
                            return Err(crate::reject(
                                context,
                                source,
                                format!(
                                    "resident placement requires LayoutStorage<T, Layout> for its storage argument, but `{}` is an ordinary value type",
                                    self.typed.display_type_reference(storage_ref)
                                ),
                            ));
                        };
                        if self
                            .typed
                            .normalized_type_identity(layout_args.semantic_type)
                            != self.typed.normalized_type_identity(t_ref)
                        {
                            return Err(crate::reject(
                                context,
                                source,
                                format!(
                                    "resident placement storage represents `{}`, but the operation requires `{}`",
                                    self.typed.display_type_reference(layout_args.semantic_type),
                                    self.typed.display_type_reference(t_ref)
                                ),
                            ));
                        }
                        let p_value = self.value_type(context, p_ref)?;
                        let t_value = self.value_type(context, t_ref)?;
                        if p_value
                            .qualified(Qualification::NONE)
                            .map(ValueType::erased)
                            != t_value
                                .qualified(Qualification::NONE)
                                .map(ValueType::erased)
                        {
                            return Err(crate::reject(
                                context,
                                source,
                                "resident placement index P must qualify the semantic type T",
                            ));
                        }
                        let storage_value = self.value_type(context, storage_ref)?;
                        let view_value = self
                            .try_placed_access_view(
                                context,
                                storage_value,
                                p_value.qualification(),
                                Regions::NONE,
                            )?
                            .ok_or_else(|| {
                                crate::reject(
                                    context,
                                    source,
                                    "resident placement index P must carry an evaluated observation-backed access policy",
                                )
                            })?;
                        let ValueType::Record(view_carrier, _, _) = view_value else {
                            return Err(foreign(
                                context,
                                "resident placement view did not form a record carrier",
                            ));
                        };
                        let view_index = self
                            .access_views
                            .iter()
                            .position(|view| view.carrier == view_carrier)
                            .ok_or_else(|| {
                                foreign(context, "resident placement lost its access view")
                            })?;
                        (view_index, role_ref)
                    }
                    TerminalAccessLifecycleOperation::Relocate => {
                        return Err(foreign(
                            context,
                            "run relocation lifecycle is outside resident placement",
                        ));
                    }
                };
                let Some(ValueType::Record(extent_carrier, _, _)) =
                    signature.parameters.first().copied()
                else {
                    return Err(foreign(context, "access lifecycle lost its Extent carrier"));
                };
                (
                    ReadAccessLifecycleTarget::Resident {
                        view_index,
                        extent_carrier,
                    },
                    vec![role_ref],
                )
            }
            PlacementContent::Run => {
                let (p_ref, t_ref, role_refs) = match operation {
                    TerminalAccessLifecycleOperation::Initialize
                    | TerminalAccessLifecycleOperation::MoveOut => {
                        let Some([placement_param, schema_param, role_param]) =
                            type_params.as_array()
                        else {
                            return Err(foreign(
                                context,
                                "run access lifecycle lost its P, T, and Role binders",
                            ));
                        };
                        let (Some(p_ref), Some(t_ref), Some(role_ref)) = (
                            bound_type(placement_param.symbol),
                            bound_type(schema_param.symbol),
                            bound_type(role_param.symbol),
                        ) else {
                            return Err(foreign(
                                context,
                                "run access lifecycle needs concrete P, T, and Role arguments",
                            ));
                        };
                        (p_ref, t_ref, vec![role_ref])
                    }
                    TerminalAccessLifecycleOperation::Relocate => {
                        let Some(
                            [
                                placement_param,
                                schema_param,
                                source_role_param,
                                destination_role_param,
                            ],
                        ) = type_params.as_array()
                        else {
                            return Err(foreign(
                                context,
                                "run relocation lifecycle lost its P, T, SourceRole, and DestinationRole binders",
                            ));
                        };
                        let (
                            Some(p_ref),
                            Some(t_ref),
                            Some(source_role_ref),
                            Some(destination_role_ref),
                        ) = (
                            bound_type(placement_param.symbol),
                            bound_type(schema_param.symbol),
                            bound_type(source_role_param.symbol),
                            bound_type(destination_role_param.symbol),
                        )
                        else {
                            return Err(foreign(
                                context,
                                "run relocation lifecycle needs concrete P, T, SourceRole, and DestinationRole arguments",
                            ));
                        };
                        (p_ref, t_ref, vec![source_role_ref, destination_role_ref])
                    }
                    TerminalAccessLifecycleOperation::View => {
                        return Err(foreign(
                            context,
                            "borrowed view lifecycle is outside typed run placement",
                        ));
                    }
                };
                let p_value = self.value_type(context, p_ref)?;
                let t_value = self.value_type(context, t_ref)?;
                if p_value
                    .qualified(Qualification::NONE)
                    .map(ValueType::erased)
                    != t_value
                        .qualified(Qualification::NONE)
                        .map(ValueType::erased)
                {
                    return Err(crate::reject(
                        context,
                        source,
                        "run placement index P must qualify the semantic type T",
                    ));
                }
                let ValueType::Record(schema, _, _) = t_value else {
                    return Err(crate::reject(
                        context,
                        source,
                        format!(
                            "run placement requires a record element type, but `{}` is not a record",
                            self.typed.display_type_reference(t_ref)
                        ),
                    ));
                };
                let p_display = self.typed.display_type_reference(p_ref);
                let t_display = self.typed.display_type_reference(t_ref);
                (
                    ReadAccessLifecycleTarget::Run {
                        schema,
                        schema_identity: format!("run-schema:{t_display}"),
                        policy_identity: format!("run-placement:{p_display}"),
                        policy_plan_machine_identity: format!("run-placement-plan:{p_display}"),
                    },
                    role_refs,
                )
            }
        };
        let role_identities = role_refs
            .into_iter()
            .map(|role_ref| self.typed.normalized_type_identity(role_ref))
            .collect();
        self.access_lifecycles.push(ReadAccessLifecycle {
            boundary,
            operation,
            target: lifecycle_target,
            profile_carrier,
            role_identities,
        });
        Ok(())
    }

    /// Publish `TerminalAccessLifecyclePlan` entries onto `module.access.access_lifecycle_plans`
    /// after boundaries, domains, and access view plans have been published.
    pub(crate) fn publish_access_lifecycles(
        &self,
        machine: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        use terminal_psi::{
            BoundaryMachineResult, StructuralPathQualification, StructuralPathSegment,
            TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
            TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessProfileRequirement,
            TerminalAccessStorage,
        };

        if self.access_lifecycles.is_empty() {
            return Ok(());
        }
        let malformed = |detail: &'static str| foreign(machine, detail);
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let result = (|| -> Checked<()> {
            let mut plans = Vec::with_capacity(self.access_lifecycles.len());
            for lifecycle in &self.access_lifecycles {
                let boundary_decl = module
                    .boundary_machine(lifecycle.boundary)
                    .ok_or_else(|| malformed("access lifecycle boundary was not published"))?;
                let mut profile_requirements = Vec::with_capacity(lifecycle.role_identities.len());
                for role_identity in &lifecycle.role_identities {
                    // Locate the exact `ResourceProfileSupply::<Role>::profile` boundary for this Role.
                    let mut supply_matches =
                        self.boundaries.rows.iter().filter_map(|(supply_id, row)| {
                            if row.kind != BoundaryRequirementKind::Trait {
                                return None;
                            }
                            let closed = self.typed.closed_requirement_application(row.source)?;
                            let (trait_def, method_sig) =
                                self.typed.trait_machine_signature(closed.template)?;
                            if trait_def.name.as_str() != "ResourceProfileSupply"
                                || method_sig.name.as_str() != "profile"
                            {
                                return None;
                            }
                            let is_core_layout = self
                                .typed
                                .symbols
                                .symbol_source_span(trait_def.symbol)
                                .and_then(|span| self.typed.symbols.bundled_core_file(span))
                                == Some(language_core::bundled_files::BundledFile::CoreLayout);
                            if !is_core_layout {
                                return None;
                            }
                            let [role_arg] = closed.trait_arguments else {
                                return None;
                            };
                            (self.typed.normalized_type_identity(*role_arg) == *role_identity)
                                .then_some(supply_id)
                        });
                    let supply_id = match (supply_matches.next(), supply_matches.next()) {
                        (Some(id), None) => id,
                        (None, _) => {
                            return Err(malformed(
                                "access lifecycle has no published ResourceProfileSupply::<Role>::profile boundary",
                            ));
                        }
                        (Some(_), Some(_)) => {
                            return Err(malformed(
                                "access lifecycle matched multiple ResourceProfileSupply::<Role>::profile boundaries",
                            ));
                        }
                    };
                    let supply_decl = module
                        .boundary_machine(supply_id)
                        .ok_or_else(|| malformed("profile supply boundary was not published"))?;
                    profile_requirements.push(TerminalAccessProfileRequirement {
                        boundary: supply_id,
                        owner: supply_decl.owner.clone(),
                        callable: supply_decl.identity,
                    });
                }

                match &lifecycle.target {
                    ReadAccessLifecycleTarget::Resident {
                        view_index,
                        extent_carrier,
                    } => {
                        let view = &self.access_views[*view_index];
                        let storage_param =
                            boundary_decl.structural_parameters.first().ok_or_else(|| {
                                malformed("access lifecycle lost its extent parameter")
                            })?;
                        let (granted, vacant, resident) = match lifecycle.operation {
                            TerminalAccessLifecycleOperation::View => {
                                let [granted] = storage_param.qualifications.as_slice() else {
                                    return Err(malformed(
                                        "borrowed placement extent must carry exactly Extent::Granted",
                                    ));
                                };
                                (*granted, None, None)
                            }
                            TerminalAccessLifecycleOperation::Initialize
                            | TerminalAccessLifecycleOperation::MoveOut => {
                                let BoundaryMachineResult::Structural(result_decl) =
                                    &boundary_decl.result
                                else {
                                    return Err(malformed(
                                        "resident lifecycle must return an owned structural outcome",
                                    ));
                                };
                                let result_type = module
                                    .structural_type(result_decl.structural_type)
                                    .ok_or_else(|| {
                                        malformed("resident lifecycle outcome type is absent")
                                    })?;
                                let StructuralTypeShape::Sum { cases } = &result_type.shape else {
                                    return Err(malformed(
                                        "resident lifecycle outcome is not a sum",
                                    ));
                                };
                                let ready_case = cases.first().ok_or_else(|| {
                                    malformed("resident lifecycle outcome has no case")
                                })?;
                                let ready_field = ready_case.fields.first().ok_or_else(|| {
                                    malformed("resident lifecycle outcome case has no extent field")
                                })?;
                                let (ready_domains, _) = StructuralPathQualification::select(
                                    &result_decl.qualifications,
                                    &result_decl.projected_qualifications,
                                    &[
                                        StructuralPathSegment::Case(ready_case.id),
                                        StructuralPathSegment::Field(ready_field.identity),
                                    ],
                                );
                                let shared: Vec<_> = storage_param
                                    .qualifications
                                    .iter()
                                    .copied()
                                    .filter(|domain| ready_domains.contains(domain))
                                    .collect();
                                let [granted] = shared.as_slice() else {
                                    return Err(malformed(
                                        "resident lifecycle extent lost its unique shared Granted domain",
                                    ));
                                };
                                let input_other: Vec<_> = storage_param
                                    .qualifications
                                    .iter()
                                    .copied()
                                    .filter(|domain| *domain != *granted)
                                    .collect();
                                let output_other: Vec<_> = ready_domains
                                    .iter()
                                    .copied()
                                    .filter(|domain| *domain != *granted)
                                    .collect();
                                let ([input_other], [output_other]) =
                                    (input_other.as_slice(), output_other.as_slice())
                                else {
                                    return Err(malformed(
                                        "resident lifecycle extent must transition between Vacant and Resident",
                                    ));
                                };
                                if lifecycle.operation
                                    == TerminalAccessLifecycleOperation::Initialize
                                {
                                    (*granted, Some(*input_other), Some(*output_other))
                                } else {
                                    (*granted, Some(*output_other), Some(*input_other))
                                }
                            }
                            TerminalAccessLifecycleOperation::Relocate => {
                                return Err(malformed(
                                    "run relocation is not supported in resident lifecycles",
                                ));
                            }
                        };
                        let (base, length) =
                            self.extent_geometry_fields(machine, *extent_carrier)?;
                        let policy_identity = identities.intern(&view.policy_identity);
                        let policy_plan_machine_identity =
                            identities.intern(&view.policy_plan_machine_identity);
                        let schema_identity = identities.intern(&view.schema_identity);
                        plans.push(TerminalAccessLifecyclePlan {
                            boundary: lifecycle.boundary,
                            target: None,
                            operation: lifecycle.operation,
                            execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                                profile_type: Some(lifecycle.profile_carrier),
                                profile_requirements,
                            },
                            storage: TerminalAccessStorage {
                                carrier: *extent_carrier,
                                owner: TerminalAccessOwner::Extent,
                                base,
                                length,
                                granted,
                                vacant,
                                resident,
                            },
                            schema: view.schema,
                            image_fields: view.image_fields.clone(),
                            policy_identity,
                            policy_plan_machine_identity,
                            schema_identity,
                            placement: view.placement.clone(),
                        });
                    }
                    ReadAccessLifecycleTarget::Run {
                        schema,
                        schema_identity,
                        policy_identity,
                        policy_plan_machine_identity,
                    } => {
                        let (run_carrier, extent_carrier, granted, vacant, live, singleton) =
                            match lifecycle.operation {
                                TerminalAccessLifecycleOperation::Initialize => {
                                    let storage_param = boundary_decl
                                        .structural_parameters
                                        .first()
                                        .ok_or_else(|| {
                                            malformed("run initialization lost its extent input")
                                        })?;
                                    let extent_carrier = storage_param.structural_type;
                                    let BoundaryMachineResult::Structural(result_decl) =
                                        &boundary_decl.result
                                    else {
                                        return Err(malformed(
                                            "run initialization must return an owned structural outcome",
                                        ));
                                    };
                                    let result_type = module
                                        .structural_type(result_decl.structural_type)
                                        .ok_or_else(|| {
                                            malformed("run initialization outcome type is absent")
                                        })?;
                                    let StructuralTypeShape::Sum { cases } = &result_type.shape
                                    else {
                                        return Err(malformed(
                                            "run initialization outcome is not a sum",
                                        ));
                                    };
                                    let ready_case = cases.first().ok_or_else(|| {
                                        malformed("run initialization outcome has no Ready case")
                                    })?;
                                    let view_field =
                                        ready_case.fields.first().ok_or_else(|| {
                                            malformed(
                                                "run initialization Ready case has no view field",
                                            )
                                        })?;
                                    let run_carrier =
                                        view_field.field_type.as_structural().ok_or_else(|| {
                                            malformed("run initialization view is not a Run record")
                                        })?;
                                    let (run_storage_field_ident, _) = run_record_field_identities(
                                        module,
                                        run_carrier,
                                        extent_carrier,
                                    )
                                    .ok_or_else(|| {
                                        malformed("run initialization lost its Run fields")
                                    })?;
                                    let (view_domains, _) = StructuralPathQualification::select(
                                        &result_decl.qualifications,
                                        &result_decl.projected_qualifications,
                                        &[
                                            StructuralPathSegment::Case(ready_case.id),
                                            StructuralPathSegment::Field(view_field.identity),
                                        ],
                                    );
                                    let (storage_domains, _) = StructuralPathQualification::select(
                                        &result_decl.qualifications,
                                        &result_decl.projected_qualifications,
                                        &[
                                            StructuralPathSegment::Case(ready_case.id),
                                            StructuralPathSegment::Field(view_field.identity),
                                            StructuralPathSegment::Field(run_storage_field_ident),
                                        ],
                                    );
                                    let [granted] = storage_domains.as_slice() else {
                                        return Err(malformed(
                                            "run initialization lost its unique Granted domain",
                                        ));
                                    };
                                    let input_vacant: Vec<_> = storage_param
                                        .qualifications
                                        .iter()
                                        .copied()
                                        .filter(|domain| *domain != *granted)
                                        .collect();
                                    let [vacant] = input_vacant.as_slice() else {
                                        return Err(malformed(
                                            "run initialization lost its unique Vacant domain",
                                        ));
                                    };
                                    let (live, singleton) =
                                        classify_run_init_domains(module, run_carrier, &view_domains)
                                            .ok_or_else(|| {
                                                malformed(
                                                    "run initialization Ready view must carry Live and Singleton domains",
                                                )
                                            })?;
                                    (
                                        run_carrier,
                                        extent_carrier,
                                        *granted,
                                        *vacant,
                                        live,
                                        Some(singleton),
                                    )
                                }
                                TerminalAccessLifecycleOperation::MoveOut => {
                                    let run_param =
                                        boundary_decl.structural_parameters.first().ok_or_else(
                                            || malformed("run extraction lost its Run input"),
                                        )?;
                                    let run_carrier = run_param.structural_type;
                                    let [live] = run_param.qualifications.as_slice() else {
                                        return Err(malformed(
                                            "run extraction input must carry exactly Run::Live",
                                        ));
                                    };
                                    let BoundaryMachineResult::Structural(result_decl) =
                                        &boundary_decl.result
                                    else {
                                        return Err(malformed(
                                            "run extraction must return an owned structural outcome",
                                        ));
                                    };
                                    let result_type = module
                                        .structural_type(result_decl.structural_type)
                                        .ok_or_else(|| {
                                            malformed("run extraction outcome type is absent")
                                        })?;
                                    let StructuralTypeShape::Sum { cases } = &result_type.shape
                                    else {
                                        return Err(malformed(
                                            "run extraction outcome is not a sum",
                                        ));
                                    };
                                    let moved_case = cases.first().ok_or_else(|| {
                                        malformed("run extraction outcome has no Moved case")
                                    })?;
                                    let storage_field =
                                        moved_case.fields.first().ok_or_else(|| {
                                            malformed(
                                                "run extraction Moved case has no storage field",
                                            )
                                        })?;
                                    let extent_carrier = storage_field
                                        .field_type
                                        .as_structural()
                                        .ok_or_else(|| {
                                        malformed("run extraction storage is not an Extent record")
                                    })?;
                                    let (run_storage_field_ident, _) = run_record_field_identities(
                                        module,
                                        run_carrier,
                                        extent_carrier,
                                    )
                                    .ok_or_else(|| {
                                        malformed("run extraction lost its Run fields")
                                    })?;
                                    let (in_storage_domains, _) =
                                        StructuralPathQualification::select(
                                            &run_param.qualifications,
                                            &run_param.projected_qualifications,
                                            &[StructuralPathSegment::Field(
                                                run_storage_field_ident,
                                            )],
                                        );
                                    let [granted] = in_storage_domains.as_slice() else {
                                        return Err(malformed(
                                            "run extraction lost its unique Granted domain",
                                        ));
                                    };
                                    let (out_storage_domains, _) =
                                        StructuralPathQualification::select(
                                            &result_decl.qualifications,
                                            &result_decl.projected_qualifications,
                                            &[
                                                StructuralPathSegment::Case(moved_case.id),
                                                StructuralPathSegment::Field(
                                                    storage_field.identity,
                                                ),
                                            ],
                                        );
                                    let out_vacant: Vec<_> = out_storage_domains
                                        .iter()
                                        .copied()
                                        .filter(|domain| *domain != *granted)
                                        .collect();
                                    let [vacant] = out_vacant.as_slice() else {
                                        return Err(malformed(
                                            "run extraction lost its unique Vacant domain",
                                        ));
                                    };
                                    (run_carrier, extent_carrier, *granted, *vacant, *live, None)
                                }
                                TerminalAccessLifecycleOperation::Relocate => {
                                    let [run_param, dest_param, _, _] =
                                        boundary_decl.structural_parameters.as_slice()
                                    else {
                                        return Err(malformed(
                                            "run relocation lost its four structural parameters",
                                        ));
                                    };
                                    let run_carrier = run_param.structural_type;
                                    let extent_carrier = dest_param.structural_type;
                                    let [live] = run_param.qualifications.as_slice() else {
                                        return Err(malformed(
                                            "run relocation source must carry exactly Run::Live",
                                        ));
                                    };
                                    let (run_storage_field_ident, _) = run_record_field_identities(
                                        module,
                                        run_carrier,
                                        extent_carrier,
                                    )
                                    .ok_or_else(|| {
                                        malformed("run relocation lost its Run fields")
                                    })?;
                                    let (in_storage_domains, _) =
                                        StructuralPathQualification::select(
                                            &run_param.qualifications,
                                            &run_param.projected_qualifications,
                                            &[StructuralPathSegment::Field(
                                                run_storage_field_ident,
                                            )],
                                        );
                                    let [granted] = in_storage_domains.as_slice() else {
                                        return Err(malformed(
                                            "run relocation lost its unique Granted domain",
                                        ));
                                    };
                                    let dest_vacant: Vec<_> = dest_param
                                        .qualifications
                                        .iter()
                                        .copied()
                                        .filter(|domain| *domain != *granted)
                                        .collect();
                                    let [vacant] = dest_vacant.as_slice() else {
                                        return Err(malformed(
                                            "run relocation destination lost its unique Vacant domain",
                                        ));
                                    };
                                    (run_carrier, extent_carrier, *granted, *vacant, *live, None)
                                }
                                TerminalAccessLifecycleOperation::View => {
                                    return Err(malformed(
                                        "borrowed view is not supported in typed run lifecycles",
                                    ));
                                }
                            };
                        let (run_storage_field, run_count_field) =
                            run_record_field_ids(module, run_carrier, extent_carrier)
                                .ok_or_else(|| malformed("run lifecycle lost its Run fields"))?;
                        let (base, length) =
                            self.extent_geometry_fields(machine, extent_carrier)?;
                        let policy_identity = identities.intern(policy_identity);
                        let policy_plan_machine_identity =
                            identities.intern(policy_plan_machine_identity);
                        let schema_identity = identities.intern(schema_identity);
                        let storage = TerminalAccessStorage {
                            carrier: extent_carrier,
                            owner: TerminalAccessOwner::Run {
                                carrier: run_carrier,
                                storage: run_storage_field,
                                count: run_count_field,
                                singleton,
                            },
                            base,
                            length,
                            granted,
                            vacant: Some(vacant),
                            resident: Some(live),
                        };
                        let realizations = build_native_run_placements(
                            module,
                            &identities,
                            *schema,
                        )
                        .map_err(|error| match error {
                            NativeRunError::Unsupported(detail) => {
                                refuse(machine, Construct::Machine, Unserved::Declaration(detail))
                            }
                            NativeRunError::Malformed(detail) => malformed(detail),
                        })?;
                        for (target_input, image_fields, placement) in realizations {
                            plans.push(TerminalAccessLifecyclePlan {
                                boundary: lifecycle.boundary,
                                target: target_input,
                                operation: lifecycle.operation,
                                execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                                    profile_type: Some(lifecycle.profile_carrier),
                                    profile_requirements: profile_requirements.clone(),
                                },
                                storage: storage.clone(),
                                schema: *schema,
                                image_fields,
                                policy_identity,
                                policy_plan_machine_identity,
                                schema_identity,
                                placement,
                            });
                        }
                    }
                }
            }
            plans.sort_unstable_by(|left, right| {
                (
                    left.boundary,
                    left.target.as_ref().map(|target| target.target.as_str()),
                )
                    .cmp(&(
                        right.boundary,
                        right.target.as_ref().map(|target| target.target.as_str()),
                    ))
            });
            module.access.access_lifecycle_plans = plans;
            Ok(())
        })();
        module.identities = identities.build();
        result
    }
}

fn run_record_field_ids(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    extent_carrier: StructuralTypeId,
) -> Option<(StructuralFieldId, StructuralFieldId)> {
    let StructuralTypeShape::Record { fields, .. } = &module.structural_type(run_carrier)?.shape
    else {
        return None;
    };
    let storage = fields.iter().find(|field| {
        !field.relevance.is_erased() && field.field_type.as_structural() == Some(extent_carrier)
    })?;
    let count = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                })
    })?;
    Some((storage.id, count.id))
}

fn run_record_field_identities(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    extent_carrier: StructuralTypeId,
) -> Option<(
    terminal_psi::TerminalIdentityIndex,
    terminal_psi::TerminalIdentityIndex,
)> {
    let StructuralTypeShape::Record { fields, .. } = &module.structural_type(run_carrier)?.shape
    else {
        return None;
    };
    let storage = fields.iter().find(|field| {
        !field.relevance.is_erased() && field.field_type.as_structural() == Some(extent_carrier)
    })?;
    let count = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                })
    })?;
    Some((storage.identity, count.identity))
}

fn classify_run_init_domains(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    domains: &[semantic_vocabulary::StructuralDomainId],
) -> Option<(
    semantic_vocabulary::StructuralDomainId,
    semantic_vocabulary::StructuralDomainId,
)> {
    let [first, second] = domains else {
        return None;
    };
    let is_singleton = |id: semantic_vocabulary::StructuralDomainId| {
        module
            .types
            .structural_domains
            .iter()
            .find(|domain| domain.id == id && domain.carrier == run_carrier)
            .is_some_and(|domain| {
                domain.establishment_routes.is_none() && domain.predicate.is_some()
            })
    };
    match (is_singleton(*first), is_singleton(*second)) {
        (false, true) => Some((*first, *second)),
        (true, false) => Some((*second, *first)),
        _ => None,
    }
}

enum NativeRunError {
    Unsupported(&'static str),
    Malformed(&'static str),
}

fn build_native_run_placements(
    module: &TerminalModule,
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    schema: StructuralTypeId,
) -> Result<
    Vec<(
        Option<terminal_psi::TargetLayoutInput>,
        Vec<StructuralFieldId>,
        ValidatedPlacement,
    )>,
    NativeRunError,
> {
    match build_native_run_placement_for_target(module, identities, schema, None) {
        Ok((image_fields, placement)) => Ok(vec![(None, image_fields, placement)]),
        Err(NativeAccessError::NeedsTarget) => {
            const HOSTED_TARGETS: [&str; 7] = [
                "linux_arm64",
                "linux_x86_64",
                "macos_arm64",
                "macos_x86_64",
                "uefi_x86_64",
                "windows_arm64",
                "windows_x86_64",
            ];
            let mut results = Vec::with_capacity(HOSTED_TARGETS.len());
            for target_name in HOSTED_TARGETS {
                let input = terminal_psi::TargetLayoutInput {
                    target: target_name.to_owned(),
                    pointer_size: 8,
                    pointer_alignment: 8,
                    case_tag_size: 4,
                    case_tag_alignment: 4,
                    little_endian: true,
                };
                let (image_fields, placement) =
                    build_native_run_placement_for_target(module, identities, schema, Some(&input))
                        .map_err(|error| match error {
                            NativeAccessError::Unsupported(detail) => {
                                NativeRunError::Unsupported(detail)
                            }
                            NativeAccessError::Malformed(detail) => {
                                NativeRunError::Malformed(detail)
                            }
                            NativeAccessError::NeedsTarget => NativeRunError::Malformed(
                                "run placement could not derive target layout",
                            ),
                        })?;
                results.push((Some(input), image_fields, placement));
            }
            Ok(results)
        }
        Err(NativeAccessError::Unsupported(detail)) => Err(NativeRunError::Unsupported(detail)),
        Err(NativeAccessError::Malformed(detail)) => Err(NativeRunError::Malformed(detail)),
    }
}

enum NativeAccessError {
    NeedsTarget,
    Unsupported(&'static str),
    Malformed(&'static str),
}

fn build_native_run_placement_for_target(
    module: &TerminalModule,
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    schema: StructuralTypeId,
    target_input: Option<&terminal_psi::TargetLayoutInput>,
) -> Result<(Vec<StructuralFieldId>, ValidatedPlacement), NativeAccessError> {
    use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};

    let carriers = target_input
        .map(|target| {
            let descriptor_byte_size =
                target
                    .pointer_size
                    .checked_mul(2)
                    .ok_or(NativeAccessError::Malformed(
                        "run placement target carrier geometry overflowed",
                    ))?;
            Ok(semantic_vocabulary::TargetCarrierLayout {
                pointer_byte_size: target.pointer_size,
                pointer_byte_alignment: target.pointer_alignment,
                descriptor_byte_size,
                descriptor_byte_alignment: target.pointer_alignment,
                case_tag_byte_size: target.case_tag_size,
                case_tag_byte_alignment: target.case_tag_alignment,
            })
        })
        .transpose()?;
    let mut geometry = terminal_semantics::ReferenceStorageGeometry::new(
        module.types.structural_types.iter(),
        |application| {
            Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                application,
            ))
        },
    )
    .with_target_carriers(carriers);
    let map_geometry_error = |error: terminal_semantics::StorageGeometryError| match error {
        terminal_semantics::StorageGeometryError::MissingCarrierLayout => {
            NativeAccessError::NeedsTarget
        }
        terminal_semantics::StorageGeometryError::UnsupportedType(_)
        | terminal_semantics::StorageGeometryError::UnsupportedScalar(_)
        | terminal_semantics::StorageGeometryError::UnsupportedField
        | terminal_semantics::StorageGeometryError::UnsupportedByteSequence(_)
        | terminal_semantics::StorageGeometryError::UnresolvedExtent(_)
        | terminal_semantics::StorageGeometryError::UnresolvedLayout(_) => {
            NativeAccessError::Unsupported("run placement could not compute record layout")
        }
        _ => NativeAccessError::Malformed("run placement encountered malformed record geometry"),
    };
    let (total_size, total_align) = geometry.layout(schema).map_err(map_geometry_error)?;
    let record_fields = geometry.record_fields(schema).map_err(map_geometry_error)?;

    let mut entries = Vec::new();
    let mut offsets = Vec::new();
    let mut image_fields = Vec::new();
    let mut field_accesses = Vec::new();
    for (index, field) in record_fields.iter().enumerate() {
        if field.byte_size == 0 {
            continue;
        }
        let offset = field.byte_offset.ok_or(NativeAccessError::Malformed(
            "run placement field has no fixed byte offset",
        ))?;
        let name = identities
            .text(field.declaration.identity)
            .map(str::to_owned)
            .unwrap_or_else(|| format!("field_{index}"));
        entries.push(LayoutFieldEntryReport {
            field: name,
            member_identity: None,
            placement: LayoutPlacementReport::At { offset },
        });
        offsets.push(offset);
        image_fields.push(field.declaration.id);
        let access = if field.declaration.field_type.scalar_type().is_some() {
            let transfer_width_bits =
                u16::try_from(field.byte_size.saturating_mul(8)).map_err(|_| {
                    NativeAccessError::Malformed("run placement scalar field width overflowed")
                })?;
            FieldAccess::Stable {
                transfer_width_bits,
                operations: StablePermissions {
                    read: true,
                    write: true,
                    ..Default::default()
                },
                exposure: AccessExposure::Exported,
            }
        } else {
            let transfer_bytes = field.byte_alignment.clamp(1, 8);
            let transfer_width_bits = u16::try_from(transfer_bytes * 8).map_err(|_| {
                NativeAccessError::Malformed("run placement region transfer width overflowed")
            })?;
            FieldAccess::Region {
                byte_length: field.byte_size,
                byte_alignment: field.byte_alignment,
                transfer_width_bits,
                observation: ObservationModel::Stable,
                permissions: AccessPermissions {
                    read: true,
                    take: false,
                    swap: false,
                    write: true,
                    atomic: Default::default(),
                },
                exposure: AccessExposure::Exported,
            }
        };
        field_accesses.push(access);
    }

    let layout_report = LayoutPlanReport {
        schema_report_fingerprint: 0,
        entries,
        offsets: Some(offsets),
        size: Some(total_size),
        align: total_align,
    };
    let mut access_fields = AccessFields::inaccessible(&layout_report)
        .map_err(|_| NativeAccessError::Malformed("run placement failed to build access fields"))?;
    for (slot_index, access) in field_accesses.into_iter().enumerate() {
        let key = access_fields
            .key_at(slot_index)
            .ok_or(NativeAccessError::Malformed(
                "run placement lost its access field slot key",
            ))?;
        access_fields
            .set(key, access)
            .map_err(|_| NativeAccessError::Malformed("run placement rejected field access"))?;
    }
    let placement = validate_placement(
        layout_report,
        access_fields,
        access_vocabulary::BoundaryReach::default(),
    )
    .map_err(|_| NativeAccessError::Malformed("run placement failed validation"))?;
    Ok((image_fields, placement))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::ScalarType;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::program::Unpositioned;

    #[test]
    fn malformed_extent_carrier_refuses_as_foreign_identity() {
        let mut symbols = SymbolTableBuilder::new();
        let _root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");

        let empty_record = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "EmptyExtent".to_owned(),
                shape: StorageShape::Record(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            crate::read::places::RecordSource {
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
        let refused = program
            .extent_geometry_fields(id, empty_record)
            .expect_err("extent missing base/length fields must refuse as ForeignIdentity");
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn build_field_access_reports_foreign_identity_for_missing_geometry_and_overflow() {
        let mut symbols = SymbolTableBuilder::new();
        let _root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");

        let empty_source = || crate::read::places::RecordSource {
            constant_input_owner: None,
            declaration: SymbolHandle::invalid(),
            cleanup: None,
            application: None,
            region_owner: SymbolHandle::invalid(),
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        let struct_id = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "Nested".to_owned(),
                shape: StorageShape::Record(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            empty_source(),
        );
        let stable = ObservationDemand::Stable {
            read: true,
            take: false,
            write: false,
            swap: false,
        };
        let missing_geometry = program
            .build_field_access(
                id,
                ValueType::record(struct_id),
                None,
                stable,
                AccessExposure::Exported,
            )
            .expect_err("structural field without schema geometry must refuse as ForeignIdentity");
        assert_eq!(missing_geometry.reason, RefusalReason::ForeignIdentity);

        let u64_scalar = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let u64_record = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "u64".to_owned(),
                shape: StorageShape::PrimitiveScalar {
                    scalar_type: u64_scalar,
                    qualification: Qualification::NONE,
                },
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            empty_source(),
        );
        let huge_array = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "HugeArray".to_owned(),
                shape: StorageShape::FixedArray {
                    element: u64_record,
                    qualification: Qualification::NONE,
                    length: terminal_psi::ArrayExtent::Literal(u64::MAX),
                },
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            empty_source(),
        );
        let overflow = program
            .build_field_access(
                id,
                ValueType::record(huge_array),
                None,
                stable,
                AccessExposure::Exported,
            )
            .expect_err("overflowing array byte length must refuse as ForeignIdentity");
        assert_eq!(overflow.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn accessor_primitive_wrong_arity_rejects_as_violation() {
        let mut symbols = SymbolTableBuilder::new();
        let _root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");
        let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
        let u32_scalar = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap(),
        );
        let wrong_arity = program
            .accessor_primitive_call(
                id,
                &[],
                crate::source_state::AccessorPrimitive::Read,
                ValueType::plain(u32_scalar),
                &[],
                source,
            )
            .expect_err("wrong argument count on placed accessor primitive must reject");
        assert_eq!(wrong_arity.reason, RefusalReason::Violation);
    }

    #[test]
    fn require_mutable_access_view_place_resolves_captures_and_rejects_non_assignable() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let locals = symbols.insert_children(
            root,
            [
                (SymbolKind::Local, SymbolNameRef::Static("mut_view")),
                (SymbolKind::Local, SymbolNameRef::Static("imm_view")),
            ],
        );
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let marker = typed.expression_table.insert(
            crate::source_state::expression::ExpressionNode::Boolean(true),
        );
        let mut_capture = typed.expression_table.insert_match_subject(marker);
        let imm_capture = typed.expression_table.insert_match_subject(marker);
        let missing_capture = typed.expression_table.insert_match_subject(marker);

        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");
        let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
        let view_record = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Affine,
                cleanup: None,
                identity: "PlacedView".to_owned(),
                shape: StorageShape::Record(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            crate::read::places::RecordSource::default(),
        );
        let view_ty = ValueType::record(view_record);
        let slots = [
            crate::read::Slot {
                symbol: locals.handle_at(0),
                value_type: view_ty,
                assignable: true,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: Regions::NONE,
            },
            crate::read::Slot {
                symbol: locals.handle_at(1),
                value_type: view_ty,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: Regions::NONE,
            },
        ];
        let make_expr = |kind| Expression {
            call_context: None,
            kind,
            result: Some(view_ty),
            source,
        };
        program
            .captures
            .push((mut_capture, make_expr(ExpressionKind::Slot(0))));
        program
            .captures
            .push((imm_capture, make_expr(ExpressionKind::Slot(1))));

        // Positive: writing through a captured mutable access view succeeds.
        program
            .require_mutable_access_view_place(
                id,
                &slots,
                &make_expr(ExpressionKind::SavedSubject(mut_capture)),
                ReferenceAccess::Mutable,
                source,
            )
            .expect("captured mutable access view must allow writes");

        // Negative (Violation): writing through a captured immutable access view rejects.
        let immutable = program
            .require_mutable_access_view_place(
                id,
                &slots,
                &make_expr(ExpressionKind::SavedSubject(imm_capture)),
                ReferenceAccess::Mutable,
                source,
            )
            .expect_err("captured immutable access view must reject");
        assert_eq!(immutable.reason, RefusalReason::Violation);

        // Negative (Violation): writing through a non-slot rvalue rejects.
        let rvalue = program
            .require_mutable_access_view_place(
                id,
                &slots,
                &make_expr(ExpressionKind::Zero),
                ReferenceAccess::Mutable,
                source,
            )
            .expect_err("non-local temporary access view must reject as Violation");
        assert_eq!(rvalue.reason, RefusalReason::Violation);

        // Negative (ForeignIdentity): unresolved match capture refuses as ForeignIdentity.
        let missing = program
            .require_mutable_access_view_place(
                id,
                &slots,
                &make_expr(ExpressionKind::SavedSubject(missing_capture)),
                ReferenceAccess::Mutable,
                source,
            )
            .expect_err("missing match capture must refuse as ForeignIdentity");
        assert_eq!(missing.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn build_native_run_placements_separates_malformed_from_unsupported() {
        let mut module = TerminalModule::declarations();
        let identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let missing_schema = StructuralTypeId::new(99).expect("nonzero id");
        assert!(matches!(
            build_native_run_placements(&module, &identities, missing_schema),
            Err(NativeRunError::Malformed(_))
        ));

        let elem_id = StructuralTypeId::new(1).expect("nonzero id");
        let array_id = StructuralTypeId::new(2).expect("nonzero id");
        let record_id = StructuralTypeId::new(3).expect("nonzero id");
        let u8_scalar = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap(),
        );
        let mut ids = terminal_psi::TerminalIdentityTableBuilder::default();
        let elem_ident = ids.intern("u8");
        let arr_ident = ids.intern("DynArr");
        let rec_ident = ids.intern("DynRec");
        let field_ident = ids.intern("bytes");
        let decl = |id, identity, shape| terminal_psi::StructuralTypeDeclaration {
            declaration_identity: terminal_psi::TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id,
            identity,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        module.types.structural_types.push(decl(
            elem_id,
            elem_ident,
            StructuralTypeShape::PrimitiveScalar(u8_scalar),
        ));
        module.types.structural_types.push(decl(
            array_id,
            arr_ident,
            StructuralTypeShape::FixedArray {
                element: elem_id,
                length: ArrayExtent::Application(
                    semantic_vocabulary::ScalarApplicationId::new(1).unwrap(),
                ),
            },
        ));
        module.types.structural_types.push(decl(
            record_id,
            rec_ident,
            StructuralTypeShape::Record {
                fields: vec![terminal_psi::StructuralFieldDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::ABSENT,
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: field_ident,
                    relevance: language_core::BindingRelevance::Relevant,
                    field_type: terminal_psi::StructuralFieldType::Structural(array_id),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        ));
        assert!(matches!(
            build_native_run_placements(&module, &ids, record_id),
            Err(NativeRunError::Unsupported(_))
        ));
    }
}
