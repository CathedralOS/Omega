// Support for `bodies`: materializes existential package witnesses at record
// construction and opens each borrowed package subject once per machine so
// Stage 06 checks projections and calls against the same opening.
use super::*;
use crate::read::field_openings::FieldOpening;
use semantic_vocabulary::StructuralTypeId;
use typed_trees::package_openings::PackageOpeningHandle;
use typed_trees::side_table::TypeKind;

fn canonical_witness_type_identity(identity: &str) -> std::sync::Arc<str> {
    if identity.starts_with("named(") || identity.starts_with("generic(") {
        std::sync::Arc::from(identity)
    } else {
        use application_identity::type_identity::encoding::{atom, compound};
        use application_identity::type_identity::vocabulary::{Label, TypeForm};
        std::sync::Arc::from(compound(TypeForm::Named, [atom(Label::Name, identity)]))
    }
}

fn substitute_canonical_generic_arg(
    argument: &crate::side_table_lowering::context::CanonicalGenericArg,
    binders: &[StructuralTypeId],
    opened: &[StructuralTypeId],
) -> crate::side_table_lowering::context::CanonicalGenericArg {
    use crate::side_table_lowering::context::CanonicalGenericArg;
    match argument {
        CanonicalGenericArg::Witness(record) => {
            if let Some(position) = binders.iter().position(|binder| binder == record)
                && let Some(&actual) = opened.get(position)
            {
                CanonicalGenericArg::Witness(actual)
            } else {
                CanonicalGenericArg::Witness(*record)
            }
        }
        CanonicalGenericArg::GenericInstance { owner_symbol, args } => {
            CanonicalGenericArg::GenericInstance {
                owner_symbol: *owner_symbol,
                args: args
                    .iter()
                    .map(|nested| substitute_canonical_generic_arg(nested, binders, opened))
                    .collect(),
            }
        }
        CanonicalGenericArg::ConformanceValue {
            trait_symbol,
            trait_args,
            members,
        } => CanonicalGenericArg::ConformanceValue {
            trait_symbol: *trait_symbol,
            trait_args: trait_args
                .iter()
                .map(|nested| substitute_canonical_generic_arg(nested, binders, opened))
                .collect(),
            members: members.clone(),
        },
        CanonicalGenericArg::Reference { access, inner } => CanonicalGenericArg::Reference {
            access: *access,
            inner: std::sync::Arc::new(substitute_canonical_generic_arg(inner, binders, opened)),
        },
        CanonicalGenericArg::Slice(inner) => CanonicalGenericArg::Slice(std::sync::Arc::new(
            substitute_canonical_generic_arg(inner, binders, opened),
        )),
        CanonicalGenericArg::ValueIndex
        | CanonicalGenericArg::Raw(_)
        | CanonicalGenericArg::ConstU64(_)
        | CanonicalGenericArg::ConstBool(_) => argument.clone(),
    }
}

impl BodyLowerer<'_, '_> {
    pub(super) fn package_receiver(&self, receiver: ExpressionHandle) -> bool {
        if self.context.package_schemas.is_empty() {
            return false;
        }
        let Some(mut row) = self
            .context
            .effective_expression_type(self.active_spec, receiver)
            .and_then(|ty| self.context.typed.type_pool.row(ty))
        else {
            return false;
        };
        if row.kind == TypeKind::Reference {
            let Some(inner) =
                TypeId::new(row.data_first).and_then(|ty| self.context.typed.type_pool.row(ty))
            else {
                return false;
            };
            row = inner;
        }
        row.kind == TypeKind::Data
            && self
                .context
                .record_for_symbol(row.data_first)
                .is_some_and(|record| {
                    self.context
                        .package_schemas
                        .iter()
                        .any(|schema| schema.record == record)
                })
    }

    fn substitute_nominal_record_witnesses(
        &mut self,
        record_id: StructuralTypeId,
        binders: &[StructuralTypeId],
        opened: &[StructuralTypeId],
    ) -> Checked<Option<StructuralTypeId>> {
        let Some(original) = self.context.records.get(record_id).cloned() else {
            return Ok(None);
        };
        let mut new_identity = original.identity.as_ref().to_owned();
        let mut changed = false;
        let mut replacements: Vec<(std::sync::Arc<str>, std::sync::Arc<str>)> = Vec::new();
        for (&formal, &actual) in binders.iter().zip(opened) {
            let (Some(formal_rec), Some(actual_rec)) = (
                self.context.records.get(formal),
                self.context.records.get(actual),
            ) else {
                continue;
            };
            let formal_id = canonical_witness_type_identity(&formal_rec.identity);
            let actual_id = canonical_witness_type_identity(&actual_rec.identity);
            if application_identity::type_identity::package_applications::uses(
                &new_identity,
                &formal_id,
            ) {
                new_identity = new_identity.replace(formal_id.as_ref(), actual_id.as_ref());
                changed = true;
            }
            replacements.push((formal_id, actual_id));
        }
        if !changed {
            return Ok(None);
        }
        for (existing_id, existing) in self.context.records.iter() {
            if existing.identity.as_ref() == new_identity.as_str() {
                return Ok(Some(existing_id));
            }
        }
        let mut cloned = original;
        cloned.identity = std::sync::Arc::from(new_identity);
        let _ = self.context.as_mut_or_defer(self.machine_id)?;
        let substitute_qualification = |context: &mut SideTableContext<'_>,
                                        value_type: &mut ValueType,
                                        rec_changed: bool| {
            let qual = value_type.qualification();
            if qual.domains.is_empty() {
                return;
            }
            let mut new_domains = crate::body::DomainSet::EMPTY;
            let mut domain_changed = false;
            for domain in qual.domains.members() {
                let mut mapped = domain;
                let mut entry_changed = false;
                if let Some(domain_index) = domain.identity.0.checked_sub(1)
                    && let Some((sym, canonical_args, labels, arg_identities)) = context
                        .generic_access_domains
                        .get(domain_index as usize)
                        .cloned()
                    && sym == domain.declaration.arena_index()
                {
                    let mut new_ids = arg_identities.to_vec();
                    let mut id_changed = false;
                    for id_str in &mut new_ids {
                        for (formal_id, actual_id) in &replacements {
                            if id_str.contains(formal_id.as_ref()) {
                                *id_str = std::sync::Arc::from(
                                    id_str.replace(formal_id.as_ref(), actual_id.as_ref()),
                                );
                                id_changed = true;
                            }
                        }
                    }
                    if id_changed {
                        let new_ids: std::sync::Arc<[std::sync::Arc<str>]> =
                            std::sync::Arc::from(new_ids);
                        let new_pos = if let Some(existing) = context
                            .generic_access_domains
                            .iter()
                            .position(|(domain_symbol, _, _, ids)| {
                                *domain_symbol == sym && ids == &new_ids
                            }) {
                            existing
                        } else {
                            let next = context.generic_access_domains.len();
                            context.generic_access_domains.push((
                                sym,
                                canonical_args,
                                labels,
                                new_ids,
                            ));
                            next
                        };
                        mapped = crate::body::DomainInstance {
                            declaration: domain.declaration,
                            identity: semantic_vocabulary::SemanticDomainId(new_pos as u32 + 1),
                        };
                        entry_changed = true;
                        domain_changed = true;
                    }
                }
                if entry_changed || rec_changed {
                    let carrier = match *value_type {
                        ValueType::Record(rec, _, _) => Some(ValueType::record(rec)),
                        ValueType::Scalar(scalar, _) => Some(ValueType::plain(scalar)),
                        ValueType::Rigid(_) => None,
                    };
                    if !context
                        .issued_domains
                        .iter()
                        .any(|(issued_domain, issued_carrier)| {
                            *issued_domain == mapped && *issued_carrier == carrier
                        })
                    {
                        context.issued_domains.push((mapped, carrier));
                    }
                }
                new_domains = new_domains.with(mapped).unwrap_or(new_domains);
            }
            if domain_changed {
                let new_qual = crate::body::Qualification {
                    policy: qual.policy,
                    domains: new_domains,
                };
                *value_type = match *value_type {
                    ValueType::Record(rec, _, regions) => ValueType::Record(rec, new_qual, regions),
                    ValueType::Scalar(scalar, _) => ValueType::Scalar(scalar, new_qual),
                    other => other,
                };
            }
        };
        match &mut cloned.shape {
            StorageShape::Record(fields) => {
                let mut updated = fields.to_vec();
                for field in &mut updated {
                    let mut rec_changed = false;
                    if let ValueType::Record(field_rec, qual, regions) = field.value_type
                        && let Some(substituted_rec) =
                            self.substitute_nominal_record_witnesses(field_rec, binders, opened)?
                    {
                        field.value_type = ValueType::Record(substituted_rec, qual, regions);
                        rec_changed = substituted_rec != field_rec;
                    }
                    substitute_qualification(
                        self.context.as_mut_or_defer(self.machine_id)?,
                        &mut field.value_type,
                        rec_changed,
                    );
                }
                *fields = std::sync::Arc::from(updated);
            }
            StorageShape::Sum(cases) => {
                let mut updated_cases = cases.to_vec();
                for case in &mut updated_cases {
                    let mut updated_fields = case.fields.to_vec();
                    for field in &mut updated_fields {
                        let mut rec_changed = false;
                        if let ValueType::Record(field_rec, qual, regions) = field.value_type
                            && let Some(substituted_rec) = self
                                .substitute_nominal_record_witnesses(field_rec, binders, opened)?
                        {
                            field.value_type = ValueType::Record(substituted_rec, qual, regions);
                            rec_changed = substituted_rec != field_rec;
                        }
                        substitute_qualification(
                            self.context.as_mut_or_defer(self.machine_id)?,
                            &mut field.value_type,
                            rec_changed,
                        );
                    }
                    case.fields = std::sync::Arc::from(updated_fields);
                }
                *cases = std::sync::Arc::from(updated_cases);
            }
            StorageShape::Opaque
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::TypeParameter(_)
            | StorageShape::ByteSequence(_)
            | StorageShape::Reference { .. }
            | StorageShape::ElementView { .. }
            | StorageShape::FixedArray { .. }
            | StorageShape::AtomicCell(..)
            | StorageShape::PrimitiveScalar { .. } => {}
        }
        {
            let ctx = self.context.as_mut_or_defer(self.machine_id)?;
            crate::body::expressions::mutate_arc_slice(&mut cloned.erased, |erased_list| {
                for erased in erased_list {
                    substitute_qualification(ctx, &mut erased.value_type, false);
                    let mut updated_type = erased.type_identity.as_ref().to_owned();
                    let mut type_changed = false;
                    for (formal_id, actual_id) in &replacements {
                        if updated_type.contains(formal_id.as_ref()) {
                            updated_type =
                                updated_type.replace(formal_id.as_ref(), actual_id.as_ref());
                            type_changed = true;
                        }
                    }
                    if type_changed {
                        erased.type_identity = std::sync::Arc::from(updated_type);
                    }
                }
            });
        }
        if !cloned.requires.is_empty() {
            struct WitnessLayoutRemap<'a, 'b> {
                context: &'a mut SideTableContext<'b>,
                machine_id: MachineId,
                binders: &'a [StructuralTypeId],
                opened: &'a [StructuralTypeId],
            }
            impl terminal_semantics::substitution::clauses::ClauseBindings for WitnessLayoutRemap<'_, '_> {
                type Error = &'static str;

                fn value(
                    &mut self,
                    id: semantic_vocabulary::ValueId,
                    scalar_type: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    Ok(semantic_vocabulary::ScalarTerm::Value { id, scalar_type })
                }

                fn application(
                    &mut self,
                    application: semantic_vocabulary::ScalarApplicationId,
                    scalar_type: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    if let Some(
                        crate::side_table_lowering::context::ScalarAppEntry::LayoutObservation(
                            subject,
                            measurement,
                        ),
                    ) = self
                        .context
                        .layout_observations
                        .get(application.get().saturating_sub(1) as usize)
                        .copied()
                        && let Some(position) =
                            self.binders.iter().position(|&binder| binder == subject)
                        && let Some(&actual) = self.opened.get(position)
                        && let Ok(mapped) = self.context.intern_layout_observation(
                            self.machine_id,
                            actual,
                            measurement,
                        )
                    {
                        return Ok(semantic_vocabulary::ScalarTerm::Application {
                            application: mapped,
                            scalar_type,
                        });
                    }
                    Ok(semantic_vocabulary::ScalarTerm::Application {
                        application,
                        scalar_type,
                    })
                }

                fn field(
                    &mut self,
                    version: semantic_vocabulary::ContentPlaceVersion,
                    root: semantic_vocabulary::PlaceId,
                    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
                    ty: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    Ok(match ty {
                        ScalarType::BooleanBits(width) => {
                            semantic_vocabulary::ScalarTerm::BooleanField {
                                version,
                                root,
                                path: path.to_vec(),
                                width,
                            }
                        }
                        ScalarType::Integer(scalar_type) => {
                            semantic_vocabulary::ScalarTerm::IntegerField {
                                version,
                                root,
                                path: path.to_vec(),
                                scalar_type,
                            }
                        }
                        ScalarType::IeeeFloat(format) => {
                            semantic_vocabulary::ScalarTerm::IeeeFloatField {
                                version,
                                root,
                                path: path.to_vec(),
                                format,
                            }
                        }
                        _ => return Err("unsupported field scalar in witness requirement remap"),
                    })
                }
            }
            let mut remap = WitnessLayoutRemap {
                context: self.context.as_mut_or_defer(self.machine_id)?,
                machine_id: self.machine_id,
                binders,
                opened,
            };
            crate::body::expressions::mutate_arc_slice(&mut cloned.requires, |requires| {
                for clause in requires {
                    if let Ok(mapped) = terminal_semantics::substitution::clauses::substitute_clause(
                        clause, &mut remap,
                    ) {
                        *clause = mapped;
                    }
                }
            });
        }
        let ctx = self.context.as_mut_or_defer(self.machine_id)?;
        let substituted_instance =
            ctx.data_instances
                .find_by_record(record_id)
                .map(|(owner_symbol, params)| {
                    let args: Vec<_> = params
                        .iter()
                        .map(|arg| substitute_canonical_generic_arg(arg, binders, opened))
                        .collect();
                    (owner_symbol, args)
                });
        let new_id = ctx.records.push(cloned);
        if let Some(meta) = ctx.record_metadata.get(record_id).cloned() {
            ctx.record_metadata.push(meta);
        }
        if let Some((owner_symbol, args)) = substituted_instance {
            ctx.data_instances.push(owner_symbol, args, new_id);
        }
        Ok(Some(new_id))
    }

    fn substitute_callable_signature(
        &mut self,
        original: &crate::body::Signature,
        binders: &[StructuralTypeId],
        resolved: &[StructuralTypeId],
    ) -> Checked<(crate::body::Signature, bool)> {
        let mut signature = original.clone();
        let mut changed = false;
        let mut changed_places: Vec<(
            semantic_vocabulary::PlaceId,
            StructuralTypeId,
            StructuralTypeId,
        )> = Vec::new();
        let mut next_place = 1u64;
        let mut erased_iter = signature.erased.iter().copied().peekable();
        let mut borrowed_iter = signature.borrowed.iter().peekable();
        let mut parameters = signature.parameters.to_vec();
        let mut parameters_changed = false;
        for (position, parameter) in parameters.iter_mut().enumerate() {
            let is_erased = erased_iter.next_if_eq(&position).is_some();
            let is_borrowed = borrowed_iter
                .next_if(|reference| reference.position == position)
                .is_some();
            let place = (!is_erased
                && (is_borrowed || matches!(*parameter, ValueType::Record(..))))
            .then(|| {
                let id = semantic_vocabulary::PlaceId::new(next_place);
                next_place += 1;
                id
            })
            .flatten();
            if let ValueType::Record(formal, ..) = parameter {
                let before = *formal;
                if let Some(pos) = binders.iter().position(|&binder| binder == before) {
                    *formal = resolved[pos];
                } else if let Some(StorageShape::Reference { referent, access }) = self
                    .context
                    .records
                    .get(before)
                    .map(|row| row.shape.clone())
                    && let Some(pos) = binders.iter().position(|&binder| binder == referent)
                {
                    *formal = self.context.intern_reference_record(
                        self.machine_id,
                        ValueType::record(resolved[pos]),
                        access,
                    )?;
                } else if let Some(substituted) =
                    self.substitute_nominal_record_witnesses(before, binders, resolved)?
                {
                    *formal = substituted;
                }
                if *formal != before {
                    changed = true;
                    parameters_changed = true;
                    if let Some(place_id) = place {
                        changed_places.push((place_id, before, *formal));
                    }
                }
            }
        }
        if parameters_changed {
            signature.parameters = std::sync::Arc::from(parameters);
        }
        let result_place = original.structural_result_place();
        if let Some(ValueType::Record(formal, ..)) = &mut signature.result {
            let before = *formal;
            if let Some(pos) = binders.iter().position(|&binder| binder == before) {
                *formal = resolved[pos];
            } else if let Some(StorageShape::Reference { referent, access }) = self
                .context
                .records
                .get(before)
                .map(|row| row.shape.clone())
                && let Some(pos) = binders.iter().position(|&binder| binder == referent)
            {
                *formal = self.context.intern_reference_record(
                    self.machine_id,
                    ValueType::record(resolved[pos]),
                    access,
                )?;
            } else if let Some(substituted) =
                self.substitute_nominal_record_witnesses(before, binders, resolved)?
            {
                *formal = substituted;
            }
            if *formal != before {
                changed = true;
                if let Some(place_id) = result_place {
                    changed_places.push((place_id, before, *formal));
                }
            }
        }
        if !changed_places.is_empty()
            && (!signature.requires.is_empty() || !signature.ensures.is_empty())
        {
            struct SignaturePlaceRemap<'a, 'b> {
                context: &'a mut SideTableContext<'b>,
                machine_id: MachineId,
                binders: &'a [StructuralTypeId],
                resolved: &'a [StructuralTypeId],
                places: &'a [(
                    semantic_vocabulary::PlaceId,
                    StructuralTypeId,
                    StructuralTypeId,
                )],
            }
            impl SignaturePlaceRemap<'_, '_> {
                fn remap_path(
                    &self,
                    root: semantic_vocabulary::PlaceId,
                    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
                ) -> Vec<semantic_vocabulary::CanonicalStructuralPathSegment> {
                    use semantic_vocabulary::CanonicalStructuralPathSegment as Seg;
                    let Some(&(_, mut pub_ty, mut act_ty)) =
                        self.places.iter().find(|&&(place, _, _)| place == root)
                    else {
                        return path.to_vec();
                    };
                    let mut mapped = path.to_vec();
                    let mut active_case_fields: Option<(
                        Vec<crate::body::RecordField>,
                        Vec<crate::body::RecordField>,
                    )> = None;
                    for segment in &mut mapped {
                        match segment {
                            Seg::Field(id) => {
                                let (pub_fields, act_fields) =
                                    if let Some((pf, af)) = active_case_fields.take() {
                                        (pf, af)
                                    } else {
                                        if pub_ty == act_ty {
                                            break;
                                        }
                                        let (Some(pr), Some(ar)) = (
                                            self.context.records.get(pub_ty),
                                            self.context.records.get(act_ty),
                                        ) else {
                                            break;
                                        };
                                        (pr.fields().to_vec(), ar.fields().to_vec())
                                    };
                                let Some(index) = pub_fields.iter().position(|f| f.id == *id)
                                else {
                                    break;
                                };
                                let Some(act_field) = act_fields.get(index) else {
                                    break;
                                };
                                *id = act_field.id;
                                match (pub_fields[index].value_type, act_field.value_type) {
                                    (ValueType::Record(pt, ..), ValueType::Record(at, ..)) => {
                                        pub_ty = pt;
                                        act_ty = at;
                                    }
                                    _ => break,
                                }
                            }
                            Seg::Case(case_id) => {
                                if pub_ty == act_ty {
                                    break;
                                }
                                let (Some(pr), Some(ar)) = (
                                    self.context.records.get(pub_ty),
                                    self.context.records.get(act_ty),
                                ) else {
                                    break;
                                };
                                let (pc, ac) = (pr.cases(), ar.cases());
                                let Some(index) = pc.iter().position(|c| c.id == *case_id) else {
                                    break;
                                };
                                let Some(act_case) = ac.get(index) else {
                                    break;
                                };
                                *case_id = act_case.id;
                                active_case_fields =
                                    Some((pc[index].fields.to_vec(), act_case.fields.to_vec()));
                            }
                            Seg::FixedIndex(_) => {
                                if pub_ty == act_ty {
                                    break;
                                }
                                let (Some(pr), Some(ar)) = (
                                    self.context.records.get(pub_ty),
                                    self.context.records.get(act_ty),
                                ) else {
                                    break;
                                };
                                match (&pr.shape, &ar.shape) {
                                    (
                                        StorageShape::FixedArray { element: pe, .. },
                                        StorageShape::FixedArray { element: ae, .. },
                                    ) => {
                                        pub_ty = *pe;
                                        act_ty = *ae;
                                    }
                                    _ => break,
                                }
                            }
                            Seg::Referent => {
                                if pub_ty == act_ty {
                                    break;
                                }
                                let (Some(pr), Some(ar)) = (
                                    self.context.records.get(pub_ty),
                                    self.context.records.get(act_ty),
                                ) else {
                                    break;
                                };
                                match (&pr.shape, &ar.shape) {
                                    (
                                        StorageShape::Reference {
                                            referent: pr_id, ..
                                        },
                                        StorageShape::Reference {
                                            referent: ar_id, ..
                                        },
                                    ) => {
                                        pub_ty = *pr_id;
                                        act_ty = *ar_id;
                                    }
                                    _ => break,
                                }
                            }
                        }
                    }
                    mapped
                }
            }
            impl terminal_semantics::substitution::clauses::ClauseBindings for SignaturePlaceRemap<'_, '_> {
                type Error = &'static str;

                fn value(
                    &mut self,
                    id: semantic_vocabulary::ValueId,
                    scalar_type: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    Ok(semantic_vocabulary::ScalarTerm::Value { id, scalar_type })
                }

                fn application(
                    &mut self,
                    application: semantic_vocabulary::ScalarApplicationId,
                    scalar_type: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    if let Some(
                        crate::side_table_lowering::context::ScalarAppEntry::LayoutObservation(
                            subject,
                            measurement,
                        ),
                    ) = self
                        .context
                        .layout_observations
                        .get(application.get().saturating_sub(1) as usize)
                        .copied()
                        && let Some(position) =
                            self.binders.iter().position(|&binder| binder == subject)
                        && let Some(&actual) = self.resolved.get(position)
                        && let Ok(mapped) = self.context.intern_layout_observation(
                            self.machine_id,
                            actual,
                            measurement,
                        )
                    {
                        return Ok(semantic_vocabulary::ScalarTerm::Application {
                            application: mapped,
                            scalar_type,
                        });
                    }
                    Ok(semantic_vocabulary::ScalarTerm::Application {
                        application,
                        scalar_type,
                    })
                }

                fn field(
                    &mut self,
                    version: semantic_vocabulary::ContentPlaceVersion,
                    root: semantic_vocabulary::PlaceId,
                    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
                    ty: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    let mapped = self.remap_path(root, path);
                    Ok(match ty {
                        ScalarType::BooleanBits(width) => {
                            semantic_vocabulary::ScalarTerm::BooleanField {
                                version,
                                root,
                                path: mapped,
                                width,
                            }
                        }
                        ScalarType::Integer(scalar_type) => {
                            semantic_vocabulary::ScalarTerm::IntegerField {
                                version,
                                root,
                                path: mapped,
                                scalar_type,
                            }
                        }
                        ScalarType::IeeeFloat(format) => {
                            semantic_vocabulary::ScalarTerm::IeeeFloatField {
                                version,
                                root,
                                path: mapped,
                                format,
                            }
                        }
                        _ => return Err("unsupported field scalar in callable contract remap"),
                    })
                }
            }
            let mut remap = SignaturePlaceRemap {
                context: self.context.as_mut_or_defer(self.machine_id)?,
                machine_id: self.machine_id,
                binders,
                resolved,
                places: &changed_places,
            };
            crate::body::expressions::mutate_arc_slice(&mut signature.requires, |requires| {
                for clause in requires {
                    if let Ok(mapped) = terminal_semantics::substitution::clauses::substitute_clause(
                        clause, &mut remap,
                    ) {
                        *clause = mapped;
                    }
                }
            });
            crate::body::expressions::mutate_arc_slice(&mut signature.ensures, |ensures| {
                for clause in ensures {
                    if let Ok(mapped) = terminal_semantics::substitution::clauses::substitute_clause(
                        clause, &mut remap,
                    ) {
                        *clause = mapped;
                    }
                }
            });
        }
        Ok((signature, changed))
    }

    pub(super) fn package_arguments(
        &mut self,
        record: StructuralTypeId,
        fields: &mut [(usize, Expression)],
        source: SourceOrigin,
    ) -> Checked<Vec<StructuralTypeId>> {
        let Some(schema) = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
        else {
            return Ok(Vec::new());
        };
        let machine_id = self.machine_id;
        let invalid = move || {
            crate::reject(
                machine_id,
                source,
                "conflicting generic arguments: package fields must agree on one concrete type per hidden binder",
            )
        };
        let binders = schema.witnesses.clone();
        let mut arguments = vec![None; binders.len()];
        let mut supplied_witnesses = Vec::new();
        let mut deferred_record_literals: Vec<(
            usize,
            StructuralTypeId,
            crate::body::Qualification,
            crate::body::Regions,
        )> = Vec::new();
        let mut deferred_callable_fields: Vec<(
            usize,
            semantic_vocabulary::CallableContractId,
            crate::body::Qualification,
        )> = Vec::new();
        for (field_pos, (field, value)) in fields.iter_mut().enumerate() {
            let declared = self
                .context
                .records
                .get(record)
                .and_then(|row| row.fields().get(*field))
                .ok_or_else(invalid)?
                .value_type;
            let mut bind = |formal, actual| {
                if let Some(index) = binders.iter().position(|&binder| binder == formal)
                    && *arguments[index].get_or_insert(actual) != actual
                {
                    return Err(invalid());
                }
                Ok(())
            };
            match (declared, &value.kind) {
                (ValueType::Record(reference, ..), ExpressionKind::Borrow { place, .. }) => {
                    let StorageShape::Reference { referent, access } = self
                        .context
                        .records
                        .get(reference)
                        .ok_or_else(invalid)?
                        .shape
                    else {
                        continue;
                    };
                    if !binders.contains(&referent) {
                        continue;
                    }
                    match place.result {
                        Some(ValueType::Record(actual, ..)) => {
                            bind(referent, actual)?;
                            let concrete = self.context.intern_reference_record(
                                self.machine_id,
                                ValueType::record(actual),
                                access,
                            )?;
                            value.result = Some(ValueType::record(concrete));
                        }
                        Some(ValueType::Scalar(scalar, qual)) => {
                            let actual = self.context.intern_scalar_element_record(scalar, qual);
                            bind(referent, actual)?;
                            let concrete = self.context.intern_reference_record(
                                self.machine_id,
                                ValueType::Scalar(scalar, qual),
                                access,
                            )?;
                            value.result = Some(ValueType::record(concrete));
                        }
                        _ => return Err(invalid()),
                    }
                }
                (ValueType::Record(formal_rec, ..), _) => {
                    if let Some(ValueType::Record(actual_rec, actual_qual, actual_regions)) =
                        value.result
                        && let (Some(formal_row), Some(actual_row)) = (
                            self.context.records.get(formal_rec),
                            self.context.records.get(actual_rec),
                        )
                    {
                        if let (
                            StorageShape::Reference { referent, .. },
                            StorageShape::Reference {
                                referent: actual_referent,
                                ..
                            },
                        ) = (&formal_row.shape, &actual_row.shape)
                            && binders.contains(referent)
                        {
                            bind(*referent, *actual_referent)?;
                            continue;
                        }
                        let found = self
                            .context
                            .package_witnesses(formal_rec, actual_rec, &binders)
                            .ok_or_else(invalid)?;
                        if matches!(value.kind, ExpressionKind::Record { .. })
                            && !found.is_empty()
                            && found.iter().all(|(index, actual)| {
                                *actual == ValueType::record(binders[*index])
                            })
                        {
                            deferred_record_literals.push((
                                field_pos,
                                formal_rec,
                                actual_qual,
                                actual_regions,
                            ));
                        } else {
                            supplied_witnesses.extend(found);
                        }
                    }
                }
                (ValueType::Scalar(ScalarType::Callable(expected), expected_qual), _) => {
                    if matches!(value.kind, ExpressionKind::MachineValue { .. }) {
                        deferred_callable_fields.push((field_pos, expected, expected_qual));
                    }
                    let selected_contract = match &value.kind {
                        ExpressionKind::MachineValue { contract, .. } => Some(*contract),
                        _ => match value.result {
                            Some(ValueType::Scalar(ScalarType::Callable(contract), _)) => {
                                Some(contract)
                            }
                            _ => None,
                        },
                    };
                    let Some(contract) = selected_contract else {
                        continue;
                    };
                    let contracts = &self.context.callables.contracts;
                    let formal = &contracts.get(expected).ok_or_else(invalid)?.signature;
                    let selected = &contracts.get(contract).ok_or_else(invalid)?.signature;
                    for (parameter, argument) in formal
                        .parameters
                        .iter()
                        .zip(selected.parameters.iter())
                        .chain(formal.result.iter().zip(selected.result.iter()))
                    {
                        match (parameter, argument) {
                            (ValueType::Record(binder, ..), ValueType::Record(actual, ..)) => {
                                if binders.contains(binder) {
                                    bind(*binder, *actual)?;
                                } else if let (Some(formal_row), Some(actual_row)) = (
                                    self.context.records.get(*binder),
                                    self.context.records.get(*actual),
                                ) {
                                    if let (
                                        StorageShape::Reference { referent, .. },
                                        StorageShape::Reference {
                                            referent: actual_referent,
                                            ..
                                        },
                                    ) = (&formal_row.shape, &actual_row.shape)
                                        && binders.contains(referent)
                                    {
                                        bind(*referent, *actual_referent)?;
                                    } else {
                                        supplied_witnesses.extend(
                                            self.context
                                                .package_witnesses(*binder, *actual, &binders)
                                                .ok_or_else(invalid)?,
                                        );
                                    }
                                }
                            }
                            (ValueType::Record(binder, ..), ValueType::Scalar(scalar, qual)) => {
                                if let Some(binder_index) =
                                    binders.iter().position(|id| id == binder)
                                {
                                    supplied_witnesses
                                        .push((binder_index, ValueType::Scalar(*scalar, *qual)));
                                }
                            }
                            (
                                ValueType::Scalar(..)
                                | ValueType::Record(..)
                                | ValueType::Rigid(..),
                                ValueType::Scalar(..)
                                | ValueType::Record(..)
                                | ValueType::Rigid(..),
                            ) => {}
                        }
                    }
                }
                (
                    ValueType::Scalar(..) | ValueType::Rigid(..),
                    ExpressionKind::CpuSupports(..)
                    | ExpressionKind::Atomic(..)
                    | ExpressionKind::RegisterAccess { .. }
                    | ExpressionKind::DescriptorControl(..)
                    | ExpressionKind::Applied { .. }
                    | ExpressionKind::TheoremApplication { .. }
                    | ExpressionKind::SavedSubject(..)
                    | ExpressionKind::TestMembership { .. }
                    | ExpressionKind::Integer(..)
                    | ExpressionKind::WideInteger(..)
                    | ExpressionKind::Float(..)
                    | ExpressionKind::Boolean(..)
                    | ExpressionKind::Zero
                    | ExpressionKind::MachineValue { .. }
                    | ExpressionKind::ByteLiteral(..)
                    | ExpressionKind::StorageLocation { .. }
                    | ExpressionKind::CollectionMeasure { .. }
                    | ExpressionKind::PackedInteger { .. }
                    | ExpressionKind::ByteSequencePredicate { .. }
                    | ExpressionKind::ErasedApplication(..)
                    | ExpressionKind::ScalarApplication { .. }
                    | ExpressionKind::ByteElement { .. }
                    | ExpressionKind::ByteWordLoad { .. }
                    | ExpressionKind::CpuHint { .. }
                    | ExpressionKind::ByteWordStore { .. }
                    | ExpressionKind::CollectionSubslice { .. }
                    | ExpressionKind::CollectionFixedArray { .. }
                    | ExpressionKind::CollectionView { .. }
                    | ExpressionKind::Array { .. }
                    | ExpressionKind::Index { .. }
                    | ExpressionKind::Slot(..)
                    | ExpressionKind::OwnedTemporary { .. }
                    | ExpressionKind::Record { .. }
                    | ExpressionKind::Field { .. }
                    | ExpressionKind::Case { .. }
                    | ExpressionKind::Payload { .. }
                    | ExpressionKind::IsCase { .. }
                    | ExpressionKind::Match { .. }
                    | ExpressionKind::Block { .. }
                    | ExpressionKind::Strict { .. }
                    | ExpressionKind::Not(..)
                    | ExpressionKind::BitwiseNot(..)
                    | ExpressionKind::IntegerBitOp { .. }
                    | ExpressionKind::Cast(..)
                    | ExpressionKind::Requalify(..)
                    | ExpressionKind::Establish { .. }
                    | ExpressionKind::RequireValueIndices { .. }
                    | ExpressionKind::ShortCircuit { .. }
                    | ExpressionKind::Borrow { .. }
                    | ExpressionKind::EstablishAccessReference { .. }
                    | ExpressionKind::Referent(..)
                    | ExpressionKind::NativeBorrow { .. }
                    | ExpressionKind::EstablishActivationClaim { .. }
                    | ExpressionKind::ReleaseActivationClaim { .. }
                    | ExpressionKind::NativeCodeLayout { .. }
                    | ExpressionKind::MachineAddress { .. }
                    | ExpressionKind::Call { .. },
                ) => {}
            }
        }
        for (index, actual) in supplied_witnesses {
            let record = match actual {
                ValueType::Scalar(scalar, qualification) => self
                    .context
                    .intern_scalar_element_record(scalar, qualification),
                ValueType::Record(record, ..) => record,
                ValueType::Rigid(_) => return Err(invalid()),
            };
            if *arguments[index].get_or_insert(record) != record {
                return Err(invalid());
            }
        }
        let resolved: Vec<StructuralTypeId> = arguments
            .into_iter()
            .map(|argument| argument.ok_or_else(invalid))
            .collect::<Checked<_>>()?;
        for &witness_record in &resolved {
            if let Some(rec) = self
                .context
                .as_mut_or_defer(self.machine_id)?
                .records
                .get_mut(witness_record)
                && !rec.declaration_identity.is_type_application()
                && !rec.identity.starts_with("named(")
                && !rec.identity.starts_with("generic(")
            {
                let raw = rec.identity.clone();
                rec.identity = canonical_witness_type_identity(&raw);
                rec.declaration_identity = crate::body::RecordIdentity::Named(raw);
            }
        }
        for (field_pos, formal_rec, qual, regions) in deferred_record_literals {
            if let Some(concrete_rec) =
                self.substitute_nominal_record_witnesses(formal_rec, &binders, &resolved)?
            {
                fields[field_pos].1.result = Some(ValueType::Record(concrete_rec, qual, regions));
            }
        }
        for (field_pos, expected_contract, qual) in deferred_callable_fields {
            let ExpressionKind::MachineValue {
                contract: current_contract,
                descriptor: current_descriptor,
            } = fields[field_pos].1.kind
            else {
                continue;
            };
            let Some(original) = self
                .context
                .callables
                .contracts
                .get(expected_contract)
                .cloned()
            else {
                continue;
            };
            let Some(selection) = self
                .context
                .callables
                .descriptors
                .get(current_descriptor)
                .cloned()
            else {
                continue;
            };
            let (signature, _) =
                self.substitute_callable_signature(&original.signature, &binders, &resolved)?;
            let concrete_contract = self.context.intern_callable_contract(
                format!(
                    "package#{}:{}:{}",
                    self.machine_id.get(),
                    expected_contract.get(),
                    selection.machine.get()
                ),
                signature,
                original.requires_origins,
                original.envelope.invocations,
            );
            if concrete_contract != current_contract {
                let concrete_descriptor = self.context.intern_machine_descriptor(
                    selection.machine,
                    concrete_contract,
                    selection.application.as_ref().to_owned(),
                    selection.requirement.as_deref().map(str::to_owned),
                );
                fields[field_pos].1.kind = ExpressionKind::MachineValue {
                    contract: concrete_contract,
                    descriptor: concrete_descriptor,
                };
                fields[field_pos].1.result = Some(ValueType::Scalar(
                    ScalarType::Callable(concrete_contract),
                    qual,
                ));
            }
        }
        Ok(resolved)
    }

    // A name denotes the same opaque record as a projection of this slot.
    // The symbol is allocated by resolution, so identical spellings in different
    // machines cannot share a witness.
    pub(super) fn bind_package_names(
        &mut self,
        slot: usize,
        reference: syntax_trees::types::TypeReferenceHandle,
        value: ValueType,
    ) -> Checked<()> {
        use syntax_trees::types::TypeReferenceNode;
        if !reference.is_valid() {
            return Ok(());
        }
        let types = &self.context.syntax.type_references;
        let mut node = types.type_reference(reference);
        if let TypeReferenceNode::Reference { referee, .. } = node {
            node = types.type_reference(*referee);
        }
        let TypeReferenceNode::Generic { arguments, .. } = node else {
            return Ok(());
        };
        let arguments = types.type_reference_handles(*arguments);
        if !arguments.iter().any(|&argument| {
            matches!(
                types.type_reference(argument),
                TypeReferenceNode::SomeOpening(_)
            )
        }) {
            return Ok(());
        }
        let machine_id = self.machine_id;
        let invalid =
            || Unserved::Type("package opening has no matching witness").at_machine(machine_id);
        let ValueType::Record(record, ..) = value else {
            return Err(invalid());
        };
        let binders = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
            .ok_or_else(invalid)?
            .witnesses
            .clone();
        let opening = self.open_package(slot, &binders)?;
        let mut witnesses = opening.witnesses.iter();
        for &argument in arguments {
            if matches!(
                types.type_reference(argument),
                TypeReferenceNode::SomeOpening(_)
            ) {
                let symbol = self
                    .context
                    .resolved
                    .type_symbol(self.context.dense_index, argument)
                    .ok_or_else(invalid)?;
                self.context
                    .as_mut_or_defer(self.machine_id)?
                    .bind_symbol_record(symbol.raw(), *witnesses.next().ok_or_else(invalid)?);
            }
        }
        Ok(())
    }

    pub(super) fn propagate_package_opening(
        &mut self,
        dest_slot: usize,
        source_slot: usize,
        record: StructuralTypeId,
    ) -> Checked<()> {
        let Some(binders) = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
            .map(|schema| schema.witnesses.clone())
        else {
            return Ok(());
        };
        let opening = self.open_package(source_slot, &binders)?;
        if !self
            .scope
            .openings
            .iter()
            .any(|(slot, _)| *slot == dest_slot)
        {
            let number = u32::try_from(self.scope.openings.len()).map_err(|_| {
                Unserved::Expression("invalid package opening").at_machine(self.machine_id)
            })?;
            self.scope.openings.push((
                dest_slot,
                FieldOpening {
                    opening: PackageOpeningHandle::from_parts(number, 1),
                    witnesses: opening.witnesses,
                },
            ));
        }
        Ok(())
    }

    fn open_package(&mut self, slot: usize, binders: &[StructuralTypeId]) -> Checked<FieldOpening> {
        let machine_id = self.machine_id;
        let invalid =
            move || Unserved::Expression("invalid package opening").at_machine(machine_id);
        let opening = if let Some((_, opening)) = self
            .scope
            .openings
            .iter()
            .find(|(subject, _)| *subject == slot)
        {
            opening.clone()
        } else {
            use application_identity::type_identity::encoding::{atom, compound};
            use application_identity::type_identity::vocabulary::{Label, TypeForm};
            let mut witnesses = Vec::with_capacity(binders.len());
            let ctx = self.context.as_mut_or_defer(self.machine_id)?;
            for &binder in binders {
                let mut fresh = ctx.records.get(binder).ok_or_else(invalid)?.clone();
                let raw_inner = match &fresh.declaration_identity {
                    crate::body::RecordIdentity::Named(name) => name.as_ref(),
                    crate::body::RecordIdentity::Generic(_)
                    | crate::body::RecordIdentity::Nominal(_)
                    | crate::body::RecordIdentity::Structural => &fresh.identity,
                };
                let opened = format!("{raw_inner}@{}:{}", self.machine_id.get(), slot);
                fresh.identity =
                    std::sync::Arc::from(compound(TypeForm::Named, [atom(Label::Name, &opened)]));
                fresh.declaration_identity =
                    crate::body::RecordIdentity::Named(std::sync::Arc::from(opened));
                witnesses.push(ctx.records.push(fresh));
                ctx.record_metadata
                    .push(ctx.record_metadata.get(binder).ok_or_else(invalid)?.clone());
            }
            let number = u32::try_from(self.scope.openings.len()).map_err(|_| invalid())?;
            let opening = FieldOpening {
                opening: PackageOpeningHandle::from_parts(number, 1),
                witnesses,
            };
            self.scope.openings.push((slot, opening.clone()));
            opening
        };
        Ok(opening)
    }

    pub(super) fn opened_field(
        &mut self,
        record: StructuralTypeId,
        base: &Expression,
        stored: ValueType,
        source: SourceOrigin,
    ) -> Checked<ValueType> {
        let Some(schema) = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
        else {
            return Ok(stored);
        };
        let binders = schema.witnesses.clone();
        let machine_id = self.machine_id;
        let invalid = move || {
            Unserved::Expression("package projection requires a stable opening")
                .at_machine(machine_id)
        };
        let slot = match &base.kind {
            ExpressionKind::Slot(slot) => *slot,
            ExpressionKind::Referent(inner) => match inner.kind {
                ExpressionKind::Slot(slot) => slot,
                _ => return Err(invalid()),
            },
            _ => return Err(invalid()),
        };
        let opening = self.open_package(slot, &binders)?;
        let substitute = |formal| {
            binders
                .iter()
                .position(|&binder| binder == formal)
                .map(|position| opening.witnesses[position])
        };
        let opened = match stored {
            ValueType::Record(reference, qual, regions) => {
                match self
                    .context
                    .records
                    .get(reference)
                    .ok_or_else(invalid)?
                    .shape
                {
                    StorageShape::Reference { referent, access } => {
                        let Some(actual) = substitute(referent) else {
                            return Ok(stored);
                        };
                        ValueType::record(self.context.intern_reference_record(
                            self.machine_id,
                            ValueType::record(actual),
                            access,
                        )?)
                    }
                    _ => {
                        let Some(substituted) = self.substitute_nominal_record_witnesses(
                            reference,
                            &binders,
                            &opening.witnesses,
                        )?
                        else {
                            return Ok(stored);
                        };
                        ValueType::Record(substituted, qual, regions)
                    }
                }
            }
            ValueType::Scalar(ScalarType::Callable(contract), qualification) => {
                let original = self
                    .context
                    .callables
                    .contracts
                    .get(contract)
                    .ok_or_else(invalid)?
                    .clone();
                let (signature, changed) = self.substitute_callable_signature(
                    &original.signature,
                    &binders,
                    &opening.witnesses,
                )?;
                if !changed {
                    return Ok(stored);
                }
                let selected = self.context.intern_callable_contract(
                    format!("opening#{}:{slot}:{contract:?}", self.machine_id.get()),
                    signature,
                    original.requires_origins.clone(),
                    original.envelope.invocations.clone(),
                );
                ValueType::Scalar(ScalarType::Callable(selected), qualification)
            }
            ValueType::Scalar(..) | ValueType::Rigid(_) => {
                return Ok(stored);
            }
        };
        if !self
            .context
            .as_mut_or_defer(self.machine_id)?
            .field_openings
            .record_projection(self.machine_id, source, opening)
        {
            return Err(invalid());
        }
        Ok(opened)
    }
}
